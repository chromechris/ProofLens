"""Write one reading of a file's proofs as a document to keep or pass on: Markdown, LaTeX,
a self-contained web page, or a PDF.

A document holds one reading (for one kind of reader, or the Exact one). It says at its head
how it was made, and it keeps the marks that matter for trust: a line of the Exact reading
standing in for a sentence that did not pass a check is shown as such, never as prose."""
from __future__ import annotations

import html
import os
import re
import shutil
import subprocess
import tempfile
import time
import unicodedata
from functools import lru_cache
from pathlib import Path

from . import conventions, linebreaks, principles, safely, stopping
from .accuracy import caution
from .explain import AUDIENCES
from .model import Document, Node, Theorem

FORMATS = {"md": "Markdown", "tex": "LaTeX", "html": "Web page", "pdf": "PDF"}
READER_NAMES = {"mathematician": "Mathematician", "lean_learner": "Learning Lean",
                "undergraduate": "Undergraduate", "exact": "Exact"}
KATEX_CDN = "https://cdnjs.cloudflare.com/ajax/libs/KaTeX/0.16.9"


class ExportError(Exception):
    pass


# ---------------------------------------------------------------------------
# What goes into a document
# ---------------------------------------------------------------------------

def _depths(root: Node) -> dict[str, int]:
    """How deep each part of a proof lies among its parts: 0 for the proof itself."""
    found: dict[str, int] = {}

    def visit(node: Node, depth: int) -> None:
        if node.is_subproof:
            found[node.id] = depth
            depth += 1
        for child in node.children:
            visit(child, depth)

    visit(root, 0)
    return found


def _has_reading(thm: Theorem, entry: dict | None, reader: str) -> bool:
    if thm.root is None or thm.status != "verified":
        return False
    if reader == "exact":
        return True
    saved = (entry or {}).get("subproofs", {})
    return all(isinstance(saved.get(sub.id, {}).get(reader), list) for sub in thm.subproofs())


def _gap(gone: int) -> str:
    """What a summary says about the sentences that were taken out of it."""
    if not gone:
        return ""
    return ("(One sentence of this summary did not pass its check and is left out.)" if gone == 1
            else f"({gone} sentences of this summary did not pass their check and are left out.)")


def collect(doc: Document, explanations: dict | None, reader: str, ids: list[str] | None = None) -> dict:
    """Everything a document of one reading holds, whatever its format."""
    if reader not in READER_NAMES:
        raise ExportError(f"There is no reading called {reader!r}.")
    saved = (explanations or {}).get("theorems", {})
    proofs, left_out, unproved = [], 0, []
    for thm in doc.theorems:
        if ids is not None and thm.id not in ids:
            continue
        entry = saved.get(thm.id)
        if not _has_reading(thm, entry, reader):
            left_out += thm.root is not None and thm.status == "verified"
            if thm.status in ("error", "incomplete"):
                unproved.append(f"{thm.label} ({'Lean reports an error' if thm.status == 'error' else 'it uses sorry'})")
            continue
        depths = _depths(thm.root)
        base = thm.root.opening_goal()
        argued = principles.headings(thm)
        explained: set[str] = set()
        parts = []
        for sub in thm.subproofs():
            is_root = sub is thm.root
            plain = "Proof" if is_root else (sub.label or "part of the proof")
            lines = sub.exact(None if is_root else base)
            headings = argued(sub, lines)
            if reader == "exact":
                items = [{"text": line["text"], "lean": line["lean"], "exact": True, "fixed": False, "depth": line["depth"]}
                         for line in lines]
                title = plain
                placed = principles.place(headings, [{"lines": [i]} for i in range(len(lines))])
            else:
                part = entry["subproofs"][sub.id]
                items = [{"text": item.get("said") or item["text"], "lean": "" if item.get("said") else item.get("lean", ""),
                          "exact": bool(item.get("exact")) and not item.get("said"), "fixed": bool(item.get("fixed")),
                          "said": bool(item.get("said")), "depth": 0} for item in part[reader]]
                title = part.get("title") or plain
                placed = principles.place(headings, part[reader])
            for i, item in enumerate(items):
                item["heads"] = [_head(h, reader, explained) for h in placed.get(i, ())]
            parts.append({"title": title[:1].upper() + title[1:], "depth": depths.get(sub.id, 0),
                          "head": "" if is_root else sub.head.splitlines()[0], "items": items})
        overview = [] if reader == "exact" else [
            item["text"] for item in ((entry or {}).get("overview", {}).get(reader) or [])]
        by = (((entry or {}).get("overview", {}).get("by") or {}).get(reader) or {}).get("name", "") if overview else ""
        gone = ((entry or {}).get("overview", {}).get("dropped") or {}).get(reader, 0) if overview else 0
        proofs.append({"name": thm.label, "statement": thm.statement, "doc": thm.doc, "rests": [r["text"] for r in thm.rests],
                       "conventions": conventions.notes(thm),
                       "overview": overview,
                       "overview_gap": _gap(gone), "overview_by": by,
                       "parts": parts, "shape": thm.shape(), "pieces": thm.pieces,
                       "source": doc.source.slice(thm.start, thm.end)})
    if not proofs:
        if not any(t.root is not None and t.status == "verified" for t in doc.theorems):
            raise ExportError("There is nothing to export: this file has no proof with steps that Lean accepted.")
        raise ExportError("Nothing to export yet: no proof here has the " + READER_NAMES[reader]
                          + " reading. Explain a proof first, or export the Exact reading.")
    model = (explanations or {}).get("model")
    named = ("The headings, such as \"Proof by cases\", name the principle by which each set of steps argues; fixed rules "
             "read it from the proof Lean built, with no model. "
             if any(item["heads"] for p in proofs for part in p["parts"] for item in part["items"]) else "")
    if reader == "exact":
        made = ("Exact reading. Every line was assembled by fixed rules from the goals Lean records before "
                "and after each step of the proof. No AI model wrote or reworded any of it. " + named).strip()
    else:
        shortened = any(re.search(r"\[(?:\\ldots|…)\]", part["title"]) for p in proofs for part in p["parts"])
        made = (f"{READER_NAMES[reader]} reading. What is given and what is to be proved is put into words by fixed "
                "rules, from Lean's record, and so are "
                + ("" if reader == "lean_learner" else "the steps that bring in something new, make an assumption or split the proof, and ")
                + "the titles of the parts" + (", where […] stands for what a title leaves out. " if shortened else ". ")
                + f"What is said of the {'' if reader == 'lean_learner' else 'other '}steps was written by an AI model ({model or 'unknown'}) "
                "as a restatement of the Exact reading, which is assembled by fixed rules from the goals Lean records "
                "before and after each step. Every sentence of the model was checked against the lines it restates, by fixed rules and "
                "by a second model pass. Where no sentence passed, "
                + ("the line of the Exact reading is shown and marked as Lean's record. " if reader == "lean_learner" else
                   "the step is put into words by fixed rules as well, from Lean's record, and set in from the margin. ") + named
                + _summary_note([p for p in proofs if p["overview"]])
                + "A sentence that passed can still be wrong: Lean has checked the proof, not this text. "
                + caution(reader, model).strip())
    return {"file": Path(doc.file).name, "lean": doc.environment or f"Lean {doc.lean_version}",
            "reader": reader, "reader_name": READER_NAMES[reader], "made": made, "proofs": proofs,
            "left_out": left_out,
            "unproved": "Also in this file, and not proved: " + "; ".join(unproved) + "." if unproved else ""}


def _head(heading: dict, reader: str, explained: set[str]) -> dict:
    """The principle that a set of steps argues by, for the document of one reader. What the principle is,
    is told to an undergraduate, the first time that it occurs in a proof."""
    about = heading["about"] if reader == "undergraduate" and heading["about"] not in explained else ""
    explained.add(heading["about"])
    return {**heading["text"][reader], "about": about, "within": heading["level"] > 0}


def _by(proof: dict) -> str:
    """Who wrote the summary, where it was not the model of the steps."""
    return f" (by {proof['overview_by']})" if proof.get("overview_by") else ""


def _summary_note(proofs: list[dict]) -> str:
    """What the head of the document says about the summaries in it, by who wrote them."""
    if not proofs:
        return ""
    others = list(dict.fromkeys(p["overview_by"] for p in proofs if p["overview_by"]))
    own = any(not p["overview_by"] for p in proofs)
    note = ("\"In short\", at the head of a longer proof, is a summary of it, checked the same way; a sentence "
            "of it that did not pass was left out. ")
    if own:
        note += (("Where the same model wrote it, it" if others else "It") + " can be wrong too: in an audit on 40 "
                 "proofs the model had not met, one summary sentence in 10 was marked wrong. ")
    if others:
        note += (("Some summaries were" if own else "The summaries were") + f" written and checked by {', '.join(others)} "
                 "instead" + (": in an audit none of that model's 392 summary sentences was marked wrong (the auditors "
                              "were Claude models too)" if any(o.startswith("claude-opus-5-5 ") for o in others) else "")
                 + ". ")
    return note


def _paragraphs(items: list[dict]) -> list[list[dict]]:
    """The items of a part as they stand on the page: what fixed code says of a goal or a step and a
    line of Lean's record each by itself, the model's sentences between them run together."""
    out: list[list[dict]] = []
    alone = lambda item: item["exact"] or item["fixed"] or item["said"]
    for item in items:
        if alone(item) or not out or alone(out[-1][0]) or item["heads"]:
            out.append([item])
        else:
            out[-1].append(item)
    return out


def _shape_text(shape: dict | None) -> str:
    if not shape or not shape["steps"]:
        return ""

    def n(k: int, one: str, many: str) -> str:
        return f"{k} {one if k == 1 else many}"

    bits = [n(shape["steps"], "step", "steps") + (f" in {shape['parts']} parts" if shape["parts"] > 1 else "")]
    if shape["searches"]:
        bits.append(n(shape["searches"], "step is", "steps are") + " found by an automatic tactic")
    if shape["lemmas"]:
        bits.append("names " + n(len(shape["lemmas"]), "lemma", "lemmas") + ": "
                    + ", ".join(f"`{l}`" for l in shape["lemmas"]))
    return "; ".join(bits) + "."


# ---------------------------------------------------------------------------
# Markdown
# ---------------------------------------------------------------------------

def _md_head(head: dict) -> str:
    return (f"**{head['name']}**" + (f" — {head['detail']}" if head["detail"] else "")
            + (f"  \n*{head['about']}*" if head["about"] else ""))  # two spaces: a new line


def to_markdown(data: dict) -> str:
    out = [f"# {data['file']}: {data['reader_name']} reading", "",
           f"*{data['made']}*", "", f"Checked by Lean ({data['lean']}). Made with ProofLens.", ""]
    for proof in data["proofs"]:
        out += [f"## {proof['name']}", ""]
        if proof["doc"]:
            out += [proof["doc"], ""]
        out += ["```lean", proof["statement"], "```", ""]
        for note in proof["rests"]:
            out += [f"**{note}**", ""]
        if proof["conventions"]:
            out += [conventions.HEAD, "", *(f"- {note}" for note in proof["conventions"]), ""]
        if proof["overview"]:
            out += [f"**In short{_by(proof)}.** " + " ".join(proof["overview"])
                    + (f" *{proof['overview_gap']}*" if proof.get("overview_gap") else ""), ""]
        for part in proof["parts"]:
            marks = "#" * min(3 + part["depth"], 6)
            out += [f"{marks} {part['title']}" + (f" (`{part['head']}`)" if part["head"] else ""), ""]
            if data["reader"] == "exact":
                for item in part["items"]:
                    step, indent = f"`{item['lean'].splitlines()[0]}` " if item["lean"] else "", "  " * item["depth"]
                    for head in item["heads"]:  # a line of its own between the steps
                        out += [*([""] if out[-1] else []), indent + _md_head(head), ""]
                    out.append(f"{indent}- {step}{item['text']}")
                out.append("")
                continue
            for together in _paragraphs(part["items"]):
                item = together[0]
                for head in item["heads"]:
                    out += [_md_head(head), ""]
                if not item["exact"]:
                    out += [("> " if item["said"] else "") + " ".join(each["text"] for each in together), ""]
                    continue
                step = f"`{item['lean'].splitlines()[0]}` " if item["lean"] else ""
                out += [f"> **Lean's record:** {step}{item['text']}", ""]
        shape = _shape_text(proof["shape"])
        if shape:
            out += [f"*Size of the proof: {shape}*", ""]
        out += ["<details><summary>The proof in Lean</summary>", "", "```lean", proof["source"], "```", "",
                "</details>", ""]
    if data["unproved"]:
        out += [f"*{data['unproved']}*", ""]
    if data["left_out"]:
        out += [f"*{data['left_out']} more proof(s) in this file have no {data['reader_name']} reading yet "
                "and are not included.*", ""]
    return "\n".join(out)


# ---------------------------------------------------------------------------
# LaTeX
# ---------------------------------------------------------------------------

# Lean's symbols, as LaTeX can typeset them with amssymb alone (no Unicode fonts needed).
_SYMBOLS = {
    "ℕ": r"\mathbb{N}", "ℤ": r"\mathbb{Z}", "ℚ": r"\mathbb{Q}", "ℝ": r"\mathbb{R}", "ℂ": r"\mathbb{C}",
    "→": r"\to", "←": r"\leftarrow", "↔": r"\leftrightarrow", "↦": r"\mapsto", "⇒": r"\Rightarrow",
    "∀": r"\forall", "∃": r"\exists", "¬": r"\neg", "∧": r"\land", "∨": r"\lor", "⊢": r"\vdash",
    "≤": r"\le", "≥": r"\ge", "≠": r"\ne", "≡": r"\equiv", "≈": r"\approx", "≃": r"\simeq", "≅": r"\cong",
    "∣": r"\mid", "∤": r"\nmid", "∈": r"\in", "∉": r"\notin", "⊆": r"\subseteq", "⊂": r"\subset",
    "⊇": r"\supseteq", "∩": r"\cap", "∪": r"\cup", "∅": r"\emptyset", "∖": r"\setminus",
    "⋂": r"\bigcap", "⋃": r"\bigcup", "∑": r"\sum", "∏": r"\prod", "∫": r"\int", "∂": r"\partial",
    "×": r"\times", "·": r"\cdot", "•": r"\bullet", "∘": r"\circ", "∙": r"\bullet", "⬝": r"\cdot",
    "√": r"\surd", "∞": r"\infty", "⊤": r"\top", "⊥": r"\bot", "⊔": r"\sqcup", "⊓": r"\sqcap",
    "⟨": r"\langle", "⟩": r"\rangle", "⌊": r"\lfloor", "⌋": r"\rfloor", "⌈": r"\lceil", "⌉": r"\rceil",
    "‖": r"\|", "↑": r"\uparrow", "↓": r"\downarrow", "↪": r"\hookrightarrow", "⋯": r"\cdots",
    "↥": r"\underline{\uparrow}",  # Lean's own arrow, kept apart from the plain one
    "‹": r"\mbox{\guilsinglleft}", "›": r"\mbox{\guilsinglright}", "▸": r"\blacktriangleright",
    "✝": r"\dagger", "†": r"\dagger", "⊕": r"\oplus", "⊗": r"\otimes", "≪": r"\ll", "≫": r"\gg",
    "∆": r"\Delta", "∇": r"\nabla", "⋆": r"\star", "∎": r"\blacksquare", "≺": r"\prec", "≼": r"\preceq",
    "⁅": r"[", "⁆": r"]", "⦃": r"\{\!|", "⦄": r"|\!\}", "𝓝": r"\mathcal{N}", "𝓤": r"\mathcal{U}",
    "𝔸": r"\mathbb{A}", "𝕜": r"\Bbbk", "ℙ": r"\mathbb{P}", "𝔼": r"\mathbb{E}", "ℓ": r"\ell",
    "α": r"\alpha", "β": r"\beta", "γ": r"\gamma", "δ": r"\delta", "ε": r"\varepsilon", "ζ": r"\zeta",
    "η": r"\eta", "θ": r"\theta", "ι": r"\iota", "κ": r"\kappa", "λ": r"\lambda", "μ": r"\mu", "ν": r"\nu",
    "ξ": r"\xi", "π": r"\pi", "ρ": r"\rho", "σ": r"\sigma", "τ": r"\tau", "υ": r"\upsilon", "φ": r"\varphi",
    "ϕ": r"\phi", "χ": r"\chi", "ψ": r"\psi", "ω": r"\omega", "Γ": r"\Gamma", "Δ": r"\Delta", "Θ": r"\Theta",
    "Λ": r"\Lambda", "Ξ": r"\Xi", "Π": r"\Pi", "Σ": r"\Sigma", "Φ": r"\Phi", "Ψ": r"\Psi", "Ω": r"\Omega",
    "ϖ": r"\varpi", "ϑ": r"\vartheta", "ϱ": r"\varrho", "ς": r"\varsigma", "ϰ": r"\varkappa",
    # The signs of Mathlib's notation, by how many of its files they stand in: `⟶` in 1,589 of them.
    "⟶": r"\longrightarrow", "⟵": r"\longleftarrow", "⟷": r"\longleftrightarrow", "⟹": r"\Longrightarrow",
    "⥤": r"\mathrel{\overset{\rightharpoonup}{\rightharpoondown}}", "⋙": r"\ggg", "⋘": r"\lll", "⇑": r"\Uparrow", "⇓": r"\Downarrow",
    "⇐": r"\Leftarrow", "⇔": r"\Leftrightarrow", "⨆": r"\bigsqcup", "⨅": r"\mathop{\sqcap}", "⧸": r"\big/", "⁄": "/",
    "≌": r"\mathrel{\overset{\backsim}{=}}", "↧": r"\overline{\downarrow}", "⟦": r"[\![", "⟧": r"]\!]", "⊣": r"\dashv",
    "↾": r"\upharpoonright", "↿": r"\upharpoonleft", "◁": r"\triangleleft", "▷": r"\triangleright", "◃": r"\triangleleft",
    "⊲": r"\vartriangleleft", "⊳": r"\vartriangleright", "⊴": r"\trianglelefteq", "⊵": r"\trianglerighteq",
    "⟪": r"\langle\!\langle", "⟫": r"\rangle\!\rangle", "⦋": r"\underline{[}", "⦌": r"\underline{]}", "⟮": r"\big(", "⟯": r"\big)",
    "ℵ": r"\aleph", "ℶ": r"\beth", "⨁": r"\bigoplus", "⨂": r"\bigotimes", "⨀": r"\bigodot", "⋀": r"\bigwedge", "⋁": r"\bigvee",
    "∐": r"\coprod", "⨿": r"\amalg", "⨯": r"\mathbin{\pmb{\times}}", "⅟": r"{}^{1}\!/", "§": r"\S", "≍": r"\asymp", "⟂": r"\perp",
    "⊞": r"\boxplus", "⊟": r"\boxminus", "⊠": r"\boxtimes", "⊡": r"\boxdot", "±": r"\pm", "∓": r"\mp", "−": "-", "⤳": r"\rightsquigarrow",
    "⋖": r"\lessdot", "⋗": r"\gtrdot", "⩿": r"\mathrel{\underline{\lessdot}}", "ᗮ": r"{}^{\perp}", "ᘁ": r"{}^{\vee}", "⇨": r"\mathrel{\pmb{\Rightarrow}}",
    "↘": r"\searrow", "↗": r"\nearrow", "↙": r"\swarrow", "↖": r"\nwarrow", "○": r"\bigcirc", "◯": r"\bigcirc", "∼": r"\sim", "∗": r"\ast",
    "∠": r"\angle", "∡": r"\measuredangle", "∢": r"\sphericalangle", "∥": r"\parallel", "∦": r"\nparallel", "⊨": r"\vDash", "⊭": r"\nvDash",
    "⊩": r"\Vdash", "⊑": r"\sqsubseteq", "⊒": r"\sqsupseteq", "⊏": r"\sqsubset", "⊐": r"\sqsupset", "∮": r"\oint", "⨍": r"{-}\mkern-17mu\int",
    "￢": r"\pmb{\neg}", "°": r"{}^{\circ}", "≟": r"\overset{?}{=}", "∋": r"\ni", "∌": r"\not\ni", "⇉": r"\rightrightarrows", "⇄": r"\rightleftarrows",
    "⇌": r"\rightleftharpoons", "⊙": r"\odot", "⊚": r"\circledcirc", "⊛": r"\circledast", "⊖": r"\ominus", "⊘": r"\oslash", "□": r"\square",
    "△": r"\triangle", "▽": r"\triangledown", "⋊": r"\rtimes", "⋉": r"\ltimes", "′": r"{}^{\prime}", "⊃": r"\supset", "⊻": r"\veebar",
    "⊼": r"\barwedge", "↠": r"\twoheadrightarrow", "↣": r"\rightarrowtail", "⤏": r"\dashrightarrow", "♯": r"\sharp", "♭": r"\flat",
    "♮": r"\natural", "⋮": r"\vdots", "⋱": r"\ddots", "⋔": r"\pitchfork", "⋈": r"\bowtie", "≰": r"\nleq", "≮": r"\nless", "≱": r"\ngeq",
    "≯": r"\ngtr", "⊈": r"\nsubseteq", "⊄": r"\not\subset", "⊊": r"\subsetneq", "⊋": r"\supsetneq", "≢": r"\not\equiv", "≀": r"\wr",
    "∝": r"\propto", "⋅": r"\cdot", "⋄": r"\diamond", "◇": r"\Diamond", "∸": r"\mathbin{\dot{-}}", "≻": r"\succ", "≽": r"\succeq",
    "≲": r"\lesssim", "≳": r"\gtrsim", "≐": r"\doteq", "≜": r"\triangleq", "∁": r"\complement", "∄": r"\nexists", "⊎": r"\uplus",
    "℘": r"\wp", "ℏ": r"\hbar", "⌜": r"\ulcorner", "⌝": r"\urcorner", "⌞": r"\llcorner", "⌟": r"\lrcorner", "⊸": r"\multimap",
    "✶": r"\star", "★": r"\bigstar", "‼": "!!",
    **{greek: rf"\mathrm{{{latin}}}" for greek, latin in zip("ΑΒΕΖΗΙΚΜΝΟΡΤΥΧ", "ABEZHIKMNOPTYX")},  # TeX has these as Latin letters only
}
_TEXT_ESCAPES = {"\\": r"\textbackslash{}", "{": r"\{", "}": r"\}", "$": r"\$", "&": r"\&", "#": r"\#",
                 "%": r"\%", "_": r"\_", "^": r"\textasciicircum{}", "~": r"\textasciitilde{}",
                 "<": r"\textless{}", ">": r"\textgreater{}", "|": r"\textbar{}", "\"": r"\textquotedbl{}",
                 "…": r"\ldots{}", "’": "'", "‘": "`", "“": "``", "”": "''", "–": "--", "—": "---",
                 "«": r"\guillemotleft{}", "»": r"\guillemotright{}",
                 # a diagram drawn in a comment: X ───> Y
                 **dict.fromkeys("─━", "-{}"), **dict.fromkeys("│┃", r"\textbar{}"), **dict.fromkeys("┌┐└┘├┤┬┴┼", "+")}


@lru_cache(maxsize=None)
def _tex_sign(ch: str) -> str | None:
    """A sign as a command for math mode: one of the table, or a letter in a style of its own (𝒜, 𝔭), raised or lowered
    (Cᵒᵖ, sᶜ), which Unicode itself says. None for any other."""
    if ch in _SYMBOLS:
        return _SYMBOLS[ch]
    plain, style = unicodedata.normalize("NFKC", ch), unicodedata.name(ch, "")
    said = plain if re.fullmatch(r"[A-Za-z0-9+=()-]", plain) else _SYMBOLS.get(plain)
    if len(plain) != 1 or plain == ch or said is None:
        return None
    place = unicodedata.decomposition(ch).partition(" ")[0]
    if place in ("<super>", "<sub>"):
        return f"{'^' if place == '<super>' else '_'}{{{said}}}"
    if "DOUBLE-STRUCK" in style and (plain.isupper() or plain == "k"):
        return r"\Bbbk" if plain == "k" else f"\\mathbb{{{said}}}"
    if "SCRIPT" in style and plain.isupper():
        return f"\\mathcal{{{said}}}"
    if "FRAKTUR" in style or "BLACK-LETTER" in style:
        return f"\\mathfrak{{{said}}}"
    return f"\\mathsf{{{said}}}" if "SANS-SERIF" in style else f"\\mathbf{{{said}}}"


def _tex_char(ch: str) -> str:
    """One character of Lean code or of prose outside a formula."""
    if ch in _TEXT_ESCAPES:
        return _TEXT_ESCAPES[ch]
    if ord(ch) < 128:
        return ch
    if (sign := _tex_sign(ch)) is not None:
        return f"\\ensuremath{{{sign}}}"
    if ch.isalpha() and ord(ch) < 0x250:  # accented Latin letters: inputenc handles them
        return ch
    return f"\\ensuremath{{\\langle\\mathrm{{U{ord(ch):04X}}}\\rangle}}"  # shown, never dropped


def _tex_text(text: str) -> str:
    return "".join(_tex_char(ch) for ch in text)


def _tex_code_char(ch: str) -> str:
    """One character of Lean code. In a typewriter font TeX would still join some pairs of
    characters into one sign ('' into a closing quote, -- into a dash): `{}` keeps them apart."""
    return ch + "{}" if ch in "'`-," else _tex_char(ch)


def _tex_code(code: str) -> str:
    """Lean code inside \\texttt: line breaks allowed at spaces, every symbol typeset."""
    return "\\texttt{" + "".join("\\ " if ch == " " else _tex_code_char(ch) for ch in code) + "}"


# What KaTeX knows and amsmath with amssymb does not: the page would show it, and the document would not compile.
_KATEX_ONLY = {"lt": "<", "gt": ">", "bm": r"\boldsymbol", "mathscr": r"\mathcal", "lcm": r"\operatorname{lcm}", "fint": r"{-}\mkern-17mu\int",
               **{letter: rf"\mathbb{{{letter}}}" for letter in "NZQRC"}}


def _letter(m: re.Match) -> str:
    r"""\mathbb{k} and \mathbb{1}: the fonts of amssymb have other signs in the places of small letters and digits."""
    return r"\Bbbk" if m[1] + m[2] == "bbk" else rf"\mathbf{{{m[2]}}}" if m[1] == "bb" else rf"\mathit{{{m[2]}}}"


def _tex_math(math: str) -> str:
    """A formula written for KaTeX: raw Unicode in it is put as commands. TeX weighs all the places where a line may
    end, so the ones a long formula has besides its relations and operators are put as the last resort."""
    math = re.sub(r"\\math(bb|cal)\s*\{\s*([a-z0-9])\s*\}", _letter, math)
    math = re.sub(r"\\(" + "|".join(_KATEX_ONLY) + r")(?![A-Za-z])", lambda m: _KATEX_ONLY[m[1]], math)
    math = re.sub(r"(\\\\\s+)\[", r"\1{}[", math)  # a bracket that begins a line of cases, not the room to leave above that line
    math = linebreaks.breakable(math, "\\penalty900 ")
    math = re.sub(r"[⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻ⁱⁿ]{2,}", lambda m: f"^{{{unicodedata.normalize('NFKC', m[0])}}}", math)  # x⁻¹: raised once, not twice
    return "".join(ch if ord(ch) < 128 or (sign := _tex_sign(ch)) is None else sign + " " for ch in math)


_PIECES_RE = re.compile(r"(\$[^$]*\$|`[^`]+`)")


def _tex_prose(text: str, math: bool = True) -> str:
    """Prose with `code` and, where `math`, $formulas$ in it. The Exact reading has no
    formulas: a dollar sign in it is a character of Lean."""
    out = []
    for piece in _PIECES_RE.split(text) if math else re.split(r"(`[^`]+`)", text):
        if math and len(piece) > 1 and piece.startswith("$") and piece.endswith("$"):
            out.append("$" + _tex_math(piece[1:-1]) + "$")
        elif len(piece) > 2 and piece.startswith("`") and piece.endswith("`"):
            out.append(_tex_code(piece[1:-1]))
        else:
            out.append(_tex_text(piece))
    return "".join(out)


def _tex_block(code: str) -> str:
    """A block of Lean code. `alltt` keeps the layout and still typesets the symbols."""
    lines = ["".join(_tex_code_char(ch) for ch in line) for line in code.split("\n")]
    return "\\begin{alltt}\\small\n" + "\n".join(lines) + "\n\\end{alltt}"


_TEX_HEAD = r"""\documentclass[11pt]{article}
% Made by ProofLens. Compiles with pdfLaTeX, XeLaTeX or LuaLaTeX; needs only amsmath, amssymb and alltt.
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{amsmath,amssymb}
\usepackage{alltt}
\usepackage[margin=1in]{geometry}
\usepackage{parskip}
\newenvironment{leanrecord}{\begin{quote}\small\textbf{Lean's record:} }{\end{quote}}
\newenvironment{byrules}{\begin{quote}}{\end{quote}}
\sloppy
"""


def _tex_head(head: dict, math: bool) -> str:
    return (f"\\textbf{{{_tex_prose(head['name'], math)}}}" + (f" --- {_tex_prose(head['detail'], math)}" if head["detail"] else "")
            + (f"\\\\\n\\emph{{{_tex_prose(head['about'], math)}}}" if head["about"] else ""))


def to_latex(data: dict) -> str:
    exact = data["reader"] == "exact"
    out = [_TEX_HEAD, f"\\title{{{_tex_code(data['file'])}\\\\[4pt]\\large {_tex_text(data['reader_name'])} reading}}",
           "\\author{}", "\\date{}", "\\begin{document}", "\\maketitle", "",
           f"\\noindent\\emph{{{_tex_text(data['made'])}}}", "",
           f"\\noindent Checked by Lean ({_tex_text(data['lean'])}). Made with ProofLens.", ""]
    levels = ["\\subsection*", "\\subsubsection*", "\\paragraph"]
    for proof in data["proofs"]:
        out += [f"\\section*{{{_tex_code(proof['name'])}}}", ""]
        if proof["doc"]:
            out += [_tex_prose(proof["doc"], math=False), ""]
        out += [_tex_block(proof["statement"]), ""]
        for note in proof["rests"]:
            out += [f"\\noindent\\textbf{{{_tex_text(note.replace('`', ''))}}}", ""]
        if proof["conventions"]:
            out += ["\\noindent " + _tex_text(conventions.HEAD), "\\begin{itemize}",
                    *("\\item " + _tex_prose(note) for note in proof["conventions"]), "\\end{itemize}", ""]
        if proof["overview"]:
            out += [f"\\noindent\\textbf{{In short{_tex_text(_by(proof))}.}} " + " ".join(_tex_prose(s) for s in proof["overview"])
                    + (f" \\emph{{{_tex_text(proof['overview_gap'])}}}" if proof.get("overview_gap") else ""), ""]
        for part in proof["parts"]:
            head = f" ({_tex_code(part['head'])})" if part["head"] else ""
            out += [f"{levels[min(part['depth'], 2)]}{{{_tex_prose(part['title'], not exact)}{head}}}", ""]
            if exact:
                out.append("\\begin{itemize}")
                for item in part["items"]:
                    step = _tex_code(item["lean"].splitlines()[0]) + "\\quad " if item["lean"] else ""
                    indent = f"\\hspace*{{{item['depth'] * 1.5}em}}" if item["depth"] else ""
                    out += [f"\\item[] {indent}{_tex_head(head, math=False)}" for head in item["heads"]]
                    out.append(f"\\item {indent}{step}{_tex_prose(item['text'], math=False)}")
                out += ["\\end{itemize}", ""]
                continue
            for together in _paragraphs(part["items"]):
                item = together[0]
                for head in item["heads"]:
                    out += [f"\\noindent {_tex_head(head, math=True)}\\nopagebreak", ""]
                if not item["exact"]:
                    said = " ".join(_tex_prose(each["text"]) for each in together)
                    out += [f"\\begin{{byrules}}{said}\\end{{byrules}}" if item["said"] else said, ""]
                    continue
                step = _tex_code(item["lean"].splitlines()[0]) + "\\quad " if item["lean"] else ""
                out += [f"\\begin{{leanrecord}}{step}{_tex_prose(item['text'], math=False)}\\end{{leanrecord}}", ""]
        shape = _shape_text(proof["shape"])
        if shape:
            out += [f"\\noindent\\emph{{Size of the proof: {_tex_prose(shape, math=False)}}}", ""]
        out += ["\\noindent\\textbf{The proof in Lean.}", _tex_block(proof["source"]), ""]
    if data["unproved"]:
        out += [f"\\noindent\\emph{{{_tex_text(data['unproved'])}}}", ""]
    if data["left_out"]:
        out += [f"\\noindent\\emph{{{data['left_out']} more proof(s) in this file have no "
                f"{_tex_text(data['reader_name'])} reading yet and are not included.}}", ""]
    out.append("\\end{document}")
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------------------
# A web page, and a PDF printed from it
# ---------------------------------------------------------------------------

_PAGE_STYLE = """
:root { --ink: #1d1f23; --muted: #5d626b; --line: #d9d6cd; --code: #f3f1ea; --ok: #1d7a46; }
* { box-sizing: border-box; }
body { margin: 0 auto; max-width: 46rem; padding: 2.5rem 1.5rem 4rem; color: var(--ink); background: #fff;
  font: 17px/1.6 "Iowan Old Style", "Palatino Linotype", Palatino, Georgia, serif; }
h1 { font-size: 1.6rem; margin: 0 0 .3rem; }
h1 code, h2 code { font-size: .92em; background: none; padding: 0; }
h2 { font-size: 1.25rem; margin: 2.6rem 0 .6rem; padding-top: 1rem; border-top: 1px solid var(--line); }
h3 { font-size: 1.05rem; margin: 1.4rem 0 .4rem; }
h4, h5 { font-size: .98rem; margin: 1.1rem 0 .3rem; }
h3 code, h4 code, h5 code { font-weight: 400; color: var(--muted); }
code, pre { font-family: ui-monospace, "Cascadia Code", Consolas, Menlo, monospace; font-size: .82em; }
code { background: var(--code); padding: 1px 4px; border-radius: 4px; }
pre { background: var(--code); border-radius: 8px; padding: .7rem .9rem; white-space: pre-wrap; overflow-wrap: anywhere;
  line-height: 1.5; }
pre code { background: none; padding: 0; font-size: 1em; }
.made { color: var(--muted); font-size: .9rem; font-style: italic; font-family: system-ui, "Segoe UI", sans-serif; }
.env { color: var(--muted); font-size: .9rem; font-family: system-ui, "Segoe UI", sans-serif; }
.short { border-left: 3px solid var(--ok); padding-left: .9rem; }
.record { font: .88rem/1.5 system-ui, "Segoe UI", sans-serif; background: var(--code); border-radius: 8px;
  padding: .5rem .8rem; margin: .6rem 0; }
.byrules { border-left: 2px solid var(--line); padding-left: .8rem; margin: .5rem 0; }
.record b { font-size: .72rem; text-transform: uppercase; letter-spacing: .05em; color: var(--muted); margin-right: .5rem; }
.record code { background: #fff; }
.pp { color: #2f5fd0; font: .92rem/1.5 system-ui, "Segoe UI", sans-serif; margin: 1rem 0 .3rem; break-after: avoid; }
.pp.within { font-size: .86rem; }
.pp code { background: none; padding: 0; }
.pp .how, .pp .about { color: var(--muted); }
ul.exact { list-style: none; padding: 0; font: .92rem/1.5 system-ui, "Segoe UI", sans-serif; }
ul.exact li { margin: 0 0 .45rem; }
ul.exact li.pp { margin: .85rem 0 .3rem; }
ul.exact code.step { display: block; background: none; padding: 0; color: var(--muted); }
.size { color: var(--muted); font-size: .88rem; font-family: system-ui, "Segoe UI", sans-serif; }
details { margin-top: .8rem; }
summary { cursor: pointer; color: var(--muted); font: .9rem system-ui, "Segoe UI", sans-serif; }
@media print {
  body { max-width: none; padding: 0; font-size: 11.5pt; }
  h2 { break-after: avoid; } h3, h4, h5 { break-after: avoid; }
  pre, .record, .short { break-inside: avoid; }
  details > summary { display: none; }
}
"""


# A piece of a formula that cannot be broken and is wider than the text is set smaller: paper does not scroll.
_FIT = """
const fit = () => {
  const pieces = [];
  document.querySelectorAll('.base').forEach(b => { b.style.fontSize = ''; });
  document.querySelectorAll('p, li, h3, h4, h5').forEach(p => p.querySelectorAll('.base').forEach(b => {
    const part = p.clientWidth / b.scrollWidth;
    if (part < 1) pieces.push([b, Math.max(98 * part, 40)]);
  }));
  pieces.forEach(([b, size]) => { b.style.fontSize = size + '%'; });
};
addEventListener('resize', fit);
"""


def _h(text: str) -> str:
    """Prose as HTML: escaped, with `code` marked. Formulas stay as $...$ for KaTeX."""
    return re.sub(r"`([^`]+)`", r"<code>\1</code>", html.escape(text, quote=False))


def _hm(text: str) -> str:
    """The same for a text whose dollar signs hold formulas: a long one may go on in the next line."""
    return _h(linebreaks.in_text(text))


def _html_class(head: dict) -> str:
    return "pp within" if head["within"] else "pp"  # an argument within an argument


def _html_head(head: dict, math: bool) -> str:
    put = _hm if math else _h
    return (f"<b>{put(head['name'])}</b>" + (f' <span class="how">— {put(head["detail"])}</span>' if head["detail"] else "")
            + (f'<br><span class="about">{put(head["about"])}</span>' if head["about"] else ""))


def to_html(data: dict, katex_base: str = KATEX_CDN, open_source: bool = False) -> str:
    exact = data["reader"] == "exact"
    title = f"{data['file']}: {data['reader_name']} reading"
    out = ["<!doctype html>", '<html lang="en">', "<head>", '<meta charset="utf-8">',
           '<meta name="viewport" content="width=device-width, initial-scale=1">',
           f"<title>{html.escape(title)} · ProofLens</title>",
           f'<link rel="stylesheet" href="{katex_base}/katex.min.css">',
           f"<style>{_PAGE_STYLE}</style>", "</head>", "<body>",
           f"<h1><code>{html.escape(data['file'])}</code>: {html.escape(data['reader_name'])} reading</h1>",
           f'<p class="made nomath">{html.escape(data["made"])}</p>',
           f'<p class="env nomath">Checked by Lean ({html.escape(data["lean"])}). Made with ProofLens.</p>']
    for proof in data["proofs"]:
        out.append(f'<h2 class="nomath"><code>{html.escape(proof["name"])}</code></h2>')
        if proof["doc"]:
            out.append(f'<p class="nomath">{_h(proof["doc"])}</p>')
        out.append(f'<pre class="nomath"><code>{html.escape(proof["statement"])}</code></pre>')
        out += [f'<p class="nomath"><strong>{_h(note)}</strong></p>' for note in proof["rests"]]
        if proof["conventions"]:
            out.append(f'<div class="conventions"><p>{_h(conventions.HEAD)}</p><ul>'
                       + "".join(f"<li>{_hm(note)}</li>" for note in proof["conventions"]) + "</ul></div>")
        if proof["overview"]:
            out.append(f'<p class="short"><b>In short{html.escape(_by(proof))}.</b> ' + " ".join(_hm(s) for s in proof["overview"])
                       + (f' <span class="nomath"><i>{html.escape(proof["overview_gap"])}</i></span>'
                          if proof.get("overview_gap") else "") + "</p>")
        for part in proof["parts"]:
            tag = f"h{min(3 + part['depth'], 5)}"
            head = f' <code class="nomath">{html.escape(part["head"])}</code>' if part["head"] else ""
            cls = ' class="nomath"' if exact else ""
            out.append(f"<{tag}{cls}>{(_h if exact else _hm)(part['title'])}{head}</{tag}>")
            if exact:
                out.append('<ul class="exact nomath">')
                for item in part["items"]:
                    out += [f'<li class="{_html_class(head)}" style="margin-left:{item["depth"] * 1.4}rem">{_html_head(head, False)}</li>'
                            for head in item["heads"]]
                    step = f'<code class="step">{html.escape(item["lean"].splitlines()[0])}</code>' if item["lean"] else ""
                    out.append(f'<li style="margin-left:{item["depth"] * 1.4}rem">{step}{_h(item["text"])}</li>')
                out.append("</ul>")
                continue
            for together in _paragraphs(part["items"]):
                item = together[0]
                out += [f'<p class="{_html_class(head)}">{_html_head(head, True)}</p>' for head in item["heads"]]
                if not item["exact"]:
                    out.append(('<p class="byrules">' if item["said"] else "<p>") + " ".join(_hm(each["text"]) for each in together) + "</p>")
                    continue
                step = f"<code>{html.escape(item['lean'].splitlines()[0])}</code> " if item["lean"] else ""
                out.append(f'<div class="record nomath"><b>Lean\'s record</b>{step}{_h(item["text"])}</div>')
        shape = _shape_text(proof["shape"])
        if shape:
            out.append(f'<p class="size nomath">Size of the proof: {_h(shape)}</p>')
        out.append(f'<details class="nomath"{" open" if open_source else ""}><summary>The proof in Lean</summary>'
                   f'<pre><code>{html.escape(proof["source"])}</code></pre></details>')
    if data["unproved"]:
        out.append(f'<p class="size nomath">{_h(data["unproved"])}</p>')
    if data["left_out"]:
        out.append(f'<p class="size nomath">{data["left_out"]} more proof(s) in this file have no '
                   f'{html.escape(data["reader_name"])} reading yet and are not included.</p>')
    out += [f'<script defer src="{katex_base}/katex.min.js"></script>',
            f"<script>{_FIT}</script>",
            f'<script defer src="{katex_base}/contrib/auto-render.min.js" onload="renderMathInElement(document.body, '
            "{delimiters: [{left: '$', right: '$', display: false}], throwOnError: false, "
            r"macros: {'\\lcm': '\\operatorname{lcm}', '\\fint': '{-}\\mkern-17mu\\int', '\\C': '\\mathbb{C}', '\\Q': '\\mathbb{Q}'}, "
            "ignoredClasses: ['nomath']}); fit(); document.fonts.ready.then(fit); document.title += ' '\"></script>",
            "</body>", "</html>"]
    return "\n".join(out) + "\n"


def find_browser() -> str | None:
    """A Chromium browser that can print a page to PDF without a window. Edge ships with Windows."""
    for name in ("msedge", "chrome", "chromium", "google-chrome", "chromium-browser"):
        found = shutil.which(name)
        if found:
            return found
    roots = [os.environ.get(v) for v in ("PROGRAMFILES(X86)", "PROGRAMFILES", "LOCALAPPDATA")]
    for root in filter(None, roots):
        for rel in (r"Microsoft\Edge\Application\msedge.exe", r"Google\Chrome\Application\chrome.exe"):
            path = Path(root) / rel
            if path.is_file():
                return str(path)
    return None


def html_to_pdf(page: Path, pdf: Path, timeout: int = 120) -> None:
    """Print `page` (a file) to `pdf` with a browser that is not shown."""
    browser = find_browser()
    if browser is None:
        raise ExportError("A PDF is printed with Microsoft Edge or Chrome, and neither was found. "
                          "Export a web page instead and print it from your browser.")
    pdf = pdf.resolve()  # the browser does not start in our folder
    pdf.parent.mkdir(parents=True, exist_ok=True)
    if pdf.exists():
        pdf.unlink()
    profile = tempfile.mkdtemp(prefix="prooflens-pdf-")  # never the user's own profile
    try:
        command = [browser, "--headless=new", "--disable-gpu", "--no-first-run", "--disable-extensions",
                   f"--user-data-dir={profile}", "--no-pdf-header-footer", "--virtual-time-budget=20000",
                   f"--print-to-pdf={pdf}", page.resolve().as_uri()]
        try:
            proc = stopping.start(command, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, errors="replace",
                                  stdin=subprocess.DEVNULL, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
            try:
                said = proc.communicate(timeout=timeout)[1]
            except subprocess.TimeoutExpired:
                stopping.end_process(proc)
                raise
        except (OSError, subprocess.TimeoutExpired) as e:
            raise ExportError(f"The browser did not finish printing the PDF ({e}).") from e
        # Edge (since version 159) hands the page to another process and returns before the
        # file is there, so the file is waited for and not only the command.
        end = time.monotonic() + (PDF_WAIT if proc.returncode == 0 else 1)
        while not _whole_pdf(pdf):
            if time.monotonic() > end:
                raise ExportError("The browser printed no PDF. " + (said or "").strip()[-300:])
            time.sleep(0.1)
    finally:
        for _ in range(20):  # that other process may hold the profile for a moment longer
            shutil.rmtree(profile, ignore_errors=True)
            if not Path(profile).exists():
                break
            time.sleep(0.25)


PDF_WAIT = 60  # seconds for the file to appear once the browser has taken the page


def _whole_pdf(pdf: Path) -> bool:
    """Whether the file is there and written to its end."""
    try:
        data = pdf.read_bytes()
    except OSError:  # not there yet, or still held by the browser
        return False
    return data.startswith(b"%PDF") and b"%%EOF" in data[-64:]


def export(doc: Document, explanations: dict | None, reader: str, kind: str, target: Path,
           ids: list[str] | None = None, katex_dir: Path | None = None) -> Path:
    """Write one reading to `target` in the format `kind` and return the file written.
    `katex_dir`: a local copy of KaTeX, so that a PDF can be made with no network."""
    if kind not in FORMATS:
        raise ExportError(f"Unknown format {kind!r}. Choose one of: {', '.join(FORMATS)}.")
    data = collect(doc, explanations, reader, ids)
    target = target.with_suffix("." + kind)
    # Made whole elsewhere first: a document of that name that is there already is replaced by a
    # finished one, or stays as it is.
    if kind == "md":
        made = to_markdown(data)
    elif kind == "tex":
        made = to_latex(data)
    elif kind == "html":
        made = to_html(data)
    else:
        base = katex_dir.resolve().as_uri() if katex_dir and katex_dir.is_dir() else KATEX_CDN
        with tempfile.TemporaryDirectory(prefix="prooflens-page-", ignore_cleanup_errors=True) as folder:
            page, pdf = Path(folder) / "page.html", Path(folder) / "page.pdf"
            page.write_text(to_html(data, katex_base=base, open_source=True), encoding="utf-8")
            html_to_pdf(page, pdf)
            made = pdf.read_bytes()
    try:
        (safely.write_bytes if isinstance(made, bytes) else safely.write_text)(target, made)
    except PermissionError as e:
        raise ExportError(f"{target} could not be written. If it is open in another program, close it there, or choose "
                          "another name or folder.") from e
    except OSError as e:
        raise ExportError(f"{target} could not be written: {e.strerror or e}. Choose another name or folder.") from e
    return target


def default_name(doc: Document, reader: str) -> str:
    return f"{Path(doc.file).stem} - {READER_NAMES.get(reader, reader)} reading"


__all__ = ["AUDIENCES", "FORMATS", "ExportError", "collect", "default_name", "export", "find_browser",
           "html_to_pdf", "to_html", "to_latex", "to_markdown"]
