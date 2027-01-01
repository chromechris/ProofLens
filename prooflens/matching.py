"""Whether the formulas of a sentence are those of Lean's lines.

Most of what a model gets wrong about a step of a long proof is a formula: `v'` written for `v`,
one of two maps with nearly the same name for the other, a set told as its closure, a bracket
moved so that a factor lands under the fraction bar. The line itself has the formula, and
`openings` writes it in ordinary notation without a model, so each formula of a sentence can be
looked up. Both are first brought to one form in which nothing is left that is only a matter of
writing (spaces, signs of multiplication, casts, brackets that say nothing). A formula that is
nowhere in its part of the proof is not judged: the sentence is asked for again, and in the end
gives way to the words of fixed code. No model is involved."""
from __future__ import annotations

import re
import unicodedata
from difflib import SequenceMatcher
from functools import lru_cache

from .compose import _GREEK
from .formula import defined

_MATH = re.compile(r"\$([^$]*)\$")

# --- LaTeX as signs -------------------------------------------------------------------------------

_SIGN = {**_GREEK, "epsilon": "ε", "phi": "φ", "iota": "ι", "ell": "ℓ", "leq": "≤", "le": "≤", "geq": "≥", "ge": "≥", "neq": "≠",
         "ne": "≠", "lt": "<", "gt": ">", "in": "∈", "notin": "∉", "ni": "∋", "subseteq": "⊆", "subset": "⊂", "subsetneq": "⊂", "supseteq": "⊇", "supset": "⊃", "supsetneq": "⊃",
         "cap": "∩", "cup": "∪", "bigcap": "⋂", "bigcup": "⋃", "setminus": "\\", "backslash": "\\", "emptyset": "∅", "varnothing": "∅",
         "to": "→", "rightarrow": "→", "longrightarrow": "→", "implies": "→", "mapsto": "↦", "Rightarrow": "→",
         "land": "∧", "wedge": "∧", "lor": "∨", "vee": "∨", "neg": "¬", "lnot": "¬", "forall": "∀", "exists": "∃",
         "iff": "↔", "leftrightarrow": "↔", "Leftrightarrow": "↔", "Longleftrightarrow": "↔", "sum": "∑", "prod": "∏", "int": "∫", "fint": "⨍",
         "sqrt": "√", "infty": "∞", "partial": "∂", "mid": "|", "vert": "|", "lvert": "|", "rvert": "|", "nmid": "∤", "|": "‖",
         "lVert": "‖", "rVert": "‖", "Vert": "‖", "parallel": "‖", "cdot": "", "times": "×", "bullet": "", "ast": "⋆", "star": "⋆",
         "uparrow": "", "circ": "∘", "gg": "≫", "ggg": "⋙", "equiv": "≡", "dots": "⋯", "ldots": "⋯", "cdots": "⋯", "langle": "⟨",
         "rangle": "⟩", "lfloor": "⌊", "rfloor": "⌋", "lceil": "⌈", "rceil": "⌉", "bot": "⊥", "top": "∞", "sqcup": "⊔", "sqcap": "⊓",
         "otimes": "⊗", "oplus": "⊕", "perp": "⟂", "colon": ":", "prime": "'", "hookrightarrow": "↪", "simeq": "≃", "cong": "≅",
         "bigsqcup": "⨆", "approx": "≈", "sim": "~", "Pi": "Π", "dagger": "✝", "complement": "c", "vdash": "⊢", "pmod": "%", "bmod": "%",
         "Bbbk": "𝕜", "bar": "overline", "hat": "hat", "widehat": "hat", "widetilde": "tilde"}
_FUNCTIONS = {"sin", "cos", "tan", "cot", "sinh", "cosh", "tanh", "log", "ln", "exp"}  # \\cos^2 x is (cos x)^2
_WORDS = {"log", "exp", "sin", "cos", "tan", "cot", "sinh", "cosh", "tanh", "arcsin", "arccos", "arctan", "ln", "max", "min", "sup",
          "inf", "lim", "limsup", "liminf", "det", "dim", "ker", "deg", "gcd", "lcm", "arg", "hom", "Pr", "aleph"}
_SAYS_NOTHING = {"left", "right", "big", "Big", "bigg", "Bigg", "bigl", "bigr", "Bigl", "Bigr", "biggl", "biggr", "quad", "qquad",
                 "displaystyle", "textstyle", "limits", "nolimits", "mathstrut", "mathbin", "mathrel", "mathop"}
_LETTERS = {"text", "operatorname", "mathrm", "mathbf", "mathsf", "mathit", "mathcal", "mathfrak", "textbf", "textit", "textrm",
            "mathscr", "boldsymbol"}
_DOUBLE = {"N": "ℕ", "Z": "ℤ", "Q": "ℚ", "R": "ℝ", "C": "ℂ", "k": "𝕜", "K": "𝕂", "F": "𝔽", "P": "ℙ", "1": "𝟙"}
_LOW = str.maketrans("₀₁₂₃₄₅₆₇₈₉ᵢⱼₖₗₘₙₚₛₜₓₐₑₒᵣᵤᵥ", "0123456789ijklmnpstxaeoruv")
_HIGH = {"⁰": "0", "¹": "1", "²": "2", "³": "3", "⁴": "4", "⁵": "5", "⁶": "6", "⁷": "7", "⁸": "8", "⁹": "9", "ⁿ": "n"}

_LATEX = re.compile(r"\\(?P<command>[A-Za-z]+)\*?|\\(?P<sign>.)|(?P<number>\d+(?:\.\d+)?)|(?P<letter>[^\W\d_])|(?P<other>.)", re.S)
_RAISED = r"\u1d2c-\u1d61\u1d78\u1d9b-\u1dbf\u02b0-\u02ff"  # the letters of sᶜ, Cᵒᵖ, Aᵀ
_LETTER = r"(?![" + _RAISED + r"])[\w✝!?]"
_IDENTIFIER = r"(?![" + _RAISED + r"])[^\W\d](?:" + _LETTER + r")*'*(?:\.(?![" + _RAISED + r"])[^\W\d](?:" + _LETTER + r")*'*|\.\d+)*"
_LEAN = re.compile(r"(?P<field>(?<=[)\]}⟩'⋆ᶜ₊⊤⊥])\.(?:" + _IDENTIFIER + r"|\d+))|(?P<name>" + _IDENTIFIER + r")|(?P<number>\d+(?:\.\d+)?)|(?P<power>[⁰¹²³⁴⁵⁶⁷⁸⁹ⁿ]+(?![ᵐ]))|(?P<inverse>⁻¹(?!'))|(?P<raised>[" + _RAISED + r"]+)|(?P<other>.)", re.S)
_OPEN, _CLOSE = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⟦": "⟧", "⦃": "⦄", "⌊": "⌋", "⌈": "⌉"}, set(")]}⟩⟧⦄⌋⌉")
_ENDS = {"Icc": "[]", "Ioo": "][", "Ico": "[[", "Ioc": "]]"}  # an open end is written ]a, b[ here
_BOUNDS = {"Ici": ("[", "∞["), "Ioi": ("]", "∞["), "Iic": ("]-∞", "]"), "Iio": ("]-∞", "[")}
_NOT_WRITTEN = {"coeff", "toProd", "castSucc", "toFun", "val", "coe", "obj", "map"}  # `p.coeff i` is $p_i$, `F.obj X` is $F(X)$
_NAMESPACES = re.compile(r"^(?:(?:Pi|[A-Z][A-Za-z]{2,})\.)+")  # not the F of `F.IsUniform`
_CALLED = {"logb": "log", "supp": "support", "id": "1"}
_SAID = {"and": "∧", "or": "∨", "iff": "↔", "if and only if": "↔", "implies": "→", "in": "∈", "divides": "|", "such that": ",", "with": ",",
         "where": ",", "there is": "", "we have": ",", "it holds that": ",", "for all": "∀", "for some": "∃"}
_UP = r"\\(?:text|operatorname|mathrm)"


def _plain(letters: str) -> str:
    """𝒰, 𝓕, ℓ and the like as plain letters: in LaTeX the kind of letter is a matter of taste. (ℝ is not R.)"""
    return "".join(c if c in "ℕℤℚℝℂℙ𝕜𝕂𝔽" or c < "\u2000" else unicodedata.normalize("NFKC", c) for c in letters)


def _turned_ends(m: re.Match) -> str:
    """`[a, b[` and `]a, b]`, as some write an interval with an open end."""
    low, _, high = m[2].partition(",")
    if "infty" in high:
        return "\\text{" + ("Ici" if m[1] == "[" else "Ioi") + "}(" + low + ")"
    return "\\text{" + {"[[": "Ico", "][": "Ioo", "]]": "Ioc"}[m[1] + m[3]] + "}(" + m[2] + ")"


def _of_latex(text: str) -> list:
    """The formula as a flat list of tokens: ("a", an atom), ("s", a sign), brackets as signs, and "⦇ ⦈" for LaTeX's own braces."""
    text = re.sub(r"\\mathbb\s*\{?\s*(\w)\s*\}?", lambda m: _DOUBLE.get(m[1], m[1]), text)
    if re.search(r"\\f?int(?![A-Za-z])|⨍", text):  # dμ(x), dμ and dx as Lean has them: ∂μ
        text = re.sub(r"(?:\\partial(?![A-Za-z])|\\(?:text|mathrm|operatorname)\s*\{\s*d\s*\}|(?<![A-Za-z\\{(])d(?=\s*\\?[A-Za-z]))\s*"
                      r"(\\[A-Za-z]+(?:_\w|_\{\w+\})?|[A-Za-z](?:_\w|_\{\w+\})?)\s*(?:\(\s*\w+'*\s*\))?", r" \\partial \1 ", text)
    text = re.sub(r"\^\s*(?:\*|\\ast(?![a-z])|\\star(?![a-z])|\{\s*(?:\*|\\ast|\\star)\s*\})", r"\\star ", text)
    text = re.sub(r"\\(?:text|mathrm)\{\s*([a-z ]+?)[\s,]*\}", lambda m: _SAID.get(m[1], m[0]), text)
    if re.search(r"\bfun\b", text):
        text = re.sub(r"\\Rightarrow(?![A-Za-z])", r"\\mapsto", text)
    text = re.sub(r"\\lambda\s+(\w'*)\s*(?:\\(?:mapsto|Rightarrow|to)(?![A-Za-z])|\.|,)", r"\1 \\mapsto ", text)
    text = re.sub(r"\\to\s*_?\s*\{?\s*L\s*\[[^\[\]]*\]\s*\}?", r"\\to ", text)  # →L[𝕜]
    text = re.sub(r"([+*-]|\\cdot)\s*[\^_]\s*(?:v(?![a-z])|\{\s*(?:\\text\{)?v\}\}?)", r"\1 ", text)  # +ᵥ, *ᵥ
    text = re.sub(r"\\(otimes|to|simeq|cong)\s*(?:_\s*(?:\{[^{}]*\}|\\?\w+)|\[[^\[\]]*\])", r"\\\1 ", text)  # over which ring
    text = re.sub(r"\^\s*\{?\s*\\(?:text|mathrm|mathsf|operatorname)\{\s*(?:comp|complement|c|C)\s*\}\s*\}?|\^\s*\{?\s*\\complement\s*\}?", "^c ", text)
    text = re.sub(r"([\[\]])([^\[\]]{1,60}?,[^\[\]]{1,60}?)([\[\]])", lambda m: m[0] if m[1] + m[3] == "[]" else _turned_ends(m), text)
    # Lean's dots: `Metric.closedBall`, `s.tail.toSet`, however much of it is set as text.
    text = re.sub(_UP + r"\{\s*[A-Z][A-Za-z]{2,}\s*\}\s*\.(?=\s*[A-Za-z\\])|(?:(?<![A-Za-z\\])[A-Z][A-Za-z]{2,}|\\?\bPi)\.(?=[A-Za-z])", "", text)
    text = re.sub(r"\s*\.\s*(?:" + _UP + r"\{\s*)?(succ|" + "|".join(sorted(_NOT_WRITTEN)) + r")(?![A-Za-z_])(?!\s*\}?\s*_)(?:\s*\})?",
                  lambda m: "+1 " if m[1] == "succ" else " ", text)
    text = re.sub(r"(\\\||\\rVert|\\Vert)\s*_\s*(?:\{[^{}]*\}|\\?\w+|\+)", r"\1 ", text)  # the norm of which space
    text = re.sub(r"(?<=[\w)}\]'])\s*\.(?=\s*[A-Za-z\\])|(?<=[A-Za-z)}\]'])\s*\.(?=\d)", " ", text)
    text = re.sub(r"\\[dt]?binom\s*\{((?:[^{}]|\{[^{}]*\})*)\}\s*\{((?:[^{}]|\{[^{}]*\})*)\}", r"\\text{choose}(\1, \2)", text)
    out, at = [], 0
    while m := _LATEX.match(text, at):
        at = m.end()
        kind, said = m.lastgroup, m[m.lastgroup]
        if kind == "command":
            if said in ("frac", "dfrac", "tfrac"):
                out.append(("s", "frac"))
            elif said in _LETTERS:
                nxt = re.compile(r"\s*\{([^{}]*)\}").match(text, at)
                if nxt and said in ("text", "operatorname", "mathrm", "textrm", "mathsf", "mathbf", "mathit", "textit", "textbf"):
                    at = nxt.end()
                    out += [t for w in re.split(r"\s+", nxt[1].replace("\\_", "_").strip()) if w for t in _of_lean(w)]
            elif said in _SAYS_NOTHING:
                continue
            elif said in _WORDS:
                out.append(("a", said))
            elif said == "id":
                out.append(("a", "1"))
            else:
                sign = _SIGN.get(said, said)
                if sign:
                    out.append(("a", _plain(sign)) if sign.isalpha() or sign == "∞" else ("s", "|" if sign == "‖" else sign))
        elif kind == "sign":
            if said in "{}":
                out.append(("s", said))
            elif said == "|":
                out.append(("s", "|"))
            elif said not in ",;:! \\":
                out.append(("a", said) if said == "_" else ("s", said))
            elif said == "\\":
                out.append(("s", "\\\\"))
        elif kind in ("number", "letter"):
            out.append(("a", _plain(said)))
        elif said in "{}":
            out.append(("s", "⦇" if said == "{" else "⦈"))
        elif said == "'":
            if out and out[-1][0] == "a":
                out[-1] = ("a", out[-1][1] + "'")
            else:
                out.append(("s", "'"))
        elif said not in " ~\n\t&":
            out += _of_lean(said) if said not in "_^" else [("s", said)]
    return out


def _of_lean(text: str) -> list:
    out = []
    text = re.sub(r"[*⬝]ᵥ|ᵥ\*", "*", re.sub(r"([+-])ᵥ", r"\1", re.sub(r"‖[ₑ₊]", "‖", text)))  # a matrix times a vector, x + v
    text = text.replace("⟫_", "⟫ ").replace("=>", "↦").replace("⇒", "↦")
    text = re.sub(r"([⊗→≃↪])[ₗₜₐₘₖₛ]*(?:L(?=\[))?\[[^\[\]]*\]", r"\1", text)
    text = re.sub(r"(?<=\^)\[([^\[\]]*)\]", r"(\1)", text)  # f^[n]
    text = re.sub(r"\[S?Z?P?MOD ([^\[\]]+?)(?: • ⊤)?\]", r"% (\1)", text)
    for m in _LEAN.finditer(text):
        kind, said = m.lastgroup, m[m.lastgroup]
        if kind in ("name", "field"):
            if said == "fun":
                continue
            said = re.sub(r"(?<=[^\W\d_])_(?=\d+'*(?:\.|$))", "", _NAMESPACES.sub("", said).translate(_LOW))  # x_1, which LaTeX sets like x₁
            for i, part in enumerate(said.split(".")):
                if part and (part not in _NOT_WRITTEN or not i):
                    out += [("s", "+"), ("a", "1")] if part == "succ" and i else [("a", _plain(_CALLED.get(part, part)))]
        elif kind == "number":
            out.append(("a", _plain(said)))
        elif kind == "raised":
            out += [("s", "^"), ("a", unicodedata.normalize("NFKC", said).replace("x", "×"))]
        elif kind == "power":
            out += [("s", "^"), ("a", "".join(_HIGH[c] for c in said))]
        elif kind == "inverse":
            out += [("s", "^"), ("s", "-"), ("a", "1")]
        elif said not in " \n\t↑⇑↥*•·₊ₑ~":
            out.append(("s", {"∣": "|", "‖": "|", "⟶": "→", "λ": "", "○": "∘", "⊤": "∞", "⟪": "⟨", "⟫": "⟩"}.get(said, said))
                       if said not in "ϕ𝕜𝟙∞" else ("a", {"ϕ": "φ"}.get(said, _plain(said))))
    return out


# --- one form for both ------------------------------------------------------------------------------

_LOOSE = set("+-±=≠<≤>≥∈∉∋⊆⊂∪∩\\∧∨→↔↦∀∃¬|:,%≡∘≫⋙⊔⊓≃≅≈×∑∏∫⨍⋃⋂⨆⨅")  # after one of these a bracket may matter, and it does around them
_BIG = set("∑∏∫⨍⋃⋂⨆⨅∀∃")
_MARK = "\x01"  # after a name of three letters or more, whose first arguments may be left out: `valuation K x`
_AROUND = set("+-=≠<≤>≥∈∉⊆⊂∧∨→↔↦,;")


def _groups(tokens: list, at: int = 0, until: str = "") -> tuple[list, int]:
    """The tokens with what stands in brackets as one: ("g", opening, [...], closing)."""
    out = []
    while at < len(tokens):
        kind, said = tokens[at]
        if kind == "s" and said in ("⦇", *_OPEN):
            closing = "⦈" if said == "⦇" else ")]" if said in "([" else _OPEN[said]
            inside, after = _groups(tokens, at + 1, closing)
            end = tokens[after][1] if after < len(tokens) else ""
            out.append(("g", said, _bound_commas(inside), end))
            at = after + 1
        elif kind == "s" and until and said in until:
            return out, at
        elif kind == "s" and (said == "⦈" or said in _CLOSE):
            at += 1  # one that nothing opened
        else:
            out.append((kind, said))
            at += 1
    return out, at


def _bound_commas(items: list) -> list:
    """The comma in `∑ i ∈ s, f i` ends what the sign brings in; it is no comma between two things."""
    if ("s", ",") not in items or not any(t[0] == "s" and t[1] in _BIG or t == ("s", "↦") for t in items[:items.index(("s", ","))]):
        return items
    return [("s", ";") if t == ("s", ",") else t for t in items]


def _split(items: list) -> list[list]:
    parts = [[]]
    for item in items:
        if item == ("s", ","):
            parts.append([])
        else:
            parts[-1].append(item)
    return parts


def _write(items: list) -> str:
    """The form of what stands at one level."""
    out: list[str] = []
    i = 0
    while i < len(items):
        item = items[i]
        before = items[i - 1] if i else ("s", "")
        if item[0] == "a":
            name = item[1]
            pair = items[i + 1] if i + 1 < len(items) else ("s", "")
            if name in _ENDS and pair[0] == "g" and pair[2].count(("s", ",")) == 1:  # Icc(a, b)
                left, right = _ENDS[name]
                out.append(left + ";".join(_write(p) for p in _split(pair[2])) + right)
                i += 2
                continue
            if name in _ENDS and i + 2 < len(items) and items[i + 1][0] != "s" and items[i + 2][0] != "s":
                left, right = _ENDS[name]
                out.append(f"{left}{_within(items[i + 1])};{_within(items[i + 2])}{right}")
                i += 3
                continue
            if name in _BOUNDS and i + 1 < len(items) and items[i + 1][0] != "s":
                left, right = _BOUNDS[name]
                out.append(f"{left}{_within(items[i + 1])};{right}" if right == "∞[" else f"{left};{_within(items[i + 1])}{right}")
                i += 2
                continue
            if len(name) > 2 and name.isalpha():
                name += _MARK
            if item[1] in _FUNCTIONS and pair == ("s", "^") and i + 3 < len(items) and items[i + 3][0] != "s":
                out.append(f"({name}{_operand(items[i + 3])})^{_operand(items[i + 2])}")
                i += 4
                continue
            if item[1] == "star" and pair[0] != "s":
                out.append(_operand(pair) + "⋆")
                i += 2
                continue
            out.append(name)
        elif item[0] == "s":
            if item[1] == "frac" and i + 2 < len(items):
                out += [_operand(items[i + 1]), "/", _operand(items[i + 2])]
                i += 3
                continue
            if item[1] == "⋆" and before[0] == "s" and i + 1 < len(items) and items[i + 1][0] != "s":
                out.append(_operand(items[i + 1]) + "⋆")  # ⋆U for U⋆
                i += 1
            elif item[1] == "_":
                if i > 0 and i + 2 < len(items) and items[i - 1][0] == "s" and items[i - 1][1] in _BIG and items[i + 1][0] == "a":
                    out.append(items[i + 1][1] + ";")  # \sum_l x_l
                    i += 1
            elif item[1] == "^" and i + 1 < len(items):
                nxt = items[i + 1]
                if nxt[0] == "g":
                    inner = _within(nxt)
                    out.append("^" + (inner if len(nxt[2]) == 1 or re.fullmatch(r"-1|\w+\^-1", inner) else f"({inner})"))
                    i += 2
                    continue
                out.append("^")
            else:
                out.append({":": "∈", ",": ";"}.get(item[1], item[1]))
        else:
            _, opening, inside, closing = item
            inner = _within(item)
            follows = items[i + 1] if i + 1 < len(items) else ("s", "")
            applied = before[0] in ("a", "g") or before in (("s", "_"), ("s", "'"))
            if opening == "(" and ("s", "∘") in inside and follows[0] in ("a", "g") and all(t[0] != "s" or t[1] in "∘_'" for t in inside):
                out.append("".join(_operand(t) if t[0] == "g" else t[1] for t in inside if t[0] != "s" or t[1] == "'"))  # (f ∘ g) x is f (g x)
                i += 1
                continue
            if opening in "{⦃[" and before[0] == "s" and before[1] in _BIG:  # ∀ {x : α}
                out.append(inner)
            elif opening in "{⟨⟦⦃⌊⌈":
                out.append(opening + inner + closing)
            elif opening == "⦇":
                if before == ("s", "_") and i > 1 and items[i - 2][0] == "s" and items[i - 2][1] in _BIG:
                    out.append(inner + ";")
                else:
                    out.append(f"({inner})" if before == ("s", "_") and _has_sign(inside) or before == ("s", "√") and len(inside) > 1 else inner)
            elif ("s", ",") in inside:
                parts = [_write(p) for p in _split(inside)]
                if applied and opening == "(" and closing == ")":  # f(x, y): Lean's f x y
                    out += [f"({p})" if _has_sign(q) else p for p, q in zip(parts, _split(inside))]
                else:
                    ends = {"(": "]", ")": "["}
                    out.append(ends.get(opening, opening) + ";".join(parts) + ends.get(closing, closing))
            elif opening == "[" or closing == "]":
                out.append("[" + inner + "]")
            else:
                typed = [k for k, t in enumerate(inside) if t == ("s", ":")]
                if len(typed) == 1 and not (before[0] == "s" and before[1] in _BIG) and len(inside) - typed[0] <= 3 \
                        and not any(t[0] == "s" for t in inside[typed[0] + 1:]):  # (n : ℝ)
                    inside = inside[:typed[0]]
                    inner = _write(inside)
                if (before == ("s", "") or before[0] == "s" and before[1] in _AROUND) and (follows == ("s", "") or follows[0] == "s" and follows[1] in _AROUND) \
                        and all(t[0] != "s" or t[1] in "+-_'" for t in inside) and not (before == ("s", "-") and _has_sign(inside)):
                    out.append(inner)  # k + (t + 1)
                    i += 1
                    continue
                tight = before in (("s", "/"), ("s", "√"), ("s", "^")) or follows == ("s", "^")
                whole = len(items) == 1 or before[0] == "s" and before[1] in _BIG
                out.append(inner if whole or len(inside) == 1 or not (_has_sign(inside) or tight) else f"({inner})")
        i += 1
    said = "".join(out)
    said = re.sub(r"starRingEnd\x01[^\W\d_]", "overline" + _MARK, said)
    said = re.sub(r"(?<![\w)\]}'])0\+(?=[\w(])", "", said)
    said = re.sub(r"(?<=[\w)'])\+\d+(?:\+\d+)+(?![\w^(/!'])", lambda m: "+" + str(sum(map(int, m[0][1:].split("+")))), said)  # n+1+1 is n+2
    said = re.sub(r"\^-1\^(\w'*|\d+)(?![\w'])", r"^(-\1)", said)
    return re.sub(r"(?<![\w)\]}])1/(\w+|\((?:[^()]|\([^()]*\))*\))", r"\1^-1", said.replace("+-", "-"))


def _has_sign(items: list) -> bool:
    """Whether brackets around these may say something: `(f x)` is `f x`, `(a + b)` in a product is not `a + b`."""
    return any(t[0] == "s" and (t[1] in _LOOSE or t[1] in ("/", "frac")) for t in items)


def _within(item) -> str:
    return _write(item[2]) if item[0] == "g" else item[1]


def _operand(item) -> str:
    inner = _within(item)
    return inner if item[0] != "g" or len(item[2]) == 1 or len(item[2]) == 2 and item[2][1] == ("s", "!") else f"({inner})"


@lru_cache(maxsize=16384)  # the parts of a proof have most of what is known in common
def form(text: str, lean: bool = False) -> str:
    """A formula without all that is only a matter of writing. `lean`: it is Lean's text and not LaTeX."""
    tokens = _of_lean(text) if lean else _of_latex(text)
    return re.sub(r";+$|;(?=;)", "", _write(_groups(tokens)[0]))


def flat(said: str) -> str:
    """A form without its brackets, commas and marks: intervals and lists keep their commas."""
    return _bare(said).replace(_MARK, "")


def _bare(said: str) -> str:
    kept = re.sub(r"[\[\]{⟨](?:[^\[\]{}⟨⟩;]*;)+[^\[\]{}⟨⟩;]*[\[\]}⟩]", lambda m: m[0].replace(";", "\0"), said)
    return re.sub(r"[();]", "", kept).replace("\0", ";")


_LOOSER = re.compile(r"[=≠<≤>≥∈∉⊆⊂∘+∪∩]|(?<!\^)-")  # these bind less than a name and what it is put to


def _cuts(said: str, words: set[str]) -> tuple[set[int], set[int], set[int]]:
    """Where in the flat form of what is said no formula begins or ends: inside of one of these words. And where none with a
    sign that binds less begins, right after a word that is put to a thing (`card s`), nor ends, before one put behind it
    (`s.symm`), with no bracket or comma between."""
    there, at, ends = flat(said), [], []
    for i, c in enumerate(said):
        if c == _MARK:
            letters = re.search(r"[^\W\d_]*$", said[:i])[0]  # `s.symm` is ssymm: the name is the longest of the words that end here
            if name := next((letters[k:] for k in range(len(letters) - 2) if letters[k:] in words), ""):
                ends.append((len(at) - len(name), len(at), name))
        elif len(at) < len(there) and c == there[len(at)]:
            at.append(i)
    joined = lambda k: 0 < k < len(at) and not said[at[k - 1] + 1:at[k]].strip(_MARK)  # noqa: E731
    written = [(a, b) for a, b, name in ends if name not in _NOT_WRITTEN | {"hom"}]  # (hom f) x is f x to a reader
    return ({k for a, b, _ in ends for k in range(a + 1, b)}, {b for _, b in written if joined(b)}, {a for a, _ in written if joined(a)})


def _places(said: str, there: str) -> list[int]:
    """Where in a form the signs of its flat form stand."""
    at = []
    for i, c in enumerate(said):
        if len(at) < len(there) and c == there[len(at)]:
            at.append(i)
    return at


_TURNED_ROUND = str.maketrans("(){}⟨⟩[]", ")(}{⟩⟨][")
_MORE = re.compile(r"[-+*/^!\\∪∩⊔⊓×∘]")  # these bind more than a relation does


def _cut_off(said: str, start: int, end: int) -> bool:
    """Whether the piece of a formula that begins and ends here is a statement with something of its sides missing:
    `x ≤ y` in `x ≤ y + 1`, `b ≥ (∫ f` in `b ≥ (∫ f dμ) / c`, `b) = d` in `c (a + b) = d`."""
    return _runs_on(said, start, end) or _runs_on(said[::-1].translate(_TURNED_ROUND), len(said) - end, len(said) - start)


def _runs_on(said: str, start: int, end: int) -> bool:
    open_, relation = 0, False
    for c in said[start:end]:
        relation |= not open_ and bool(_RELATION.match(c))
        open_ = max(open_ + (c == "(") - (c == ")"), 0)
    if not relation:
        return False
    if not open_:
        return bool(_MORE.match(said, end))
    depth = 0
    for i in range(end, len(said)):
        depth += (said[i] == "(") - (said[i] == ")")
        if depth < 0:  # one that was opened in the piece
            depth, open_ = 0, open_ - 1
            if i + 1 < len(said) and not re.match(r"[)}⟩\]\[;|=≠<≤>≥∈∉⊆⊂∧∨→↔]", said[i + 1]):
                return True
            if not open_:
                break
    return False


def _under(said: str) -> str:
    """The form with those brackets only that say what is under a fraction bar."""
    out, open_ = [], []
    for i, c in enumerate(said):
        if c == "(":
            open_.append(i and said[i - 1] == "/")
        if c == "(" and not open_[-1] or c == ")" and not (open_.pop() if open_ else False) or c == ";":
            continue
        out.append(c)
    return "".join(out).replace(_MARK, "")


# --- what the lines have ------------------------------------------------------------------------------

_TURN = {"≤": "≥", "≥": "≤", "<": ">", ">": "<", "=": "=", "≠": "≠"}
_RELATION = re.compile(r"[=≠<≤>≥∈∉⊆⊂]")
_CONNECTIVE = re.compile(r"[∧∨→↔↦∀∃;]")
_REACHES = re.compile(r"[∀∃∑∏∫⨍⋃⋂⨆⨅↦]")  # what follows one of these belongs to it: no part of such a formula says anything alone
_BOUND = re.compile(r"(?:[∑∏∀∃⋃⋂⨆⨅]|[∫⨍]⁻?(?=\w+'*∈)|(?<=[{(]))((?:[^\W\d_]\d*'*)+)(?=[∈∉<≤>≥⊆;|])|((?:[^\W\d_]\d*'*)+)(?=↦)")  # ∫s;fx: over s


def _level(said: str, sign: re.Pattern) -> list[int]:
    """Where the signs stand that no bracket is around."""
    found, depth = [], 0
    for i, c in enumerate(said):
        depth += (c in "({⟨⌊⌈") - (c in ")}⟩⌋⌉")
        if depth == 0 and sign.match(c):
            found.append(i)
    return found


def _turned(said: str) -> str:
    """`b ≥ a` for `a ≤ b`, where the formula is that one statement; "" otherwise."""
    at = _level(said, _RELATION)
    if len(at) != 1 or _CONNECTIVE.search(flat(said)) or said[at[0]] not in _TURN:
        return ""
    return said[at[0] + 1:] + _TURN[said[at[0]]] + said[:at[0]]


def _any_letters(said: str) -> str:
    """The same with one mark for every letter that the formula brings in itself, as far as the brackets around it reach."""
    if not _BOUND.search(said):
        return said
    letters = list(re.finditer(r"[^\W\d_]\d*'*", said))
    own: set[int] = set()
    for m in _BOUND.finditer(said):
        names = set(re.findall(r"[^\W\d_]\d*'*", m[1] or m[2]))
        depth, end = 0, len(said)
        for i in range(m.start(), len(said)):
            depth += (said[i] in "({⟨") - (said[i] in ")}⟩")
            if depth < 0:
                end = i
                break
        own |= {x.start() for x in letters if m.start() <= x.start() < end and x[0] in names}
    return re.sub(r"[^\W\d_]\d*'*", lambda m: "#" if m.start() in own else m[0], said)


def _closes(said: str) -> bool:
    """Whether the bracket that opens it closes it."""
    depth = 0
    for i, c in enumerate(said):
        depth += (c == "(") - (c == ")")
        if depth == 0:
            return i == len(said) - 1
    return False


def ways(said: str) -> set[str]:
    """A form of Lean's, with the others that say the same."""
    found = {said, _turned(said)}
    if said[:1] == "¬":
        rest = said[2:-1] if said[1:2] == "(" and _closes(said[1:]) else said[1:]
        at = _level(rest, _RELATION)
        if len(at) == 1 and rest[at[0]] in "=∈" and not _level(rest, re.compile("[∧∨→↔∀∃]")):
            found.add(rest[:at[0]] + {"=": "≠", "∈": "∉"}[rest[at[0]]] + rest[at[0] + 1:])
    return found - {""}


def _other_ways(code: str) -> set[str]:
    """Lean's text without the kinds of the letters it brings in, with `support x` for `x.support`, and
    with a bar for `closure`."""
    bare = re.sub(r"\((\w[\w' ]*) : [^()]*\)(?=[^()]*, |(?: \(\w[\w' ]* : [^()]*\))+, )|(?<=[∀∃∑∏⋃⋂] )(\w[\w' ]*) : [^(),]*(?=, )", lambda m: m[1] or m[2], code)
    turned = re.sub(r"(?<![\w.)])([^\W\d_][₀-₉0-9]*'*|\([^()]*\))\.([a-z][A-Za-z]{2,})(?![\w.])", r"(\2 \1)", code)
    barred = re.sub(r"(?<![\w.])closure(?![\w.])", "overline", code)
    return {bare, turned, barred} - {code}


_NESTED = r"\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\)"  # a bracket with what is in it
_INTEGRAL = re.compile(rf"([∫⨍])⁻? (?:\((\w[\w'✝]*) : ((?:[^()]|{_NESTED})*)\)|(\w[\w'✝]*))(?: in ((?:[^,()]|{_NESTED})+))?, ")
_INTEGRAL_ENDS = re.compile(r" [∂=≠<≤>≥∈∉⊆⊂∧∨→↔]")
_PUT = re.compile(rf"((?:[\w.'✝↑]+|{_NESTED})(?: (?:[\w.'✝↑]+|{_NESTED}))*) (\w[\w'✝]*)")


def _on_paper(code: str) -> set[str]:
    """`∫ (x : Ω), f x ∂μ` with what is left out of it on paper: ∫ f(x) dμ(x), ∫_Ω f dμ, ∫ f dμ. What stands after `in` is kept."""
    if "∫" not in code and "⨍" not in code:
        return set()
    found = set()
    for kind, put in ((False, True), (False, False), (True, False)):
        out, at = "", 0
        for m in _INTEGRAL.finditer(code):
            x, depth, end = m[2] or m[4], 0, len(code)
            for i in range(m.end(), len(code)):
                depth += (code[i] in "([{⟨") - (code[i] in ")]}⟩")
                if depth < 0 or depth == 0 and _INTEGRAL_ENDS.match(code, i):
                    end = i
                    break
            place = m[5] or (m[3] if kind else "") or ""
            place = place.replace("..", ", ^ ") + " " if ".." in place else place + ", " if place else ""
            out += code[at:m.start()] + m[1] + " " + place
            body, at = code[m.end():end], m.end()
            if not put and (f := _PUT.fullmatch(body)) and f[2] == x and not re.search(rf"(?<![\w.]){re.escape(x)}(?![\w'])", f[1]):
                out, at = out + f[1] + ("" if code.startswith(" ∂", end) else f" ∂{x}"), end
        found.add(out + code[at:])
    return found - {code}


def _statement(lemma: str) -> list[re.Pattern]:
    """What a lemma states, as patterns that its instances fit: `∀ {a b : ℕ}, a + b - b = a` for x + 2 - 2 = x."""
    bound: set[str] = set()
    while m := re.match(r"∀ ((?:[({\[⦃][^(){}\[\]⦃⦄]*(?:\([^()]*\)[^(){}\[\]⦃⦄]*)*[)}\]⦄] ?)+|[^,()]*?), ", lemma):
        for names, kind in re.findall(r"(?:^|[({⦃ ])((?:[^\W\d][\w'✝]*(?: |(?= :)))+) ?: ([^(){}⦃⦄]*)", m[1]):
            bound |= set() if "→" in kind else set(names.split())
        lemma = lemma[m.end():]
    said = _any_letters(form(lemma, lean=True))
    cuts = [-1, *_level(said, re.compile("[→↔]")), len(said)]
    pieces = {flat(said), *(flat(said[a + 1:b]) for a, b in zip(cuts, cuts[1:]))}
    pieces |= {flat(said[a + 1:c]) for a, _, c in zip(cuts, cuts[1:], cuts[2:])}
    names = {n.translate(_LOW) for n in bound}
    found = []
    for piece in pieces:
        there = re.findall(r"[^\W\d_]\d*'*", piece)
        if len(piece) > 100 or not _RELATION.search(piece) or not names & set(there) or any(there.count(n) < 2 for n in names & set(there)):
            continue  # `a ≤ b` alone: anything fits that
        seen: set[str] = set()
        out = []
        for part in re.split(r"([^\W\d_]\d*'*)", piece):
            if part not in names:
                out.append(re.escape(part))
            elif part in seen:
                out.append(f"(?P=v{sorted(names).index(part)})")
            else:
                seen.add(part)
                out.append(f"(?P<v{sorted(names).index(part)}>[^=≠<≤>≥∈∉⊆⊂∧∨→↔]{{1,40}}?)")
        found.append(re.compile("".join(out)))
    return found


class Lines:
    """The formulas of some of Lean's lines. `write`: what fixed code makes of Lean's text in LaTeX, or None.
    `lemmas`: the statements of the lemmas that the steps name."""

    def __init__(self, codes, write, lemmas=()):
        self.lemmas = [p for lemma in lemmas for one in (lemma, *_other_ways(lemma)) for p in _statement(one)]
        self.exact: dict[str, None] = {}
        self.texts, self.write = {}, write
        for code in codes:
            said = {code}
            name, colon, says = code.partition(" : ")
            if colon and not re.search(r"[\s()∀∃{}]", name.strip().replace(" ", "")):
                says, value = defined(says)
                if m := re.fullmatch(r"fun ((?:[^\s(){}:]+ )+)(?:=>|↦) (.*)", value):
                    said.add(f"{name} {m[1]}= {m[2]}")
                said |= {says} | ({f"{name} = {value}"} if value else set())
                if says.startswith("Set ") and not value:
                    said |= {f"{n} ⊆ {says[4:]}" for n in name.split()}
                else:
                    said |= {f"{n} : {says}" for n in name.split()}
            said |= {other for one in list(said) for other in _other_ways(one)}
            self.texts.update(dict.fromkeys(sorted(said)))
        self.words = {word for text in self.texts for word in re.findall(r"[^\W\d_]{3,}", text)}
        self._take(form(one, lean=True) for text in self.texts for one in (text, *_on_paper(text)))

    def _take(self, forms) -> None:
        for one in forms:
            self.exact.update(dict.fromkeys(sorted(ways(one))))
        self.flat = {flat(x): x for x in self.exact}
        self.under = {_under(x) for x in self.exact if "/" in x}
        self.loose = {flat(x): x for x in map(_any_letters, self.exact)}

    def have(self, said: str) -> str:
        """Whether they have a formula: "yes", "brackets" (with other things under a fraction bar) or ""."""
        how = self._have(said)
        if self.write and (how != "yes" or "/" in said):
            # Putting all of Lean's text into LaTeX takes the longest, and most formulas are found without.
            write, self.write = self.write, None
            self._take(form(latex.strip("$")) for latex in map(write, self.texts) if latex)
            how = self._have(said)
        return how

    def _have(self, said: str) -> str:
        bare = flat(said)
        if not bare:
            return ""
        if self._stands(re.compile(re.escape(bare)), self.flat):
            return "brackets" if "/" in bare and not any(_under(said) in x for x in self.under) else "yes"
        loose = flat(_any_letters(said))
        if loose != bare and self._stands(re.compile(re.escape(loose)), self.loose):
            return "yes"
        if len(bare) < 160 and any(p.fullmatch(loose) or p.fullmatch(bare) for p in self.lemmas):
            return "yes"
        if _MARK in said:  # `valuation K x` told as valuation(x)
            left_out = re.compile(re.escape(_bare(said)).replace(re.escape(_MARK), r"(?:[A-Z𝕜𝕂𝔽ℝℂℚℤℕ]\d*'*){0,4}?"))
            return "yes" if self._stands(left_out, self.flat) else ""
        return ""

    def _stands(self, formula: re.Pattern, among: dict[str, str]) -> bool:
        """Whether one of them has it, and not only by its letters: `eval f` is not in `aeval f`, nor `n = s` in `n = s.card`."""
        for there, said in among.items():
            if not (m := formula.search(there)):
                continue
            inside, after, before = _cuts(said, self.words)
            at = _places(said, there)
            while m:
                a, b = m.span()
                if not (a in inside or b in inside or _LOOSER.search(m[0]) and (a in after or b in before)
                        or _RELATION.search(m[0]) and _cut_off(said, at[a], at[b - 1] + 1)):
                    return True
                m = formula.search(there, m.start() + 1)
        return False


def _parts(formula: str) -> list[str]:
    """What a formula consists of that says several things: `j, k ≥ N`, `a ≤ b < c`, "A and B"."""
    pieces = [form(p) for p in re.split(r"\\(?:text|mathrm)\{\s*(?:and|or|for|if|then|where|when|for all|for every|for some|otherwise)\b[^{}]*\}|\\q?quad", formula)]
    pieces = [q for p in pieces for q in _at_commas(p)]
    out = []
    for piece in pieces:
        if len(both := _level(piece, re.compile("↔"))) == 1:
            out += [piece[:both[0]], piece[both[0] + 1:]]  # A ↔ B, where the lines have A and B
            continue
        at = _level(piece, _RELATION)
        if len(at) > 1 and not _REACHES.search(piece):
            cuts = [-1, *at, len(piece)]
            out += [piece[cuts[i] + 1:cuts[i + 2]] for i in range(len(cuts) - 2)]
        else:
            out.append(piece)
    return [p for p in out if p]


def _at_commas(said: str) -> list[str]:
    """`x;y∈s` as x∈s and y∈s; `a=1;b=2` as the two."""
    if _REACHES.search(said):
        return [said]
    cuts = [-1, *_level(said, re.compile(";")), len(said)]
    parts = [said[a + 1:b] for a, b in zip(cuts, cuts[1:])]
    if len(parts) > 1 and all(re.fullmatch(r"\w+'*", p) for p in parts[:-1]) and (m := re.fullmatch(r"(\w+'*)([≤<≥>≠=∈∉⊆⊂].*)", parts[-1])):
        return [p + m[2] for p in parts[:-1]] + [parts[-1]]
    return parts


def strange(text: str, lines: Lines) -> list[tuple[str, str]]:
    """The formulas of a sentence that the lines do not have, each with what is wrong with it:
    "" (not there) or "brackets" (there, with other things under a fraction bar)."""
    found = []
    for formula in _MATH.findall(text):
        said = form(formula)
        if len(flat(said)) < (3 if _RELATION.search(said) else 4) or not re.search(r"[^\W\d_]", said):  # a name, $L^p$, 0 < 1
            continue
        how = {lines.have(x) for x in (said, _turned(said)) if x}
        if "yes" in how:
            continue
        parts = _parts(formula)
        if len(parts) > 1 and all(len(flat(p)) < 3 or "yes" in {lines.have(x) for x in (p, _turned(p)) if x} for p in parts):
            continue
        found.append((formula, "brackets" if "brackets" in how else ""))
    return found


def nearest(formula: str, codes) -> str:
    """The one of these texts of Lean's that a formula comes closest to, or "" if it is like none of them."""
    said, best = flat(form(formula)), (0.0, 0, "")
    for code in dict.fromkeys(codes):
        says = re.sub(r"^[^:(){}∀∃]+ : ", "", code)  # `h : 0 < n`
        for there in map(flat, ways(form(says, lean=True))):
            alike = sum(b.size for b in SequenceMatcher(None, said, there, autojunk=False).get_matching_blocks()) / len(said)
            best = max(best, (round(alike, 2), -len(there), code))
    return best[2] if best[0] >= 0.6 else ""
