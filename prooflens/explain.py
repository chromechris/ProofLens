"""Write the three explanations of each sub-proof, then audit them.

For every sub-proof and every reader there is one small job for the model:
write the explanation as a list of items, each citing the Lean steps it
describes. Each answer then goes through two audits:

  1. rule checks (this file, no model involved): every step is covered, every
     item points at real steps, no Lean jargon where the reader does not know
     Lean. If these fail, the model gets one chance to repair its answer.
  2. model review: a separate request that re-reads each item against the
     trace and reports anything the goals do not support.

The model only ever sees what Lean recorded (goals before and after each step,
lemma statements). It is never asked to guess what a tactic "probably" did.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
import time
from pathlib import Path

from .backends import AnswerError, BackendError
from .model import PART_KIND, Document, Node, Theorem

PROMPT_VERSION = "7"
AUDIENCES = ("mathematician", "lean_learner", "undergraduate")


class ExplainError(Exception):
    pass


BASE = """\
You are part of ProofLens, a tool that explains Lean 4 proofs to human readers.

Lean has already checked the proof you are given, so its correctness is not in question. \
Your job is to say, in natural language, what this particular proof does. You are given a \
trace that Lean itself recorded: every step the author wrote, the goal Lean had before the \
step, and what remained after it, plus the statements of the lemmas the proof used.

The trace is the only source of truth. Each item you write will be shown next to the Lean \
steps it cites, so the standard is: a reader who checks an item against those steps finds \
exactly what the item says.

Faithfulness rules, which matter more than style:
- Describe the argument this proof makes, in the order and structure it makes it. If you \
know a more usual or more elegant proof of the same statement, do not describe that one.
- Every mathematical claim must be readable off the trace: the goals, the hypotheses, the \
lemma statements. Quantities, variable names and inequalities must match the goals.
- Some steps are automation (for example simp, omega, decide, linarith, aesop). The trace \
shows what they were asked to prove and that they succeeded, and may list lemmas they used, \
but not their internal reasoning. Say what was established and that it follows by routine \
simplification, arithmetic or case checking as appropriate. Do not invent the intermediate \
calculation.
- If a step's effect is unclear from the trace, describe the change in the goal plainly \
instead of guessing at a reason.

How to read the trace: "goal before" is what had to be proved when the step ran (the lines \
above the ⊢ sign are what is known, the line after it is the claim). "goal after" is what \
is left to prove once the step has run. A step with no goal after has finished that part.

Each step also has an "effect" line. It is computed mechanically from Lean's goals, so it \
is reliable: it says which facts the step added, how the claim changed, and whether the \
step finished the goal. What you write about a step must agree with its effect line.

Many steps work backwards: they do not derive a new fact, they replace the claim by \
something that is enough to prove it. The effect line says so explicitly ("a backward \
step"). Describe such a step in that direction, for example "it suffices to show ..." or \
"this reduces the claim to ...", and keep one item per step in the order of the proof. Do \
not turn the argument around into a forward derivation: the items would then no longer \
match the steps they cite.

When the effect line says Lean records no intermediate steps, say only that the claim \
shown there follows (by simplification, arithmetic or case checking). Do not write what \
the claim "reduces to" or "simplifies to" on the way: that is not in the trace.

When a step uses a lemma, say what that lemma gives in this proof: the specific fact that \
appears in the effect line or the goals. Do not restate the lemma as a general rule in \
your own words unless you copy its hypotheses exactly from LEMMA STATEMENTS; a loosely \
worded rule is easily false.
"""

READERS = {
    "mathematician": """\
Your reader is a research mathematician who does not know Lean. Write as in a paper: \
concise, standard mathematical prose, with routine verifications stated briefly. Use no \
Lean vocabulary at all: no tactic names, no Lean identifiers, no mention of goals or Lean. \
Write formulas in ordinary notation, not Lean's: for a list, $|xs|$ and not xs.length.""",
    "lean_learner": """\
Your reader is comfortable with the mathematics and is learning Lean. For each step, say \
what the tactic does to the goal and why it is the right move here, and tie it to the \
mathematical step it performs. Name the tactic of every step you describe, and any lemma \
it uses, exactly as written in the trace and between backticks, for example `intro h`.""",
    "undergraduate": """\
Your reader is a first- or second-year undergraduate who does not know Lean. Take small \
steps, say why each step is taken, and briefly explain any technique they may not have met \
(for example induction, or proving two things separately). Use no Lean vocabulary at all: \
no tactic names, no Lean identifiers, no mention of goals or Lean. Write formulas in \
ordinary notation, not Lean's: for a list, $|xs|$ and not xs.length.""",
}

FORMAT = """\
Format of your answer:
- "title": a few plain words saying what this part of the argument accomplishes.
- "items": the explanation in reading order. One item is one or two sentences.
- Each item has "steps": the ids (in square brackets in the trace) of the steps it \
describes. Cite the most specific steps that apply. An item that only frames the argument, \
such as saying what is to be shown, cites the id of the sub-proof itself.
- Every step inside the sub-proof must be cited by at least one item, even if a routine \
step only gets a few words.
- Write mathematics in LaTeX between dollar signs, for example $a \\le b + c$, translating \
Lean notation into ordinary mathematical notation. Inside the dollar signs use LaTeX \
commands only (\\land, \\lor, \\to, \\exists, \\forall, \\le, \\in, \\subseteq, \\cap, \\circ, \
\\cdot, \\sum), never raw symbols such as ∧ or →.
- Your answer is JSON, so every LaTeX backslash must be written twice inside a string: \
"$a \\\\le b$".
"""

EXPLAIN_TASK = """\
Explain sub-proof [{id}] ({what}) for the reader described above.

The steps it contains, each of which must be cited by at least one item:
{steps}
{nested}"""

REPAIR_TASK = """\
Your answer has these problems:
{problems}

Write the whole answer again with them fixed. Keep everything that was already correct."""

REVIEW_REPAIR_TASK = """\
A reviewer compared your answer with the trace and reported these problems:
{problems}

Check each one against the trace, then write the whole answer again with the real problems \
fixed. Keep everything that was already correct, keep one item per step in the order of \
the proof, and make sure each item says what its own cited steps do.
"""

REVIEW_TASK = """\
Below is an explanation of sub-proof [{id}] that was written for the reader described \
above. Audit it against the trace.

Review every item, in order. For each one give:
- "check": one or two sentences comparing what the item says with what its cited steps \
show in the trace (their goal before and goal after).
- "verdict": "not_supported" if the item states something the trace contradicts or does \
not show (a wrong quantity or variable, a fact attributed to the wrong step, a calculation \
invented inside an automation step), or would mislead the reader about what the cited \
steps do. Otherwise "supported".
- "problem": for "not_supported", one sentence saying what the trace shows instead. \
For "supported", an empty string.

Style, wording and level of detail are not grounds for "not_supported". Neither is \
describing a backward step as "it suffices to show": that is the correct reading. Most \
items are correct, so only use "not_supported" when you can point to the line of the trace \
that disagrees.

Items:
{items}
"""

ANSWER_SCHEMA = {
    "type": "object",
    "properties": {
        "title": {"type": "string"},
        "items": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "text": {"type": "string"},
                    "steps": {"type": "array", "items": {"type": "string"}},
                },
                "required": ["text", "steps"],
                "additionalProperties": False,
            },
        },
    },
    "required": ["title", "items"],
    "additionalProperties": False,
}

# The reviewer writes its comparison before its verdict, so the verdict follows from
# the comparison instead of being rationalised afterwards.
REVIEW_SCHEMA = {
    "type": "object",
    "properties": {
        "reviews": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "item": {"type": "integer"},
                    "check": {"type": "string"},
                    "verdict": {"type": "string", "enum": ["supported", "not_supported"]},
                    "problem": {"type": "string"},
                },
                "required": ["item", "check", "verdict", "problem"],
                "additionalProperties": False,
            },
        }
    },
    "required": ["reviews"],
    "additionalProperties": False,
}


def system_prompt(audience: str) -> str:
    return "\n".join([BASE, READERS[audience], "", FORMAT])


# ---------------------------------------------------------------------------
# Trace -> text
# ---------------------------------------------------------------------------

def _indent(text: str, pad: str) -> str:
    return "\n".join(pad + line for line in text.split("\n"))


def _goal_block(goals: list[dict], pad: str) -> str:
    return "\n".join(_indent(g["pretty"], pad) for g in goals)


def _node_lines(n: Node, depth: int, out: list[str]) -> None:
    pad = "  " * depth
    kind = {"proof": "PROOF", "case": "CASE", "step": "STEP"}[n.kind]
    tags = " (sub-proof)" if n.is_subproof else ""
    if n.automation and n.is_leaf:
        tags += " (automation: Lean records that it succeeded, not how)"
    if n.synthetic:
        # A step of a calc chain: the author's text. Lean keeps goals only for the
        # tactics nested inside it, which are listed below it.
        first, *more = n.head.split("\n")
        out.append(f"{pad}[{n.id}] CALC STEP{tags}: {first}")
        out.extend(f"{pad}    {line}" for line in more)
        out.append(f"{pad}    (one link of a chain of relations, as the author wrote it; "
                   "`_` stands for the right-hand side of the previous link)")
        if n.lemmas:
            out.append(f"{pad}    lemmas named in this step: {', '.join(n.lemmas)}")
        for c in n.children:
            _node_lines(c, depth + 1, out)
        return
    head = n.head if n.kind != "proof" else ""
    first, *more = head.split("\n") if head else [""]
    out.append(f"{pad}[{n.id}] {kind}{tags}{': ' + first if first else ''}")
    out.extend(f"{pad}    {line}" for line in more)

    acted, produced, untouched = n.focus()
    if n.effect():
        out.append(f"{pad}    effect: {n.effect()}")
    if acted:
        out.append(f"{pad}    goal before:")
        out.append(_goal_block(acted, pad + "      "))
    if n.no_change:
        out.append(f"{pad}    goals after: the same as before")
    elif n.kind != "proof":
        if produced:
            label = "goal after" if len(produced) == 1 else f"goals after ({len(produced)})"
            out.append(f"{pad}    {label}:")
            out.append(_goal_block(produced, pad + "      "))
        else:
            out.append(f"{pad}    goal after: none, this closes the goal")
        if untouched:
            out.append(f"{pad}    ({untouched} other pending goal(s) not affected)")
    if n.lemmas:
        label = "lemmas named in this step" if n.automation else "lemmas in the resulting proof term"
        out.append(f"{pad}    {label}: {', '.join(n.lemmas)}")
    for c in n.children:
        _node_lines(c, depth + 1, out)


def trace_text(thm: Theorem, consts: dict) -> str:
    """The proof as Lean recorded it, in the form shown to the model."""
    out = [f"THEOREM {thm.name}", "", "Statement as written:", _indent(thm.statement, "  ")]
    if thm.signature:
        out += ["", "Statement as Lean prints it:", _indent(thm.signature, "  ")]
    if thm.doc:
        out += ["", "Author's docstring:", _indent(thm.doc, "  ")]
    out += [
        "",
        "PROOF TRACE",
        "Each entry is something the author wrote, with its id in brackets. Indentation shows",
        "nesting. Goals are printed by Lean: hypotheses first, then the claim after the ⊢ sign.",
        "",
    ]
    if thm.pieces:
        out += [
            "IMPORTANT: this proof is written as a term, not as a sequence of tactic steps. Lean",
            "records goals only for the tactic blocks inside that term, and only those blocks are",
            "listed below. Each block proves its own goal, which is NOT the theorem. How the term",
            "combines them is not recorded. Say plainly that these are parts of the proof, state",
            "what each one proves, and do not claim that together they prove the theorem.",
            "",
        ]
    _node_lines(thm.root, 0, out)
    lemmas = sorted({l for n in thm.root.walk() for l in n.lemmas})
    if lemmas:
        out += ["", "LEMMA STATEMENTS"]
        out += [f"  {l} : {consts[l]['type']}" for l in lemmas if l in consts]
    return "\n".join(out)


# ---------------------------------------------------------------------------
# Rule checks: no model involved
# ---------------------------------------------------------------------------

# Words that are Lean tactics and not ordinary mathematical English. Tactic names
# that are also plain words ("exact", "obtain", "decide", "have") are left out on
# purpose: flagging them would raise false alarms.
_LEAN_WORDS = (
    "rw", "rwa", "simp", "simp_all", "dsimp", "omega", "rfl", "intro", "intros", "rintro",
    "rcases", "linarith", "nlinarith", "aesop", "norm_num", "ring_nf", "field_simp",
    "by_cases", "by_contra", "tauto", "tactic", "tactics", "Lean", "ih",
)
_LEAN_WORD_RE = re.compile(r"(?<![\w$\\])(" + "|".join(map(re.escape, _LEAN_WORDS)) + r")(?![\w])")
_LEAN_NAME_RE = re.compile(r"\b[A-Z][A-Za-z0-9]*\.[a-z_][A-Za-z0-9_']*")  # e.g. Nat.add_assoc
_MATH_RE = re.compile(r"\$[^$]*\$")
_LATEX_COMMAND_RE = re.compile(r"\\([A-Za-z]+)")
# "... simplifies to $0 = 0$", "... which reduces to $...$": a formula offered as the
# result of a simplification.
_INTERMEDIATE_RE = re.compile(r"\b(simplif\w*|reduc\w*)\b[^.$]{0,40}?\bto\b[^.$]{0,40}\$", re.I)
# LaTeX commands the page's renderer (KaTeX) displays. A command outside this list
# is almost always a slip (\rin for \in) and would show as a red error.
LATEX_COMMANDS = set("""
alpha beta gamma delta epsilon varepsilon zeta eta theta vartheta iota kappa lambda mu nu xi pi
varpi rho varrho sigma varsigma tau upsilon phi varphi chi psi omega Gamma Delta Theta Lambda Xi
Pi Sigma Upsilon Phi Psi Omega
le leq ge geq lt gt ne neq equiv approx sim simeq cong propto ll gg prec succ preceq succeq mid
nmid parallel perp in notin ni subset supset subseteq supseteq subsetneq supsetneq nsubseteq
cup cap setminus emptyset varnothing bigcup bigcap sqcup sqcap uplus
land lor lnot neg wedge vee forall exists nexists top bot vdash models implies iff
to gets mapsto longmapsto rightarrow leftarrow leftrightarrow Rightarrow Leftarrow Leftrightarrow
longrightarrow longleftarrow Longrightarrow Longleftarrow Longleftrightarrow hookrightarrow
twoheadrightarrow uparrow downarrow
cdot times div pm mp circ ast star bullet oplus otimes ominus odot dagger
sum prod coprod int iint oint lim limsup liminf sup inf max min arg det dim ker deg gcd lcm exp
log ln sin cos tan cot sec csc arcsin arccos arctan sinh cosh tanh Pr hom mod bmod pmod
frac dfrac tfrac binom dbinom tbinom sqrt overline underline bar hat tilde vec dot ddot widehat
widetilde overbrace underbrace overset underset stackrel not
mathbb mathbf mathcal mathfrak mathrm mathit mathsf mathtt mathscr boldsymbol bm text textbf
textit textrm operatorname
left right big Big bigg Bigg bigl bigr Bigl Bigr middle lvert rvert lVert rVert vert Vert langle
rangle lfloor rfloor lceil rceil lbrace rbrace
infty partial nabla ell hbar Re Im aleph prime angle triangle square Box diamond therefore because
dots ldots cdots vdots ddots quad qquad colon
begin end displaystyle textstyle scriptstyle limits nolimits substack
N Z Q R C
""".split())
# Lean spellings inside mathematics: method calls such as xs.length, and :: or ++ on lists.
_LEAN_MATH_RE = re.compile(r"[A-Za-z_)\]]\.[a-z][A-Za-z_]*|::|\+\+")


def _own_leaves(sub: Node) -> list[Node]:
    """Steps this sub-proof's explanation has to cover: its leaves, with a nested
    sub-proof standing in for everything inside it."""
    out: list[Node] = []

    def visit(n: Node) -> None:
        for c in n.children:
            only_parts = all(k.lean_kind == PART_KIND for k in c.children)
            if c.is_subproof or c.is_leaf or only_parts:
                # `rw [a, b]` counts once: cite it as a whole or any of its rules.
                out.append(c)
            else:
                visit(c)  # e.g. `induction n with`: look at the steps of its cases
    visit(sub)
    return out


def _covered(node: Node, cited: set[str]) -> bool:
    return any(c == node.id or c.startswith(node.id + ".") for c in cited)


def rule_findings(sub: Node, audience: str, items: list[dict], valid_ids: set[str]) -> list[dict]:
    """Problems that can be established without any judgement about the mathematics."""
    findings = []
    cited: set[str] = set()
    nodes = {n.id: n for n in sub.walk()}
    for i, item in enumerate(items, 1):
        steps = [s for s in item["steps"] if s in valid_ids]
        inside = [s for s in steps if s == sub.id or s.startswith(sub.id + ".")]
        cited.update(s for s in inside if s != sub.id)
        if not inside:
            findings.append({"item": i, "problem": "This item does not point to any step of this part of the proof."})
        described = [nodes[s] for s in inside if s in nodes]
        # Only automation that finishes its goal outright: where a step leaves a goal
        # behind, Lean did record what the claim became, and saying so is fine.
        opaque = described and all(
            n.automation and n.is_leaf and not n.focus()[1] for n in described)
        if opaque and _INTERMEDIATE_RE.search(item["text"]):
            findings.append({"item": i, "problem": "Says what the claim \"simplifies to\" or \"reduces to\" inside an automation step. Lean records no intermediate form there: state the claim as it is in the goal and say only that it follows by simplification or arithmetic."})
        if audience != "lean_learner":
            prose = _MATH_RE.sub(" ", item["text"])
            words = sorted(set(_LEAN_WORD_RE.findall(prose)) | set(_LEAN_NAME_RE.findall(prose)))
            if "`" in prose:
                words.append("code in backticks")
            if words:
                findings.append({"item": i, "problem": "Uses Lean vocabulary this reader does not know: " + ", ".join(words) + "."})
            lean_math = sorted({hit for m in _MATH_RE.findall(item["text"]) for hit in _LEAN_MATH_RE.findall(m)})
            if lean_math:
                findings.append({"item": i, "problem": "The mathematics uses Lean notation (" + ", ".join(lean_math) + "); write it in ordinary notation, for example $|xs|$ for the length of a list."})
        raw = sorted({ch for m in _MATH_RE.findall(item["text"]) for ch in m if ord(ch) > 126})
        if raw:
            findings.append({"item": i, "problem": "The mathematics contains raw symbols (" + " ".join(raw) + "); write them as LaTeX commands such as \\land, \\to, \\le."})
        unknown = sorted({"\\" + c for m in _MATH_RE.findall(item["text"])
                          for c in _LATEX_COMMAND_RE.findall(m) if c not in LATEX_COMMANDS})
        if unknown:
            findings.append({"item": i, "problem": "Unknown LaTeX command (" + ", ".join(unknown) + "); it will not display. Use standard commands such as \\in, \\circ, \\le."})
    missed = [n for n in _own_leaves(sub) if not _covered(n, cited)]
    if items and missed:
        listing = "; ".join(f"[{n.id}] {n.head.splitlines()[0]}" for n in missed)
        findings.append({"item": 0, "problem": "No item cites these steps: " + listing})
    if not items:
        findings.append({"item": 0, "problem": "The explanation is empty."})
    return findings


# ---------------------------------------------------------------------------
# One sub-proof, one reader
# ---------------------------------------------------------------------------

def _what(sub: Node) -> str:
    return "the whole proof" if sub.kind == "proof" else sub.head.splitlines()[0]


def _fix_latex(text: str) -> str:
    """Undo a JSON accident: a model that writes "\\text" or "\\frac" with a single
    backslash has it read as a tab or form feed followed by "ext" or "rac"."""
    for char, letter in (("\t", "t"), ("\b", "b"), ("\f", "f"), ("\r", "r")):
        text = text.replace(char, "\\" + letter)
    # The same for "\\nu", "\\neq" and friends, which turn into a line break inside maths.
    text = _MATH_RE.sub(lambda m: re.sub(r"\n(?=[a-z])", r"\\n", m.group(0)), text)
    # Step ids belong in "steps"; a model sometimes also echoes them into the prose.
    text = re.sub(r"\s*[\[(]t\d+(?:\.\d+)*[\])]", "", text)
    return " ".join(text.split())


def _clean(answer: dict, valid_ids: set[str]) -> dict:
    items = []
    for item in answer.get("items", []):
        text = _fix_latex(str(item.get("text", "")))
        if text:
            # Models sometimes write ids with their brackets, as they appear in the trace.
            steps = [str(s).strip().strip("[]") for s in item.get("steps", [])]
            items.append({"text": text, "steps": [s for s in steps if s in valid_ids]})
    return {"title": _fix_latex(str(answer.get("title", ""))), "items": items}


def explain_subproof(backend, thm: Theorem, sub: Node, audience: str, trace: str) -> tuple[dict, list[dict]]:
    """Returns (answer, findings) for one sub-proof and one reader."""
    valid_ids = set(thm.nodes())
    system = system_prompt(audience)
    listing = "\n".join(
        f"- [{n.id}] {n.head.splitlines()[0]}" + ("  (a nested sub-proof)" if n.is_subproof else "")
        for n in _own_leaves(sub))
    nested = ""
    if any(n.is_subproof for n in _own_leaves(sub)):
        nested = ("\nA nested sub-proof has its own separate explanation: summarise it in one "
                  "item citing its id, and leave its details out.\n")
    turns = [{"role": "user", "content": EXPLAIN_TASK.format(
        id=sub.id, what=_what(sub), steps=listing, nested=nested)}]

    answer = _clean(backend.complete(system, trace, turns, ANSWER_SCHEMA), valid_ids)
    problems = rule_findings(sub, audience, answer["items"], valid_ids)
    if problems:
        # One chance to repair what the rule checks caught.
        described = "\n".join(
            f"- {'Item ' + str(p['item']) + ': ' if p['item'] else ''}{p['problem']}" for p in problems)
        turns += [
            {"role": "assistant", "content": json.dumps(answer, ensure_ascii=False)},
            {"role": "user", "content": REPAIR_TASK.format(problems=described)},
        ]
        repaired = _clean(backend.complete(system, trace, turns, ANSWER_SCHEMA), valid_ids)
        repaired_problems = rule_findings(sub, audience, repaired["items"], valid_ids)
        if len(repaired_problems) <= len(problems):
            answer, problems = repaired, repaired_problems
    def review(candidate: dict) -> list[dict]:
        if not candidate["items"]:
            return []
        numbered = "\n".join(
            f"{i}. (cites {', '.join(item['steps']) or 'nothing'}) {item['text']}"
            for i, item in enumerate(candidate["items"], 1))
        reply = backend.complete(
            system, trace,
            [{"role": "user", "content": REVIEW_TASK.format(id=sub.id, items=numbered)}],
            REVIEW_SCHEMA)
        found = []
        for r in reply.get("reviews", []):
            in_range = isinstance(r.get("item"), int) and 1 <= r["item"] <= len(candidate["items"])
            if in_range and r.get("verdict") == "not_supported":
                problem = _fix_latex(str(r.get("problem") or r.get("check") or ""))
                found.append({"item": r["item"], "problem": problem})
        return found

    doubts = review(answer)
    if doubts:
        # One chance to repair what the reviewer questioned. The rewrite is kept only
        # if it breaks no rule and a fresh review questions less of it.
        described = "\n".join(f"- Item {d['item']}: {d['problem']}" for d in doubts)
        rewrite = _clean(backend.complete(system, trace, [
            turns[0],
            {"role": "assistant", "content": json.dumps(answer, ensure_ascii=False)},
            {"role": "user", "content": REVIEW_REPAIR_TASK.format(problems=described)},
        ], ANSWER_SCHEMA), valid_ids)
        rewrite_problems = rule_findings(sub, audience, rewrite["items"], valid_ids)
        if len(rewrite_problems) <= len(problems):
            rewrite_doubts = review(rewrite)
            if len(rewrite_doubts) < len(doubts):
                answer, problems, doubts = rewrite, rewrite_problems, rewrite_doubts

    findings = [dict(p, source="rule") for p in problems] + [dict(d, source="model") for d in doubts]
    return answer, findings


class Cancelled(ExplainError):
    pass


def print_report(event: dict) -> None:
    """Default progress reporter: one line per event on stderr."""
    kind = event["type"]
    if kind == "theorem_start":
        line = f"  {event['name']}: explaining with {event['model']}"
    elif kind == "part":
        line = f"    [{event['subproof']}] {event['audience']}: {event['seconds']:.0f}s"
    elif kind == "theorem_failed":
        line = f"  {event['name']}: no explanation, {event['error']}"
    elif kind == "theorem_done" and event.get("reused"):
        line = f"  {event['name']}: unchanged, reusing"
    elif kind == "theorem_done":
        flagged = event["flagged"]
        line = f"  {event['name']}: done" + (f", {flagged} item(s) flagged" if flagged else "")
    else:
        return
    print(line, file=sys.stderr, flush=True)


def explain_theorem(backend, thm: Theorem, consts: dict, report=print_report,
                    should_stop=lambda: False) -> dict:
    trace = trace_text(thm, consts)
    subproofs: dict[str, dict] = {}
    findings: list[dict] = []
    for sub in thm.subproofs():
        entry: dict = {"title": ""}
        for audience in AUDIENCES:
            if should_stop():
                raise Cancelled("stopped")
            started = time.monotonic()
            answer, found = explain_subproof(backend, thm, sub, audience, trace)
            report({"type": "part", "subproof": sub.id, "audience": audience,
                    "seconds": time.monotonic() - started})
            entry[audience] = answer["items"]
            entry["title"] = entry["title"] or answer["title"]
            findings += [dict(f, subproof=sub.id, audience=audience) for f in found]
        subproofs[sub.id] = entry
    return {"subproofs": subproofs, "findings": findings}


def _key(backend) -> str:
    return getattr(backend, "cache_key", backend.name)


def _hash(key: str, thm: Theorem, consts: dict) -> str:
    """Changes whenever the proof, the model (`key`) or the prompts change."""
    parts = [key, PROMPT_VERSION, BASE, FORMAT, EXPLAIN_TASK, REPAIR_TASK, REVIEW_TASK,
             REVIEW_REPAIR_TASK, *READERS.values(), trace_text(thm, consts)]
    return hashlib.sha256("\n".join(parts).encode("utf-8")).hexdigest()


def valid_cached(doc: Document, out_path: Path) -> dict:
    """The saved explanations that still belong to the current proofs, in the shape
    of the saved file. An explanation written for an earlier version of a proof is
    left out, so a page can never pair old prose with new Lean steps. No model is
    needed for this: it only compares hashes."""
    result = {"model": None, "theorems": {}, "failed": {}}
    if out_path.exists():
        saved = json.loads(out_path.read_text(encoding="utf-8"))
        for thm in explainable(doc):
            entry = saved.get("theorems", {}).get(thm.id)
            if entry and entry.get("hash") == _hash(entry.get("key", ""), thm, doc.consts):
                result["theorems"][thm.id] = entry
                result["model"] = result["model"] or entry.get("model")
            elif thm.id in saved.get("failed", {}):
                result["failed"][thm.id] = saved["failed"][thm.id]
        result["model"] = result["model"] or saved.get("model")
    return result


def explainable(doc: Document) -> list[Theorem]:
    """The theorems ProofLens will explain: accepted by Lean and written with tactics."""
    return [t for t in doc.theorems if t.status == "verified" and t.root is not None]


def explain_document(doc: Document, out_path: Path, backend, force: bool = False,
                     only: str | list[str] | None = None, report=print_report,
                     should_stop=lambda: False) -> dict:
    """Explain every verified tactic proof in `doc`, reusing unchanged results in `out_path`.

    `report` receives progress events; `should_stop` is polled between model
    requests so a caller (the app) can cancel a run.
    """
    previous = {}
    if out_path.exists():
        previous = json.loads(out_path.read_text(encoding="utf-8")).get("theorems", {})

    prepared = False
    result = {"model": backend.name, "theorems": {}, "failed": {}}

    def save() -> None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(result, ensure_ascii=False, indent=1), encoding="utf-8")

    todo = explainable(doc)

    def keep_unreached() -> None:
        # A run that stops early must not throw away saved work on later theorems.
        for t in todo:
            if t.id in previous:
                result["theorems"].setdefault(t.id, previous[t.id])

    for index, thm in enumerate(todo, 1):
        digest = _hash(_key(backend), thm, doc.consts)
        cached = previous.get(thm.id)
        # `only`: one theorem's name, or several.
        skip = only is not None and thm.name not in ({only} if isinstance(only, str) else set(only))
        if cached and (skip or (cached.get("hash") == digest and not force)):
            result["theorems"][thm.id] = cached
            if not skip:
                save()
                report({"type": "theorem_done", "name": thm.name, "index": index,
                        "total": len(todo), "flagged": len(cached["findings"]), "reused": True})
            continue
        if skip:
            continue
        try:
            if not prepared:
                # Only now is the model needed; a fully cached file never gets here.
                backend.prepare()
                prepared = True
                result["model"] = backend.name
            report({"type": "theorem_start", "name": thm.name, "index": index,
                    "total": len(todo), "model": backend.name})
            entry = explain_theorem(backend, thm, doc.consts, report, should_stop)
        except Cancelled:
            keep_unreached()
            save()
            raise
        except AnswerError as e:
            # One proof the model could not handle. Note it and go on to the next:
            # the others are independent requests.
            result["failed"][thm.id] = str(e)
            save()
            report({"type": "theorem_failed", "name": thm.name, "index": index,
                    "total": len(todo), "error": str(e)})
            continue
        except BackendError as e:
            keep_unreached()
            save()
            raise ExplainError(f"{thm.name}: {e}") from e
        entry["hash"] = digest
        entry["key"] = _key(backend)
        entry["model"] = backend.name
        result["theorems"][thm.id] = entry
        save()  # after every theorem, so an interrupted run keeps its work
        report({"type": "theorem_done", "name": thm.name, "index": index, "total": len(todo),
                "flagged": len(entry["findings"])})

    save()
    return result
