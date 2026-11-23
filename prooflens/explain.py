"""Write the three explanations of each sub-proof, then audit them.

The model does not explain a proof from scratch. ProofLens first reads each
sub-proof off Lean's goals by fixed rules (the "Exact reading", `Node.exact`):
one line per step saying what the step did. The model's job is to restate
those lines for a reader, and to say for every sentence which lines it
restates. That keeps it from inventing the structure of an argument, and it
makes every sentence checkable against a line or two:

  1. rule checks (this file, no model involved): every line is restated, in
     order, a few lines at a time; a line that works backwards is not turned
     into an established fact; no number appears that the part does not have;
     no Lean jargon where the reader does not know Lean. If these fail, the
     model gets one chance to repair its answer.
  2. model review: a separate request that compares each sentence with the
     lines it restates and reports anything they do not say.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
import time
from dataclasses import dataclass
from pathlib import Path

from .backends import AnswerError, BackendError
from .model import Document, Node, Theorem

PROMPT_VERSION = "8"
AUDIENCES = ("mathematician", "lean_learner", "undergraduate")
MAX_LINES_PER_ITEM = 5


class ExplainError(Exception):
    pass


BASE = """\
You are part of ProofLens, a tool that explains Lean 4 proofs to human readers.

Lean has already checked the proof, so its correctness is not in question. You are given \
one part of the proof as numbered lines. The lines were read off Lean's own record by fixed \
rules: each says exactly what one step did to what is known and to what remains to be \
proved. They are reliable but stiff, and they use Lean's notation.

Your job is to restate those lines for the reader described below. You are a translator, \
not an author: the lines decide what is said, you decide how to say it for this reader.

How to read a line:
- "Given ... To prove: X" states what is known and what has to be proved.
- "[step: ...]" is the Lean step the line is about, as the author wrote it.
- "Adds the known fact h : F" or "Introduces x": from here on F is known, or x is available.
- "Replaces the claim A by B (a backward step ...)": nothing new is known. B is what now \
remains to be proved, because proving B is enough to get A.
- "Finishes the proof of X", "Proves X outright", "This block as a whole proves X": X is \
now proved.
- "Splits this into N goals ... (1) case a: ...; (2) case b: ...": N separate things remain \
to be proved, as listed.
- "(inside the step of line k)": the line is one of the steps written inside the step of \
line k, for example the proof of a fact that line k adds.
- Text between backticks is Lean notation for a formula or a name.

Rules, which matter more than style:
- Say what the lines say and nothing else. Do not add a claim, a reason, a case, or an \
intermediate result that is not in the lines you are restating. If you know a more usual \
proof of this statement, do not describe it.
- Keep every formula exactly: the same variables, the same two sides, the same relation, \
the same numbers. Only the notation changes.
- Keep the direction. A line that replaces the claim A by B becomes "it suffices to prove \
B" or "the claim reduces to B". Never write that B holds, follows or has been shown.
- A line saying Lean records no intermediate steps: say only that the claim follows by \
routine simplification, arithmetic or computation. Do not say how.
- A line ending "its steps are set out separately below": say in a few words what that \
part proves and that it is treated separately. Leave its details out.
- You may say what a lemma named in a step gives here, taken from LEMMA STATEMENTS. Do not \
reword a lemma into a general rule of your own.
"""

READERS = {
    "mathematician": """\
Your reader is a research mathematician who does not know Lean. Write as in a paper: \
concise, standard mathematical prose, with routine verifications stated briefly. Use no \
Lean vocabulary at all: no tactic names, no Lean identifiers, no names of hypotheses, no \
mention of goals or Lean. Write formulas in ordinary notation, not Lean's: for a list, \
$|xs|$ and not xs.length.""",
    "lean_learner": """\
Your reader is comfortable with the mathematics and is learning Lean. For each step, name \
the tactic and any lemma it uses, exactly as written in "[step: ...]" and between \
backticks, for example `intro h`, and say what it does to the goal, as the line states it.""",
    "undergraduate": """\
Your reader is a first- or second-year undergraduate who does not know Lean. Take small \
steps and say in plain words what each one achieves; you may briefly say what a general \
technique is (for example induction, or proving two things separately). Use no Lean \
vocabulary at all: no tactic names, no Lean identifiers, no names of hypotheses, no \
mention of goals or Lean. Write formulas in ordinary notation, not Lean's: for a list, \
$|xs|$ and not xs.length.""",
}

FORMAT = """\
Format of your answer:
- "title": a few plain words saying what this part of the argument accomplishes.
- "items": the lines restated, in the order of the lines. One item is one or two sentences.
- Each item has "lines": the numbers of the lines it restates. Usually that is one line. \
Two or three consecutive lines may share an item when they belong together, such as a \
step and the steps inside it.
- Every line that has a "[step: ...]" must be restated by some item.
- Write mathematics in LaTeX between dollar signs, for example $a \\le b + c$, translating \
Lean notation into ordinary mathematical notation. Inside the dollar signs use LaTeX \
commands only (\\land, \\lor, \\to, \\exists, \\forall, \\le, \\in, \\subseteq, \\cap, \\circ, \
\\cdot, \\sum), never raw symbols such as ∧ or →.
- Your answer is JSON, so every LaTeX backslash must be written twice inside a string: \
"$a \\\\le b$".
"""

EXPLAIN_TASK = """\
Restate the numbered lines of part [{id}] for the reader described above, from line 1 to \
line {last}."""

REPAIR_TASK = """\
Your answer has these problems:
{problems}

Write the whole answer again with them fixed. Keep everything that was already correct."""

REVIEW_REPAIR_TASK = """\
A reviewer compared each item with the lines it restates and reported these problems:
{problems}

Read those lines again, then write the whole answer again with the real problems fixed. \
Keep everything that was already correct, keep the order of the lines, and make sure each \
item says only what its own lines say.
"""

REVIEW_TASK = """\
Below, each item of an explanation of part [{id}] is shown with the numbered lines it is \
supposed to restate. The lines are correct. Audit each item against its lines only.

For each item give:
- "check": one or two sentences comparing the item with its lines. Are the formulas the \
same (variables, sides, relation, numbers)? Is the direction the same: what is known, what \
is proved, what merely remains to be proved? Are the cases the same? Does the item say \
anything its lines do not?
- "verdict": "not_supported" if the item changes a formula, turns something that remains \
to be proved into something established (or the reverse), names different cases, or adds a \
claim or a reason that its lines do not contain. Otherwise "supported".
- "problem": for "not_supported", one sentence saying what the lines say instead. For \
"supported", an empty string.

Style, wording and level of detail are not grounds for "not_supported", and neither is \
saying what a lemma listed under LEMMA STATEMENTS states. Most items are correct.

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
                # "lines" first: the model commits to what it restates before writing it.
                "properties": {
                    "lines": {"type": "array", "items": {"type": "integer"}},
                    "text": {"type": "string"},
                },
                "required": ["lines", "text"],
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
# The sheet: one part of a proof, as the model is shown it
# ---------------------------------------------------------------------------

def _indent(text: str, pad: str) -> str:
    return "\n".join(pad + line for line in text.split("\n"))


def _what(sub: Node) -> str:
    return "the whole proof" if sub.kind == "proof" else sub.head.splitlines()[0]


@dataclass
class Sheet:
    """One sub-proof as the model is shown it: its Exact reading, line by line."""
    sub: Node
    lines: list[dict]  # exactly the Exact reading the page shows for this part
    nodes: dict[str, Node]  # the steps the lines are about, by id
    text: str  # what the model reads
    numbers: set[str]  # every number occurring in the part or its context

    def step_lines(self) -> list[int]:
        """Numbers (from 1) of the lines that are about a step and must be restated."""
        return [i for i, line in enumerate(self.lines, 1) if line["lean"]]

    def node(self, number: int) -> Node | None:
        return self.nodes.get(self.lines[number - 1]["steps"][0])


_SUB_SUPER = str.maketrans("₀₁₂₃₄₅₆₇₈₉⁰¹²³⁴⁵⁶⁷⁸⁹", "01234567890123456789")
_NUMBER_RE = re.compile(r"\d+(?:\.\d+)?")


def sheet(thm: Theorem, sub: Node, consts: dict) -> Sheet:
    base = None if sub is thm.root else thm.root.opening_goal()
    lines = sub.exact(base)
    nodes = thm.nodes()
    out = [f"THEOREM {thm.name}", "", "Statement as written:", _indent(thm.statement, "  ")]
    if thm.doc:
        out += ["", "Author's docstring:", _indent(thm.doc, "  ")]
    content = [thm.statement]  # the mathematical content, for the check on numbers
    if base is not None:
        opening = thm.root.exact()[0]["text"]
        out += ["", "The proof as a whole starts from:", "  " + opening]
        content.append(opening)
    elif thm.pieces and sub is not thm.root:
        out += ["", "The proof is written as a term. This part is one tactic block inside it; "
                    "it proves its own goal, which is not the theorem."]
    out += ["", f"PART [{sub.id}] ({_what(sub)}), line by line:"]
    parents: list[int] = []  # for each depth, the line of the step enclosing deeper lines
    for i, line in enumerate(lines, 1):
        depth = line["depth"]
        inside = f"(inside the step of line {parents[depth - 1]}) " if 0 < depth <= len(parents) else ""
        step = f"[step: {line['lean']}] " if line["lean"] else ""
        out.append(f"{i}. {inside}{step}{line['text']}")
        content += [line["lean"], line["text"]]
        if line["lean"]:
            del parents[depth:]
            parents.append(i)
    lemmas = sorted({l for line in lines for l in nodes[line["steps"][0]].lemmas if l in consts})
    if lemmas:
        out += ["", "LEMMA STATEMENTS (what the lemmas named in these steps say):"]
        out += [f"  {l} : {consts[l]['type']}" for l in lemmas]
        content += [consts[l]["type"] for l in lemmas]
    numbers = set(_NUMBER_RE.findall("\n".join(content).translate(_SUB_SUPER)))
    return Sheet(sub, lines, nodes, "\n".join(out), numbers)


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
_SUBSCRIPT_RE = re.compile(r"_(\{[^{}]*\}|\w)")
# "... simplifies to $0 = 0$", "... which reduces to $...$": a formula offered as the
# result of a simplification.
_INTERMEDIATE_RE = re.compile(r"\b(simplif\w*|reduc\w*)\b[^.$]{0,40}?\bto\b[^.$]{0,40}\$", re.I)
# Wording that presents a claim as what remains to be proved, not as something shown.
_BACKWARD_RE = re.compile(
    r"suffic|reduc|remain|enough|need|rewr|replac|transform|becom|chang|equivalent|left to|"
    r"\bgoal|\bclaim|\bto (show|prove|establish|verify|check)\b|\bturns?\b", re.I)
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


def rule_findings(sh: Sheet, audience: str, items: list[dict]) -> list[dict]:
    """Problems that can be established without any judgement about the mathematics.
    `items` are {"lines": [numbers from 1], "text"}."""
    findings = []

    def flag(item: int, problem: str) -> None:
        findings.append({"item": item, "problem": problem})

    restated: set[int] = set()
    reached = 0  # the last line any earlier item restated
    for i, item in enumerate(items, 1):
        lines = item["lines"]
        restated.update(lines)
        if not lines:
            flag(i, "This item does not say which lines it restates.")
            continue
        if len(lines) > MAX_LINES_PER_ITEM:
            flag(i, f"Restates {len(lines)} lines at once. Restate at most three lines in one item, "
                    "so that each step is said clearly.")
        if lines[0] < reached:
            flag(i, f"Out of order: it goes back to line {lines[0]} after line {reached} was "
                    "restated. Keep the items in the order of the lines.")
        reached = max(reached, lines[-1])
        text, maths = item["text"], _MATH_RE.findall(item["text"])
        steps = [sh.node(n) for n in lines if sh.lines[n - 1]["lean"]]
        if steps and all("(a backward step" in sh.lines[n - 1]["text"]
                         for n in lines if sh.lines[n - 1]["lean"]) and not _BACKWARD_RE.search(text):
            flag(i, "The lines replace the claim by another one (a backward step), and nothing new "
                    "is known yet. Say that it now suffices to prove the new claim; do not say "
                    "that it holds or has been shown.")
        # Only automation that finishes its goal outright: where a step leaves a goal
        # behind, Lean did record what the claim became, and saying so is fine.
        if steps and all(n.automation and n.is_leaf and not n.focus()[1] for n in steps) \
                and _INTERMEDIATE_RE.search(text):
            flag(i, "Says what the claim \"simplifies to\" or \"reduces to\" inside an automation "
                    "step. Lean records no intermediate form there: state the claim as it is in "
                    "the line and say only that it follows by simplification or arithmetic.")
        # 0, 1 and 2 come in with ordinary notation (the length of the empty list,
        # $2k$ for `k + k`), so only other numbers count as invented.
        invented = sorted({n for m in maths for n in _NUMBER_RE.findall(_SUBSCRIPT_RE.sub("", m))}
                          - sh.numbers - {"0", "1", "2"}, key=float)
        if invented:
            flag(i, "The formulas contain " + ", ".join(invented) + ", a number that occurs "
                    "nowhere in this part of the proof. Keep every formula exactly as the lines give it.")
        if audience != "lean_learner":
            prose = _MATH_RE.sub(" ", text)
            words = sorted(set(_LEAN_WORD_RE.findall(prose)) | set(_LEAN_NAME_RE.findall(prose)))
            if "`" in prose:
                words.append("code in backticks")
            if words:
                flag(i, "Uses Lean vocabulary this reader does not know: " + ", ".join(words) + ".")
            lean_math = sorted({hit for m in maths for hit in _LEAN_MATH_RE.findall(m)})
            if lean_math:
                flag(i, "The mathematics uses Lean notation (" + ", ".join(lean_math) + "); write it "
                        "in ordinary notation, for example $|xs|$ for the length of a list.")
        raw = sorted({ch for m in maths for ch in m if ord(ch) > 126})
        if raw:
            flag(i, "The mathematics contains raw symbols (" + " ".join(raw) + "); write them as "
                    "LaTeX commands such as \\land, \\to, \\le.")
        unknown = sorted({"\\" + c for m in maths for c in _LATEX_COMMAND_RE.findall(m)
                          if c not in LATEX_COMMANDS})
        if unknown:
            flag(i, "Unknown LaTeX command (" + ", ".join(unknown) + "); it will not display. Use "
                    "standard commands such as \\in, \\circ, \\le.")
    missed = [n for n in sh.step_lines() if n not in restated]
    if items and missed:
        flag(0, "No item restates " + "; ".join(
            f"line {n} [step: {sh.lines[n - 1]['lean']}]" for n in missed))
    if not items:
        flag(0, "The explanation is empty.")
    return findings


# ---------------------------------------------------------------------------
# One sub-proof, one reader
# ---------------------------------------------------------------------------

def _fix_latex(text: str) -> str:
    """Undo a JSON accident: a model that writes "\\text" or "\\frac" with a single
    backslash has it read as a tab or form feed followed by "ext" or "rac"."""
    for char, letter in (("\t", "t"), ("\b", "b"), ("\f", "f"), ("\r", "r")):
        text = text.replace(char, "\\" + letter)
    # The same for "\\nu", "\\neq" and friends, which turn into a line break inside maths.
    text = _MATH_RE.sub(lambda m: re.sub(r"\n(?=[a-z])", r"\\n", m.group(0)), text)
    # Step ids and line numbers belong in "lines"; a model sometimes echoes them into the prose.
    text = re.sub(r"\s*[\[(]t\d+(?:\.\d+)*[\])]", "", text)
    return " ".join(text.split())


def _clean(answer: dict, sh: Sheet) -> dict:
    items = []
    for item in answer.get("items", []):
        text = _fix_latex(str(item.get("text", "")))
        if text:
            lines = sorted({n for n in item.get("lines", [])
                            if isinstance(n, int) and 1 <= n <= len(sh.lines)})
            items.append({"lines": lines, "text": text})
    return {"title": _fix_latex(str(answer.get("title", ""))), "items": items}


def _stored(answer: dict, sh: Sheet) -> dict:
    """The answer in the form the page uses: each sentence with the steps to highlight
    and the lines of the Exact reading (counted from 0) that it restates."""
    items = []
    for item in answer["items"]:
        steps = list(dict.fromkeys(s for n in item["lines"] for s in sh.lines[n - 1]["steps"]))
        items.append({"text": item["text"], "steps": steps or [sh.sub.id],
                      "lines": [n - 1 for n in item["lines"]]})
    return {"title": answer["title"], "items": items}


def explain_subproof(backend, thm: Theorem, sub: Node, audience: str, consts: dict) -> tuple[dict, list[dict]]:
    """Returns (answer, findings) for one sub-proof and one reader."""
    sh = sheet(thm, sub, consts)
    system = system_prompt(audience)
    turns = [{"role": "user", "content": EXPLAIN_TASK.format(id=sub.id, last=len(sh.lines))}]

    answer = _clean(backend.complete(system, sh.text, turns, ANSWER_SCHEMA), sh)
    problems = rule_findings(sh, audience, answer["items"])
    if problems:
        # One chance to repair what the rule checks caught.
        described = "\n".join(
            f"- {'Item ' + str(p['item']) + ': ' if p['item'] else ''}{p['problem']}" for p in problems)
        turns += [
            {"role": "assistant", "content": json.dumps(answer, ensure_ascii=False)},
            {"role": "user", "content": REPAIR_TASK.format(problems=described)},
        ]
        repaired = _clean(backend.complete(system, sh.text, turns, ANSWER_SCHEMA), sh)
        repaired_problems = rule_findings(sh, audience, repaired["items"])
        if len(repaired_problems) <= len(problems):
            answer, problems = repaired, repaired_problems

    def review(candidate: dict) -> list[dict]:
        if not candidate["items"]:
            return []
        shown = []
        for i, item in enumerate(candidate["items"], 1):
            shown.append(f"ITEM {i}: {item['text']}")
            shown += [f"    line {n}: " + (f"[step: {sh.lines[n - 1]['lean']}] " if sh.lines[n - 1]["lean"] else "")
                      + sh.lines[n - 1]["text"] for n in item["lines"]] or ["    (restates no line)"]
        reply = backend.complete(
            system, sh.text,
            [{"role": "user", "content": REVIEW_TASK.format(id=sub.id, items="\n".join(shown))}],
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
        # if it breaks no more rules and a fresh review questions less of it.
        described = "\n".join(f"- Item {d['item']}: {d['problem']}" for d in doubts)
        rewrite = _clean(backend.complete(system, sh.text, [
            turns[0],
            {"role": "assistant", "content": json.dumps(answer, ensure_ascii=False)},
            {"role": "user", "content": REVIEW_REPAIR_TASK.format(problems=described)},
        ], ANSWER_SCHEMA), sh)
        rewrite_problems = rule_findings(sh, audience, rewrite["items"])
        if len(rewrite_problems) <= len(problems):
            rewrite_doubts = review(rewrite)
            if len(rewrite_doubts) < len(doubts):
                answer, problems, doubts = rewrite, rewrite_problems, rewrite_doubts

    findings = [dict(p, source="rule") for p in problems] + [dict(d, source="model") for d in doubts]
    return _stored(answer, sh), findings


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
    subproofs: dict[str, dict] = {}
    findings: list[dict] = []
    for sub in thm.subproofs():
        entry: dict = {"title": ""}
        for audience in AUDIENCES:
            if should_stop():
                raise Cancelled("stopped")
            started = time.monotonic()
            answer, found = explain_subproof(backend, thm, sub, audience, consts)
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
             REVIEW_REPAIR_TASK, *READERS.values(),
             *(sheet(thm, sub, consts).text for sub in thm.subproofs())]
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
