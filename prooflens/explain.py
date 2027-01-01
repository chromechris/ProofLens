"""Write the three explanations of each sub-proof, checking every sentence.

The model does not explain a proof from scratch. ProofLens first reads each
sub-proof off Lean's goals by fixed rules (the "Exact reading", `Node.exact`):
one line per step saying what the step did. The model's job is to restate
those lines for a reader, and to say for every sentence which lines it
restates. Each sentence is then checked on its own against those lines:

  1. by fixed rules (no model involved): a line that works backwards is not
     turned into an established fact, no formula appears that the part does not
     have, a variable Lean marked as distinct is not merged with another, no
     Lean jargon where the reader does not know Lean;
  2. by a second model request that sees only the sentence and its lines and
     reports anything the lines do not say.

Some lines are never left to the model: what is given and what is to be proved, and,
for the readers who do not know Lean, the steps that bring in something new, make an
assumption or split the proof (see `openings` and `steps`; `_said_by_rule`).

A sentence that fails gets one rewrite. If the rewrite fails too, the sentence
is dropped and the exact line stands in its place, as for any line the model
left out: put into words by fixed code (see `steps`), or as it is for the reader
learning Lean. So what the page shows is either a sentence that passed both
checks or a line that needs none.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
import time
from dataclasses import dataclass, field
from difflib import SequenceMatcher
from pathlib import Path

from .backends import AnswerError, BackendError
from . import compose, facts, matching, names, openings, plain, principles, safely, signs
from .model import Document, Node, Theorem, _goal_line, _one_line, _shown, meant_in, quoted_traps
from .steps import sentence as step_sentence, states_anew
from .stopping import Stopped

PROMPT_VERSION = "17"
AUDIENCES = ("mathematician", "lean_learner", "undergraduate")
MAX_LINES_PER_ITEM = 5
LINES_PER_PIECE = 3  # a sentence for more lines than that is asked for again in pieces of this size
MAX_ITEM_CHARS = 1500  # a sentence or two, even with long formulas


class ExplainError(Exception):
    pass


HOW_TO_READ = """\
How to read a line:
- "Given ... To prove: X" states what is known and what has to be proved.
- "[step: ...]" is the Lean step the line is about, as the author wrote it.
- "Adds the known fact h : F" or "Introduces x : T": from here on F is known, or x is \
available. T says what kind of thing x is: ℕ a natural number, ℤ an integer, ℝ a real number.
- "Replaces the claim A by B (a backward step ...)": nothing new is known. B is what now \
remains to be proved, because proving B is enough to get A.
- "Finishes the proof of X", "Proves X outright", "This block as a whole proves X": X is \
now proved.
- "Splits this into N goals ... (1) the goal labelled a: ...; (2) the goal labelled b: ...": \
N separate things remain to be proved, as listed. A label such as zero, succ, inl or left is \
only Lean's name for a goal. It does not say that some variable is zero or a successor: what \
the goal is about is the claim given for it.
""" + "{label_note}" + """- "(inside the step of line k)": the line is one of the steps written inside the step of \
line k, for example the proof of a fact that line k adds.
- "(its steps are set out separately below)": how that block proves its claim is told in \
another part. To say that the claim "is proved separately" or "is treated separately" is to \
say the same.
- "the step names the known fact h : F": the author's step refers to the fact F by the name \
h, and F is what h says at that point. The line does not say how the step uses F.
- Text between backticks is Lean notation for a formula or a name.
- A name with a prime, such as n', is a variable of its own. It is not n.
"""

# How the writer is to use the note on where labelled goals come from. The reviewer is given
# the note but not this paragraph: with it ("you may say so") it let through 12 of 23
# sentences that auditors had found wrong, without it 15.
LABEL_NOTE = """\
- "WHERE THE LABELLED GOALS COME FROM": for a labelled goal, the step that made it and the \
goal that step acted on. This is what tells you which variable a case is about. The step \
`induction n with`, acting on `0 + n = n`, made the goals `zero` and `succ`: they are the \
base case $n = 0$ and the step from $k$ to $k + 1$ of an induction on $n$, and you may say \
so. Where the step names no variable, as `rintro (_ | _)` does not, compare the goal it \
acted on with the claim of the labelled goal to see what was replaced by what, and say \
that, or name no variable. The step `constructor`, acting on `A ↔ B`, made the goals `mp`, \
to prove `A → B`, and `mpr`, to prove `B → A`.
"""

BASE = """\
You are part of ProofLens, a tool that explains Lean 4 proofs to human readers.

Lean has already checked the proof, so its correctness is not in question. You are given \
one part of the proof as numbered lines. The lines were read off Lean's own record by fixed \
rules: each says exactly what one step did to what is known and to what remains to be \
proved. They are reliable but stiff, and they use Lean's notation.

Your job is to restate those lines for the reader described below. You are a translator, \
not an author: the lines decide what is said, you decide how to say it for this reader.

""" + HOW_TO_READ.replace("{label_note}", LABEL_NOTE) + """
Rules, which matter more than style:
- Say what the lines say and nothing else. Do not add a claim, a reason, a case, or an \
intermediate result that is not in the lines you are restating.
- Do not interpret. Do not say why a step works, what it is "based on", or what kind of \
argument it is (an induction, a base case, an induction hypothesis) unless the line itself \
says so. If you know a more usual proof of this statement, do not describe it.
- You may say in which case a step happens, by the fact the lines give for that case: where \
a split gives one goal the known fact `hnm : m < n`, the steps on that goal happen "in the \
case $m < n$". Describe a case only by such a fact, or by what the note on where the \
labelled goals come from tells you, never by a guess from its label.
- Keep every formula exactly: the same variables, the same two sides, the same relation, \
the same numbers, and every part of it, including a condition such as "n' + 1 < n \\to". \
Only the notation changes. Keep n' and n apart: write $n'$ for n'.
- Keep the direction. A line that replaces the claim A by B becomes "it suffices to prove \
B" or "the claim reduces to B". Never write that B holds, follows or has been shown.
- A line saying Lean records no intermediate steps: say only that the claim follows by \
routine simplification, arithmetic or computation. Do not say how or why.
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
mention of goals or Lean. Write formulas in ordinary notation, not Lean's:
  `x : ℕ` is "a natural number $x$", or $x \\in \\mathbb{N}$;
  `↑n` is $n$ (leave the arrow out; but where a line's note says that a `/` or a `-` rounds, \
say in words which numbers are whole and which division is meant); `a * b` is $ab$ or $a \\cdot b$; `a % b` is $a \\bmod b$;
  `a ∣ b` is $a \\mid b$; `n !` is $n!$; `n.succ` is $n + 1$; `xs.length` is $|xs|$;
  `a.gcd b` is $\\gcd(a, b)$; `f x` is $f(x)$; `fun x => e` is $x \\mapsto e$;
  `∑ i ∈ range n, f i` is $\\sum_{i < n} f(i)$;
  a name from Lean's library that has no usual symbol, such as `n.descFactorial k`, is $\\operatorname{descFactorial}(n, k)$.
Where a line has False, say that a contradiction is derived.""",
    "lean_learner": """\
Your reader is comfortable with the mathematics and is learning Lean. For each step, name \
the tactic and any lemma it uses, exactly as written in "[step: ...]" and between \
backticks, for example `intro h`, and say what it does to the goal, as the line states it.""",
    "undergraduate": """\
Your reader is a first- or second-year undergraduate who does not know Lean. Take small \
steps and say in plain words what each one achieves. Use no Lean vocabulary at all: no \
tactic names, no Lean identifiers, no names of hypotheses, no mention of goals or Lean. \
Write formulas in ordinary notation, not Lean's:
  `x : ℕ` is "a natural number $x$", or $x \\in \\mathbb{N}$;
  `↑n` is $n$ (leave the arrow out; but where a line's note says that a `/` or a `-` rounds, \
say in words which numbers are whole and which division is meant); `a * b` is $ab$ or $a \\cdot b$; `a % b` is $a \\bmod b$;
  `a ∣ b` is $a \\mid b$; `n !` is $n!$; `n.succ` is $n + 1$; `xs.length` is $|xs|$;
  `a.gcd b` is $\\gcd(a, b)$; `f x` is $f(x)$; `fun x => e` is $x \\mapsto e$;
  `∑ i ∈ range n, f i` is $\\sum_{i < n} f(i)$;
  a name from Lean's library that has no usual symbol, such as `n.descFactorial k`, is $\\operatorname{descFactorial}(n, k)$.
Where a line has False, say that a contradiction is derived.""",
}

FORMAT = """\
Format of your answer:
- "title": a few plain words saying what this part of the argument accomplishes.
- "items": the lines restated, in the order of the lines. One item is one or two sentences.
- Each item has "lines": the numbers of the lines it restates. Usually that is one line. \
Two or three consecutive lines may share an item when they belong together, such as a \
step and the steps inside it.
- Every line that has a "[step: ...]" must be restated by some item. Restate the other \
lines too: they say what is given and what is to be proved at that point, and the reader \
needs that.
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

REWRITE_TASK = """\
One sentence of your answer did not pass a check. It was meant to restate:
{lines}

Your sentence: {text}

The problem: {problem}

Write that one sentence again for the same reader, so that it says only what those lines \
say, with every formula kept exactly."""

# The rewrite of a single sentence answers with that sentence only, not with a whole answer.
REWRITE_FORMAT = """\
Format of your answer: JSON with one field, "text", holding the one sentence (or two) you \
were asked to write again, and nothing else. Write mathematics in LaTeX between dollar \
signs, with LaTeX commands only, never raw symbols such as ∧ or →. Every LaTeX backslash \
must be written twice inside the string: "$a \\\\le b$".
"""

REVIEW_SYSTEM = """\
You check one sentence from an explanation of a Lean 4 proof against the lines it is \
supposed to restate. The lines were read off Lean's own record by fixed rules and are \
correct. The sentence was written by a language model for a human reader and may be wrong.

""" + HOW_TO_READ.replace("{label_note}", "") + """
With the lines you may be given WHAT IS KNOWN WHERE THESE LINES START: the facts Lean has \
on record at that point and the claim still to be proved there. It is as reliable as the \
lines. You may also be given LEMMA STATEMENTS: what the lemmas named in the lines say.

Your question is only this: does the sentence say something mathematically different from \
the lines, from what is known, and from the lemma statements? Wording is not your concern. \
The sentence is written for a reader who does not read Lean, so it is meant to sound \
different from the lines.

All of the following are fine, and none of them is a reason for "not_supported":
- other words for the same thing: "assume", "suppose" or "we have" for a line that adds a \
known fact; "it suffices to prove" or "the claim reduces to" for a line that replaces the \
claim; "is treated separately" or "details below" for "its steps are set out separately \
below"; "follows by routine computation" for a step that finishes a proof;
- ordinary notation in place of Lean's: $n!$ for `n !`, $\\gcd(a, b)$ for `a.gcd b`, \
$c \\bmod b$ for `c % b`, a number written without Lean's arrow ↑, $\\lfloor n / 3 \\rfloor$ \
for a `/` that a line's note says rounds down;
- being shorter or vaguer than the lines: leaving out a step inside a step, a name, a \
label, the lemma used, or something that is "no longer available";
- saying where the step happens by a fact listed under WHAT IS KNOWN: "in the case \
$m < n$" when `m < n` is a known fact there; or stating the claim that is to be proved there;
- calling a known fact that cannot hold, such as `a < a` or `False`, a contradiction;
- saying what a lemma listed under LEMMA STATEMENTS states.

The sentence is "not_supported" only if some words in it do one of these:
- give a formula that differs from the one in the lines: another variable (n in place of \
n'), another relation or direction, another number, a side or a condition left out or added;
- present as known or proved something the lines say remains to be proved, or the reverse;
- describe a case by a condition that is neither in the line for that case nor a fact \
known there (for example "the case n = 0" when the claim for that case contains "0 < n");
- give a fact, a reason, a lemma or a kind of argument (induction, induction hypothesis) \
that is not in the lines, not in what is known and not in the lemma statements;
- say how an automatic step reached its result when the line says no intermediate steps \
are recorded.

Look hardest at these three things. Most wrong sentences are wrong in one of them.

1. Reasons. Where the sentence says why something holds ("since", "because", "by", "from", \
"using", "as"), every fact it gives as a reason must be in the lines, in what is known, or \
in a lemma statement, as that same formula. A line that "finishes the proof" or "proves ... \
outright" gives no reasoning beyond the known facts it names: a sentence that supplies an \
inequality on the way, a chain of steps, or a choice of a value for it is not_supported, \
however plausible the mathematics.

2. Which claim. The claim the sentence says is proved, or is left to prove, must be the claim \
of these lines, formula for formula. Compare them part by part. A formula taken from another \
place in the proof is not_supported. So is a claim told in words that change what it is \
about: a line whose formula has no sum in it is not about "the value of the sum".

3. Cases and directions. "The case where n is a successor", "n = n' + 1", "the forward \
direction": only if the lines, what is known, or the note WHERE THE LABELLED GOALS COME FROM \
say so. A label such as `succ`, `zero`, `mp`, `mpr`, `inl` is only Lean's name for a goal. \
It does not say which variable was split, nor which direction of an equivalence the goal \
is. Only the step named in that note says it, and only for the variable or the claim that \
step itself names. Where several lines are restated at once, \
each thing the sentence says must be true of the line it comes from: a goal that is proved \
on the side ("To prove: X ... Proves X outright") is not what the claim before it "reduces to".

Words that only order the telling ("first", "next", "then", "finally", "in the first \
case") are not claims, and neither is a remark that the details are treated separately. \
Do not hold them against the sentence.

Answer with:
- "claims": every separate thing the sentence states, one entry each: every formula it \
gives as proved, as known, as left to prove or as a reason; every reason; every statement \
of which case or which direction. For each entry give "claim" (the words or formula, copied \
from the sentence), "found" ("line" if these lines say it, "known" if it is under WHAT IS \
KNOWN, "lemma" if a lemma statement says it, "note" if it follows from the note on where \
the labelled goals come from, "nowhere" if none of them does, or says something \
different), and "evidence" (the words of the line, the known fact, the lemma or the note \
that say it; empty for "nowhere").
- "verdict": "not_supported" if any entry is "nowhere", otherwise "supported".
- "problem": for "not_supported", one sentence saying what the lines say instead; \
otherwise an empty string.
"""

REVIEW_TASK = """\
{context}THE LINES THE SENTENCE RESTATES:
{lines}

THE SENTENCE:
{text}"""

# The careful check: the model reasons about a finished sentence before it judges it. Prompt,
# answer and settings are those of the trial (see "How often a sentence is wrong" in the README).
CAREFUL_SYSTEM = """\
You compare two texts about one step of a mathematical proof.

RECORD: what the proof checker Lean recorded for the step. It is exact and correct. `f ≫ g` means first f, then g, which ordinary notation writes g ∘ f. A name with a prime, such as x', is a variable of its own.
SENTENCE: what somebody wrote for a human reader about the same step.

Decide whether the sentence says the same as the record. It may use other words, ordinary notation and be shorter. It must not say anything different: another formula, another variable, a wrong direction (what is assumed against what is to be proved; what is replaced by what), a reason or a lemma that the record does not give for that step, a wrong description of an object, or a condition dropped without which the statement is another one.

Work in this order. "record": say in your own words what the record states. "sentence": say in your own words what the sentence states, taking it literally. "differences": every point where the two disagree in mathematical meaning; an empty list if there is none. Things that are merely left out, reworded or less precise are no differences. "same": true if the list is empty, otherwise false."""
CAREFUL_SCHEMA = {
    "type": "object",
    "properties": {"record": {"type": "string"}, "sentence": {"type": "string"},
                   "differences": {"type": "array", "items": {"type": "string"}}, "same": {"type": "boolean"}},
    "required": ["record", "sentence", "differences", "same"],
    "additionalProperties": False,
}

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

REWRITE_SCHEMA = {
    "type": "object",
    "properties": {"text": {"type": "string"}},
    "required": ["text"],
    "additionalProperties": False,
}

# The reviewer writes out what the sentence claims and compares before its verdict, so
# the verdict follows from the comparison instead of being rationalised afterwards.
REVIEW_SCHEMA = {
    "type": "object",
    "properties": {
        "claims": {"type": "array", "items": {
            "type": "object",
            "properties": {"claim": {"type": "string"},
                           "found": {"type": "string", "enum": ["line", "known", "lemma", "note", "nowhere"]},
                           "evidence": {"type": "string"}},
            "required": ["claim", "found", "evidence"], "additionalProperties": False}},
        "verdict": {"type": "string", "enum": ["supported", "not_supported"]},
        "problem": {"type": "string"},
    },
    "required": ["claims", "verdict", "problem"],
    "additionalProperties": False,
}


def system_prompt(audience: str) -> str:
    return "\n".join([BASE, READERS[audience], "", FORMAT])


# ---------------------------------------------------------------------------
# The overview: how a proof goes, in a few sentences, before the step-by-step account
# ---------------------------------------------------------------------------

OVERVIEW = "overview"  # stands where a part's id stands, in the order of work and in events
OVERVIEW_VERSION = "3"
OVERVIEW_MIN_STEPS = 6  # a shorter proof is its own overview: one of it would only say it twice
OVERVIEW_MAX_ITEMS = 4

OVERVIEW_BASE = """\
You are part of ProofLens, a tool that explains Lean 4 proofs to human readers.

Lean has already checked the proof, so its correctness is not in question. You are given \
the proof as numbered lines. The lines were read off Lean's own record by fixed rules: each \
says exactly what one step did to what is known and to what remains to be proved. They are \
reliable but stiff, and they use Lean's notation.

Your job is to write a short overview of the proof for the reader described below: the \
route it takes, told before the step-by-step account. Say what is to be proved, how the \
proof is divided (the cases or the separate goals, as the lines list them), which facts it \
establishes on the way, and what finishes it. Leave the detail of single steps out. You are \
still a translator and not an author: the lines decide what is said.

""" + HOW_TO_READ.replace("{label_note}", LABEL_NOTE) + """
Rules, which matter more than style:
- Every sentence is read off the lines it cites. Do not add a claim, a reason, a case, or an \
intermediate result that is not in those lines.
- Do not interpret. Do not say why a step works or what kind of argument the proof is (an \
induction, a proof by contradiction) unless the lines say so, or the note on where the \
labelled goals come from does. If you know a more usual proof of this statement, do not \
describe it: describe this one.
- Where you say the proof splits, give the cases or goals as the line lists them, all of \
them, each by the fact or the claim the line gives for it and never by a guess from its label.
- Keep every formula you give exactly: the same variables, the same two sides, the same \
relation, the same numbers. Only the notation changes. Keep n' and n apart: write $n'$ for n'.
- Keep the direction. A line that replaces the claim A by B becomes "it suffices to prove \
B" or "the claim reduces to B". Never write that B holds, follows or has been shown.
- A line saying Lean records no intermediate steps: say only that the claim follows by \
routine simplification, arithmetic or computation. Do not say how or why.
- A line ending "its steps are set out separately below": say what that block proves, not how.
- Do not name a method for a step (reflexivity, induction, contradiction, substitution, \
"by definition") unless the line names it. A line saying that a goal or a direction "is \
proved by this step itself", or that a step "finishes the proof", gives no method: say \
only that it is proved.
- You may leave any step out. You may not say that something is all the proof does when \
the lines have more.
"""

OVERVIEW_FORMAT = """\
Format of your answer:
- "items": two to four items, in the order of the proof. One item is one sentence, two at most.
- Each item has "lines": the numbers of all the lines that sentence is read off. A sentence \
about a split cites the line of the split and the lines of the cases it mentions.
- Write mathematics in LaTeX between dollar signs, for example $a \\le b + c$, translating \
Lean notation into ordinary mathematical notation. Inside the dollar signs use LaTeX \
commands only (\\land, \\lor, \\to, \\exists, \\forall, \\le, \\in, \\subseteq, \\cap, \\circ, \
\\cdot, \\sum), never raw symbols such as ∧ or →.
- Your answer is JSON, so every LaTeX backslash must be written twice inside a string: \
"$a \\\\le b$".
"""

OVERVIEW_TASK = """\
Write the overview of this proof for the reader described above: two to four sentences, \
each citing the lines (1 to {last}) it is read off."""

OVERVIEW_SCHEMA = {
    "type": "object",
    "properties": {
        "items": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "lines": {"type": "array", "items": {"type": "integer"}},
                    "text": {"type": "string"},
                },
                "required": ["lines", "text"],
                "additionalProperties": False,
            },
        },
    },
    "required": ["items"],
    "additionalProperties": False,
}


# ---------------------------------------------------------------------------
# The sheet: one part of a proof, as the model is shown it
# ---------------------------------------------------------------------------

def _indent(text: str, pad: str) -> str:
    return "\n".join(pad + line for line in text.split("\n"))


def _what(sub: Node) -> str:
    return "the whole proof" if sub.kind == "proof" else sub.head.splitlines()[0]


_SUB_SUPER = str.maketrans("₀₁₂₃₄₅₆₇₈₉⁰¹²³⁴⁵⁶⁷⁸⁹", "01234567890123456789")
_NUMBER_RE = re.compile(r"\d+(?:\.\d+)?")
# A name Lean gave by itself, and its number when there are several: x✝, x✝¹, x✝². (Of the
# unnamed instances, inst✝¹, no sentence speaks by name: those stay as they are.)
_DAGGER_RE = re.compile(r"(?<![\w.'])(?!inst✝[⁰¹²³⁴⁵⁶⁷⁸⁹])([^\W\d]\w*?'*)✝([⁰¹²³⁴⁵⁶⁷⁸⁹]*)")


def _primes(text: str, first: int = 1, past: dict[str, int] | None = None) -> str:
    """Lean's x✝, x✝¹, x✝² as x', x'', x''': with the raised number a model reads powers of x.
    `past`: for an author's own x' that Lean has marked (x'✝), how many primes the marked x's take."""
    return _DAGGER_RE.sub(lambda m: m.group(1) + "'" * (
        first + int((m.group(2) or "0").translate(_SUB_SUPER)) + (past or {}).get(m.group(1), 0)), text)


def _daggers(text: str) -> str:
    """The other way round, to compare with Lean's own text."""
    def numbered(primes: re.Match) -> str:
        nth = len(primes.group()) - 1
        return "✝" + ("".join("⁰¹²³⁴⁵⁶⁷⁸⁹"[int(d)] for d in str(nth)) if nth else "")
    return re.sub(r"(?<=\w)'+", numbered, text)


@dataclass
class Sheet:
    """One sub-proof as the model is shown it: its Exact reading, line by line."""
    sub: Node
    lines: list[dict]  # exactly the Exact reading the page shows for this part
    nodes: dict[str, Node]  # the steps the lines are about, by id
    shown: list[str]  # each line as the model reads it, without its number
    text: str  # the whole sheet
    lemmas: dict[str, str]  # statements of the lemmas the steps name
    numbers: set[str]  # every number occurring in the part or its context
    primed: set[str]  # variables shown with a prime (Lean's n✝): distinct from the bare name
    facts: set[str] = frozenset()  # the author's names for known facts (hn, ih): Lean's labels
    labels: set[str] = frozenset()  # Lean's labels for goals (succ, inl, refine_1)
    objects: set[str] = frozenset()  # names of variables, which are mathematics and not labels
    plain: object = None  # Lean's text put as the sheet shows it (n' for n✝)
    # For a labelled goal (by Lean's id for it): the step that made it, and the note saying so.
    origin: dict = None
    stated: set[str] = frozenset()  # "name : statement", as shown, of every fact known in this part
    around: set[str] = frozenset()  # every name, as shown, of a variable or a fact in this part
    things: set[str] = frozenset()  # those of them that are the name of a variable somewhere in it
    kinds: set[str] = frozenset()  # "name : type", as shown, of these
    over: dict[str, str | dict[str, str]] = field(default_factory=dict)  # what a variable after ∃ ranges over: `_ranges`
    formulas: object = None  # all formulas of the part, once they were needed (see `_formulas_of`)
    words: dict[int, str] = field(default_factory=dict)  # what fixed code says of a step, by the number of its line: `_step_in_words`

    def known(self, numbers: list[int]) -> str:
        """What Lean records as known, and as still to prove, where the first step among these
        lines starts: the goal it acts on, in full. "" where the lines state that very goal."""
        for n in numbers:
            line = self.lines[n - 1]
            if not line["lean"]:
                return ""  # a line that states a goal: the sentence has it before it
            node = self.nodes.get(line["steps"][0])
            acted = node.focus()[0] if node is not None else []
            if acted:
                more = f" (the first of the {len(acted)} goals the step acts on)" if len(acted) > 1 else ""
                text = _goal_line(acted[0], None)
                return (self.plain(text) if self.plain else text) + more
        return ""

    def origins(self, numbers: list[int]) -> list[str]:
        """The notes on where the labelled goals of these lines come from."""
        found = []
        for n in numbers:
            node = self.nodes.get(self.lines[n - 1]["steps"][0])
            for g in (node.goals_before + node.goals_after) if node is not None else ():
                note = (self.origin or {}).get(g["id"])
                if note and note[1] not in found:
                    found.append(note[1])
        return found

    def step_lines(self) -> list[int]:
        """Numbers (from 1) of the lines that are about a step and must be restated."""
        return [i for i, line in enumerate(self.lines, 1) if line["lean"]]

    def node(self, number: int) -> Node | None:
        return self.nodes.get(self.lines[number - 1]["steps"][0])

    def quote(self, numbers: list[int]) -> str:
        return "\n".join(f"  line {n}: {self.shown[n - 1]}" for n in numbers)


def label_origins(root: Node) -> dict[str, tuple[Node, dict | None]]:
    """For every labelled goal of a proof, by Lean's id for it: the step that made a goal
    with that label, and the goal that step acted on (None where it acted on several).
    Read off Lean's record of the goals before and after each step, nothing else: a goal
    keeps the origin of the goal it grew out of for as long as the label stays the same."""
    origin: dict[str, tuple[Node, dict | None] | None] = {}

    def visit(node: Node, parent: Node | None) -> None:
        for g in node.goals_before:
            if g.get("tag") and g["id"] not in origin:
                # First met here, made by no step before this one: it is one of the goals
                # of the enclosing step (`induction n with` and its alternatives).
                acted = parent.focus()[0] if parent is not None and parent.kind != "proof" else []
                same = [a for a in acted if a.get("tag") == g["tag"]]
                if parent is None or parent.kind == "proof":
                    origin[g["id"]] = None
                elif same:
                    origin[g["id"]] = origin.get(same[0]["id"])
                else:
                    origin[g["id"]] = (parent, acted[0] if len(acted) == 1 else None)
        acted, produced, _ = node.focus()
        for g in produced:
            if g.get("tag") and g["id"] not in origin:
                same = [a for a in acted if a.get("tag") == g["tag"]]
                origin[g["id"]] = origin.get(same[0]["id"]) if same else (
                    node, acted[0] if len(acted) == 1 else None)
        for child in node.children:
            visit(child, node)

    visit(root, None)
    return {k: v for k, v in origin.items() if v is not None}


# What some of Mathlib's words mean, for a model that would otherwise guess: it told
# `MonovaryOn x y` as "monotone in opposite directions", and `diag 1 i`, one entry, as "the
# identity matrix". Each is Mathlib's own definition put in words. A term is explained only
# where it occurs, so that no other sheet gets longer.
_TERMS = {
    "Monovary": "`Monovary f g` (and `MonovaryOn f g s`, for indices in s): whenever g i < g j, also "
                "f i ≤ f j. So f and g vary in the SAME direction.",
    "Antivary": "`Antivary f g` (and `AntivaryOn f g s`, for indices in s): whenever g i < g j, "
                "f j ≤ f i. So f and g vary in OPPOSITE directions.",
    "Antitone": "`Antitone f` (and `AntitoneOn f s`, on the set s): whenever a ≤ b, f b ≤ f a. So f is "
                "non-increasing.",
    "StrictAnti": "`StrictAnti f` (and `StrictAntiOn f s`, on the set s): whenever a < b, f b < f a. So f "
                  "is strictly decreasing.",
    "diag": "`diag A i`: the single diagonal entry A i i of the matrix A, not a matrix. `diag A` is the "
            "list of all diagonal entries, so `diag 1` has every entry equal to 1.",
}


def _terms_used(text: str) -> list[str]:
    """The explanations of the terms that occur in `text`."""
    found = []
    for name, meaning in _TERMS.items():
        if name == "diag":
            used = "Matrix" in text and re.search(r"(?<![\w.])(?:Matrix\.)?diag(?![\w.])", text)
        else:
            used = re.search(rf"(?<![A-Za-z_]){name}(?:On)?(?![A-Za-z_])", text)
        if used:
            found.append(meaning)
    return found


def sheet(thm: Theorem, sub: Node, consts: dict) -> Sheet:
    base = None if sub is thm.root else thm.root.opening_goal()
    lines = sub.exact(base)
    nodes = thm.nodes()
    head = [f"THEOREM {thm.name}", "", "Statement as written:", _indent(thm.statement, "  ")]
    if thm.doc:
        head += ["", "Author's docstring:", _indent(thm.doc, "  ")]
    opening = thm.root.exact()[0]["text"] if base is not None else ""
    if opening:
        head += ["", "The proof as a whole starts from:", "  " + opening]
    elif thm.pieces and sub is not thm.root:
        head += ["", "The proof is written as a term. This part is one tactic block inside it; "
                     "it proves its own goal, which is not the theorem."]
    head += ["", f"PART [{sub.id}] ({_what(sub)}), line by line:"]
    shown = []
    parents: list[int] = []  # for each depth, the line of the step enclosing deeper lines
    for i, line in enumerate(lines, 1):
        depth = line["depth"]
        inside = f"(inside the step of line {parents[depth - 1]}) " if 0 < depth <= len(parents) else ""
        step = f"[step: {line['lean']}] " if line["lean"] else ""
        shown.append(f"{inside}{step}{line['text']}")
        if line["lean"]:
            del parents[depth:]
            parents.append(i)
    lemmas = {l: consts[l]["type"] for l in sorted(
        {l for line in lines for l in nodes[line["steps"][0]].lemmas if l in consts})}
    tail = []
    # Which step made each labelled goal of this part, and from which goal: what tells
    # "the case n = 0" of an induction on n from a goal that merely carries the label `zero`.
    part_goals = [g for n in sub.walk() for g in n.goals_before + n.goals_after] + ([base] if base else [])
    made = label_origins(thm.root)
    by_step: dict[str, tuple[Node, dict | None, list[str]]] = {}
    for g in part_goals:
        if g["id"] in made:
            step, source = made[g["id"]]
            tags = by_step.setdefault(step.id, (step, source, []))[2]
            if g["tag"] not in tags:
                tags.append(g["tag"])
    origin = {}
    for step, source, tags in by_step.values():
        named = ", ".join(f"`{t}`" for t in tags)
        acted_on = f", acting on the goal `{_one_line(source['target'])}`" if source else ""
        head_line = step.head.splitlines()[0].strip()
        note = (f"{named}: {'a goal' if len(tags) == 1 else 'goals'} made by the step "
                f"`{head_line}`{acted_on}.")
        for g in part_goals:
            if g["id"] in made and made[g["id"]][0] is step:
                origin[g["id"]] = (head_line, note)
    if by_step:
        tail += ["", "WHERE THE LABELLED GOALS COME FROM (from Lean's record):"]
        tail += list(dict.fromkeys("  " + note for _, note in origin.values()))
    if lemmas:
        tail += ["", "LEMMA STATEMENTS (what the lemmas named in these steps say):"]
        tail += [f"  {name} : {statement}" for name, statement in lemmas.items()]
    terms = _terms_used("\n".join([*shown, *lemmas.values()]))
    if terms:
        tail += ["", "WHAT SOME WORDS MEAN (Mathlib's definitions):"] + ["  " + t for t in terms]

    # Lean marks a variable it named itself with a dagger: n✝ beside n. A model drops
    # the dagger and merges the two, so it is shown the name with a prime instead.
    everything = "\n".join([*head, *shown, *tail])
    numbers_of: dict[str, set[int]] = {}
    for name, nth in _DAGGER_RE.findall(everything):
        numbers_of.setdefault(name, set()).add(int((nth or "0").translate(_SUB_SUPER)))
    primed = set(numbers_of)
    # The author's own n' is another variable: then the primes begin after those in use.
    # (As a name of its own: the n' of "Lean's record" is not a variable.)
    used = {name: {len(p) for p in re.findall(r"(?<![A-Za-z0-9_'])" + re.escape(name) + r"('+)(?![A-Za-z'✝])", everything)}
            for name in primed}
    past = {name: max(0, max(numbers_of.get(name.rstrip("'"), {-1})) + 1 - name.count("'"))
            for name in primed if name.endswith("'")}  # σ✝ and σ'✝ in one proof: past all the marked σ's
    first = 1
    while any(first + n + past.get(name, 0) in used[name] for name, nths in numbers_of.items() for n in nths):
        first += 1

    def plain(text: str) -> str:
        text = _primes(text, first, past)
        # Lean's goal labels (zero, succ, inl) read like descriptions of a case and get
        # taken for one ("the case where n is a successor"). Present them as labels.
        text = re.sub(r"\bCase (`[^`]+`)", r"The goal Lean labels \1", text)
        return re.sub(r"(\(\d+\) |\()case ([^:;()`]+?)(?=[:)])", r"\1the goal labelled \2", text)

    shown = [plain(s) for s in shown]
    text = "\n".join([*map(plain, head), *(f"{i}. {s}" for i, s in enumerate(shown, 1)), *map(plain, tail)])
    content = "\n".join([thm.statement, opening, *shown, *lemmas.values()])
    numbers = set(_NUMBER_RE.findall(content.translate(_SUB_SUPER)))
    # The names in the goals of this part: which are labels for facts and goals, which variables.
    facts, labels, objects = set(), set(), set()
    goals = part_goals
    for g in goals:
        if g.get("tag"):
            labels.update(g["tag"].split("."))  # inr.inl
        for h in g["hyps"]:
            if "✝" not in h["name"] and "._@." not in h["name"]:
                name = h["name"].translate(_SUB_SUPER)  # h₁ is written h_1 or h1 in LaTeX
                (facts if h.get("isProp") else objects).add(name)
    origin = {gid: (step, plain(note)) for gid, (step, note) in origin.items()}
    stated, around, things, kinds = set(), set(), set(), set()
    for h in (h for g in part_goals for h in g["hyps"]):
        name = plain(_shown(h["name"]))
        around.add(name)
        if h.get("isProp"):
            stated.add(f"{name} : {plain(_one_line(h['type']))}")
        else:
            things.add(name)
            kinds.add(f"{name} : {plain(_one_line(h['type']))}")
    over = _ranges([(_one_line(said), holder.get("traps") or ()) for g in part_goals
                    for holder, said in ((g, g["target"]), *((h, h["type"]) for h in g["hyps"]))]
                   + [("", n.states_traps) for n in sub.walk()], plain)
    return Sheet(sub, lines, nodes, shown, text, lemmas, numbers, primed, facts, labels, objects, plain, origin,
                 stated, around, things, kinds, over)


def _ranges(said_of, plain) -> dict[str, str | dict[str, str]]:
    """What the variables after ∃ range over, which Lean does not print, from what the extractor found in formulas. `said_of`:
    each formula with that. By the names, and by a formula where a letter ranges over something else in another one."""
    ranges: dict[str, set[str]] = {}
    of_formula: dict[str, dict[str, set[str]]] = {}
    for said, traps in said_of:
        for _, name, kind in (trap.split("\t") for trap in traps if trap.startswith("over\t")):
            for found in (ranges, of_formula.setdefault(said, {})):
                found.setdefault(name, set()).add(_one_line(kind))

    def sure(found: dict[str, set[str]]) -> dict[str, str]:
        # Not said: one letter with two ranges, and a name such as `n_1`, which Lean also gives to a second `n`.
        return {name: plain(kind) for name, (kind, *others) in found.items()
                if kind and not others and "✝" not in kind and not re.search(r"_\d+$", name)}

    whole, own = sure(ranges), {said: sure(found) for said, found in of_formula.items() if said}
    return whole | {plain(said): found for said, found in own.items() if found.keys() - whole.keys()}


def _names_here(sh: Sheet, number: int) -> dict[str, tuple[str, bool]]:
    """What the names in the very goal that line `number` states are, and whether that is a
    statement; for a line on a step, in the goals before and after it. A letter may stand for
    something else in another step of the part."""
    step = sh.nodes.get(sh.lines[number - 1]["steps"][0])
    if step is None or step.no_change or not step.goals_before:
        return {}
    own, produced = step.focus()[:2]
    whole = sh.lines[number - 1]["lean"] or (  # "This step as a whole ...": before it and after it
        step.id == sh.sub.id and not step.opening_goal())
    found: dict[str, set[tuple[str, bool]]] = {}
    for g in [*own, *(produced if whole else [])]:
        for h in g["hyps"]:
            found.setdefault(sh.plain(_shown(h["name"])), set()).add((sh.plain(_one_line(h["type"])), bool(h.get("isProp"))))
    return {name: kind for name, (kind, *others) in found.items() if not others}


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
# Wording that says the claim itself was exchanged for another.
_REDUCES_RE = re.compile(r"\breduc\w*|\bsuffic\w*|\b(claim|goal)\b[^.$]{0,30}\b(becomes?|is now|turns? into)\b|"
                         r"\bit remains to\b", re.I)
# What a sentence says an induction is on: the formula after "induction on".
_INDUCTION_ON_RE = re.compile(r"\binduction\s+(?:on|over)\b[^.$]{0,40}\$([^$]*)\$", re.I)
_INDUCTION_FACT_RE = re.compile(r"the induction is over the known fact `[^`:]+ : ([^`]+)` itself", re.I)
_SIMPLE_FORMULA_RE = re.compile(r"[A-Za-z0-9'<>=≤≥≠+\-*!. ]+")
# "for all $n$", "for any natural number $n > 0$", "\forall n": the variable quantified over.
_FOR_ALL_RE = re.compile(r"(?:\bfor (?:all|any|every|each) (?:[A-Za-z-]+ ){0,4}\$\s*|\\forall\s*(?:\\?\{)?\s*)"
                         r"([A-Za-z]'?)(?![A-Za-z'\\])")
_LIMIT_WORDS_RE = re.compile(r"Tendsto|atTop|atBot|\\(?:text|operatorname|mathrm)\{\s*(?:top|bot)\s*\}")


def _fixed_variables(quoted: str) -> set[str]:
    """One-letter variables that the quoted lines use but neither introduce (`n : ℕ`,
    "Introduces `k`") nor bind (∀ n, fun n => ..., {n | ...}): in those lines each
    stands for one fixed thing."""
    used, owned = set(), set()
    for code in re.findall(r"`([^`]+)`", quoted):
        used.update(re.findall(r"(?<![\w.'])[A-Za-z]'?(?![\w'])", code))
        declared = re.match(r"((?:[^\s:()]+ )+): ", code)  # `m n : ℕ`
        if declared:
            owned.update(declared.group(1).split())
        elif re.fullmatch(r"[A-Za-z_][\w']*(?: := .*)?", code):  # introduces `k`
            owned.add(code.split(" ")[0])
        binders = re.findall(r"[∀∃∑∏⋃⋂]ᶠ?([^,]*),", code) + re.findall(r"\b(?:fun|λ) ([^=↦]*)(?:=>|↦)", code) \
            + re.findall(r"\{\s*([A-Za-z_][\w']*)\s*(?:\||∈|:|//)", code)
        for binder in binders:
            owned.update(re.findall(r"[A-Za-z_][\w']*", binder))
    return used - owned


# A line break in a formula that has no lines, or a backslash that belongs to nothing.
_STRAY_BREAK_RE = re.compile(r"\\\\|\\/")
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
sum prod coprod int iint oint fint lim limsup liminf sup inf max min arg det dim ker deg gcd lcm exp
log ln sin cos tan cot sec csc arcsin arccos arctan sinh cosh tanh Pr hom mod bmod pmod
frac dfrac tfrac binom dbinom tbinom sqrt overline underline bar hat tilde vec dot ddot widehat
widetilde overbrace underbrace overset underset stackrel not ggg
mathbb mathbf mathcal mathfrak mathrm mathit mathsf mathtt mathscr boldsymbol bm text textbf
textit textrm operatorname
left right big Big bigg Bigg bigl bigr Bigl Bigr middle lvert rvert lVert rVert vert Vert langle
rangle lfloor rfloor lceil rceil lbrace rbrace
infty partial nabla ell hbar Re Im aleph prime angle triangle square Box diamond therefore because
dots ldots cdots vdots ddots quad qquad colon
begin end displaystyle textstyle scriptstyle limits nolimits substack cases
N Z Q R C
""".split())
# Lean spellings inside mathematics: method calls such as xs.length, and :: or ++ on lists.
_LEAN_MATH_RE = re.compile(r"['A-Za-z_)\]}]\.(?:\\(?:text|mathrm|operatorname)\{)?[A-Za-z][A-Za-z_]*|"
                           r"[A-Za-z_']\.[12](?!\d)|::|\+\+|\\forall\s*\\\{")  # ∀ {x y : ℕ}
# Words that are also English, or mathematics, when they turn up as the name of a fact or goal.
_NOT_LABELS = frozenset("""
a i this that left right zero one two three key main step base case top bot hard easy fact claim
goal bound he his her has have had how here hence hold holds help half high hand head him
""".split())
_LEAN_ONLY_LABELS = frozenset("ih IH inl inr mp mpr refl succ cons nil intro".split())
_WORD_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
# b \text{gcd } c: Lean's `b.gcd c` carried into a formula, a name between its two arguments.
_INFIX_NAME_RE = re.compile(r"[\w)']\s*\\(?:text|operatorname|mathrm)\{\s*([A-Za-z]+)\s*\}\s*(?=[A-Za-z0-9\\])")
_FLOOR_RE = re.compile(r"\\lfloor(.*?)\\rfloor")
_SUM_ARROW_RE = re.compile(r"\\(?:sum|prod|bigcup|bigcap)\s*_\{[^{}]*?\\to(?![A-Za-z])")
_BARE_TEXT_RE = re.compile(r"\\(?:text|operatorname)(?![A-Za-z])(?!\s*\{)")
_ROUND_RE = re.compile(r"\\(?:text|operatorname|mathrm)\{\s*round\s*\}")
# A change of the claim, said of the claim: "the claim m < n is replaced by", "the claim reduces to".
_CLAIM_CHANGED_RE = re.compile(
    r"\b(?:claim|goal)\b[^.]{0,80}?\b(?:is|are|gets?)\s+(?:replaced|rewritten|transformed|changed|reduced)\b|"
    r"\b(?:claim|goal)\b[^.$]{0,30}\b(?:reduces|becomes|turns into)\b|\bit (?:now )?suffices to\b", re.I)
# A fact said to be new: "is added to the known facts", "adds the fact".
_FACT_ADDED_RE = re.compile(
    r"\b(?:is|are)\s+(?:now\s+)?added\s+(?:to\s+the\s+(?:known\s+)?facts|as\s+(?:a\s+)?(?:new\s+)?(?:known\s+)?facts?)", re.I)
_GENERALIZING_RE = re.compile(r"\bgeneralizing\s+((?!with\b)[A-Za-z_][\w']*(?:\s+(?!with\b)[A-Za-z_][\w']*)*)")
_SUCCESSOR_RE = re.compile(r"\$\s*([^$]{1,15}?)\s*\$\s+is\s+(?:a|the)\s+successor\b")
_INFIX_WORDS = frozenset("and or if then else in mod is for where with to of not iff div such that on at as by "
                         "when otherwise are implies".split())
# An algebraic structure a sentence may name, and the classes of Lean's library that give one.
_STRUCTURES = {"ring": r"(?<![Ss]emi)Ring", "semiring": "Semiring", "field": "Field", "group": "Group",
               "monoid": "Monoid", "module": "Module", "vector space": "Module|VectorSpace"}
_SHEET_WORDS_RE = re.compile(r"\b(?:sub)?blocks?\b|\bsubgoals?\b", re.I)


def _leaked_labels(sh: Sheet, text: str, maths: list[str]) -> list[str]:
    """Lean's labels for facts and goals of this part (hn, ih, inl, refine_1) that a
    sentence shows to a reader who does not know Lean."""
    def is_label(name: str) -> bool:
        return (name not in sh.objects and name.lower() not in _NOT_LABELS
                # `hk` beside variables h and k is their product, not a name.
                and not all(ch in sh.objects for ch in name))

    def reads_as_label(name: str) -> bool:
        """In running text only a name that cannot be an English word counts: an author
        may call a fact `prime`, and Lean calls goals `empty` or `left`."""
        return bool(re.search(r"[\d_]", name) or name in _LEAN_ONLY_LABELS
                    or re.fullmatch(r"[hH][A-Za-z]{1,3}'?", name))

    words = set(_WORD_RE.findall(_MATH_RE.sub(" ", text)))
    found = {w for w in words & (sh.facts | sh.labels) if is_label(w) and reads_as_label(w)}
    for m in maths:
        m = re.sub(r"\\(?:text|mathrm|textit|textbf)\{[^{}]*\}", " ", m)  # words, not names
        m = re.sub(r"_\{?(\w+)\}?", r"\1", re.sub(r"\\[A-Za-z]+", " ", m))  # h_1 and h_{1}: h1
        found |= {w for w in set(_WORD_RE.findall(m)) & sh.facts if is_label(w)}
    return sorted(found)


_NUMBER_SETS = {"ℕ": "N", "ℤ": "Z", "ℚ": "Q", "ℝ": "R", "ℂ": "C", "Nat": "N", "Int": "Z", "Real": "R"}


def _spaced(code: str) -> str:
    return " ".join(code.split())


def _skeleton(formula: str) -> str:
    """The letters and digits of a formula, to tell whether a sentence's LaTeX and a line's
    Lean are the same formula whatever the notation: `2 ^ (n / 3)` and `2^{\\lfloor n/3 \\rfloor}`."""
    return re.sub(r"[^A-Za-z0-9]", "", re.sub(r"\\[A-Za-z]+", "", formula))


_IMAGE_RE = re.compile(r"image|range|\bmap\b|''|⁻¹'|↑\(", re.I)
_THEN_PROVED_RE = re.compile(
    r"(?:suffic|reduc)[^.]*(?:\.\s+This(?: claim| inequality| equality| statement)?|, which|, and this)\s+"
    r"(?:follows|holds|is (?:proved|proven|immediate|routine|shown|true))", re.I)
_RELATION_RE = re.compile(r"[=≠<≤>≥∣⊆⊂]")
_BETWEEN_RE = re.compile(r"[,:→↔⇒⇔∧∨¬↦⊢|;]")


def _divisions(code: str) -> set[tuple[str, str]]:
    """The pairs A, B with A ∣ B (or A ⊆ B) in a formula in Lean's symbols, inside brackets
    too, each side as its skeleton."""
    pairs, texts = set(), [code]
    while texts:
        depth, outer, inner = 0, [], []
        for ch in texts.pop():
            if ch in ")]}⟩":
                depth = max(0, depth - 1)
                if depth == 0:
                    texts.append("".join(inner))
                    inner = []
            if depth:
                inner.append(ch)
            # What stands in brackets belongs to its side but does not split it.
            outer.append(ch if not depth or not (_RELATION_RE.match(ch) or _BETWEEN_RE.match(ch)) else " ")
            if ch in "([{⟨":
                depth += 1
        for piece in _BETWEEN_RE.split("".join(outer)):
            sides = [_skeleton(side) for side in _RELATION_RE.split(piece)]
            signs = _RELATION_RE.findall(piece)
            pairs.update((a, b) for a, sign, b in zip(sides, signs, sides[1:]) if a and b and sign in "∣⊆")
    return pairs


def _mixed_division(sh: Sheet, text: str) -> str:
    """An "A divides B" (or "A is contained in B") in the sentence that this part of the proof
    has nowhere, though it has A and B, each in another such fact: the left side of one fact
    put with the right side of another. "" if there is none.

    Only these two relations. For = and ≤ the same test rejects right sentences: a reader is
    rightly told that $n^{k+1} = n^k \\cdot n$, which no line of the proof says."""
    known = set()
    for code in re.findall(r"`([^`]+)`", sh.text):
        known |= _divisions(code)
    sides = {side for pair in known for side in pair}
    joined = re.sub(r"\$\s+divides\s+\$", r" \\mid ", text)
    for formula in _MATH_RE.findall(joined):
        plain = _plain_code(re.sub(r"\\(?:mid|vert)(?![A-Za-z])", "∣", formula.strip("$")))
        for a, b in _divisions(plain):
            if min(len(a), len(b)) >= 3 and a != b and a in sides and b in sides and (a, b) not in known:
                return formula.strip("$").strip()
    return ""


_QUOTED_FACT_RE = re.compile(r"`([^\W\d][\w'✝₀-₉]*) : ([^`]+)`")


def _misquoted_fact(sh: Sheet, text: str) -> str:
    """A fact quoted as Lean code under its name (`h : P`) that the part has under that name
    with something else after the colon. "" if every such quotation is right."""
    def bare(code: str) -> str:
        return re.sub(r"[\s()↑]", "", code).replace("'", "✝")

    record = bare(sh.text)
    for name, fact in _QUOTED_FACT_RE.findall(text):
        if f"{name} :" in sh.text and bare(f"{name}:{fact}") not in record:
            return f"{name} : {fact}"
    return ""


def _ways_to_quote(step: str) -> set[str]:
    """The texts that count as quoting `step` (as a line shows it): all of it, with or
    without the "…" for a step that goes on and the `:=`, `with` or `=>` that opens what
    follows; or, for `have h : P := proof`, the part that names what is proved."""
    step = _spaced(step)
    whole = step.removesuffix(" …")
    bare = re.sub(r"\s*(:=|with|=>)$", "", whole)
    return {step, whole, bare, bare.split(" := ")[0]}


def _misquotes(sh: Sheet, about: list[int], text: str) -> list[str]:
    """For the reader learning Lean, who is shown the steps by name: a rule of a rewrite
    called a tactic, and a step quoted otherwise than it is written."""
    found = []
    rules, steps = set(), {}
    for n in about:
        node, lean = sh.node(n), sh.lines[n - 1]["lean"]
        if node is not None and node.rule_of_rewrite:
            if not lean.startswith("rfl"):
                rules |= {_spaced(lean), _spaced(lean).removeprefix("← ")}
            continue
        for shown in (lean, _primes(lean)):  # the model is shown n✝ as n'
            steps.setdefault(shown.split(" ")[0], set()).update(_ways_to_quote(shown))
    def tight(code: str) -> str:
        return "".join(code.split())  # `(a - b)^2` for `(a - b) ^ 2` is the same step

    written = {word: {tight(way) for way in ways} for word, ways in steps.items()}
    codes = [_spaced(c) for c in re.findall(r"`([^`\n]+)`", text)]
    if any(sh.node(n) is not None and sh.node(n).synthetic for n in about) \
            and re.search(r"\btactics?\s+`_ [^`]*`|`_ [^`]*`\s+tactic\b", text):
        found.append("It calls a link of the calc chain a tactic. A link states a relation between "
                     "two expressions: say \"the link `_ ≤ b`\" or \"the next link\".")
    for rule in sorted(rules):
        name = re.escape(rule)
        if re.search(rf"\btactics?\s+`{name}`|`{name}`\s+tactic\b", text):
            found.append(f"It calls `{rule}` a tactic. It is a lemma or a known fact, used as one "
                         f"rule of the rewrite: say \"rewriting with `{rule}`\".")
    for code in codes:
        word = code.split(" ")[0]
        # "`constructor <;> ...`" is the sentence's own way of saying the step goes on.
        cut = re.sub(r"\s*(\.\.\.|…)$", "", code)
        goes_on = cut != code and any(way.startswith(tight(cut)) for way in written.get(word, ()))
        # "`have n2_pos`", "`replace h`": the tactic and the name it gives, to say which step.
        goes_on = goes_on or (len(code.split()) == 2 and any(
            way.startswith(code + " ") for way in steps.get(word, ())))
        # `rscases h with x` for `rcases h with x`: the step's text under another tactic's name.
        rest = tight(code.partition(" ")[2])
        renamed = word not in steps and len(rest) > 3 and next(
            (w for w, ways in steps.items() if SequenceMatcher(None, w, word).ratio() > 0.7
             and any(tight(way.partition(" ")[2]) == rest for way in ways)), "")
        if renamed:
            found.append(f"It quotes a step as `{code}`. The step is written with `{renamed}`, not "
                         f"`{word}`: quote it exactly as the line gives it.")
        if " " in code and word in steps and tight(code) not in written[word] and not goes_on:
            right = next(s for n in about if (s := sh.lines[n - 1]["lean"]).split(" ")[0] == word
                         or _DAGGER_RE.sub(r"\1'", s).split(" ")[0] == word)
            found.append(f"It quotes a step as `{code}`, which is not how the step is written. "
                         f"Quote it exactly as the line gives it: `{right}`.")
    return found


def _whole_quotes(text: str, sh: Sheet, lines: list[int]) -> str:
    """A step that runs over several lines is shown by its first line and "…". Quoted
    without the "…" it reads as the whole step, so put the "…" back."""
    for n in lines:
        lean = sh.lines[n - 1]["lean"]
        if lean.endswith(" …"):
            text = text.replace("`" + lean.removesuffix(" …") + "`", "`" + lean + "`")

    def name_right(quote: re.Match) -> str:
        """`rsaces h with x | y` for the step `rcases h with x | y`: the tactic's name
        misspelt before the step's own text. Give it the name the step is written with."""
        word, _, rest = _spaced(quote.group(1)).partition(" ")
        for n in lines:
            right, _, written = _spaced(sh.lines[n - 1]["lean"]).partition(" ")
            if rest and rest == written and word != right and SequenceMatcher(None, word, right).ratio() >= 0.5:
                return "`" + right + " " + rest + "`"
        return quote.group(0)

    return re.sub(r"`([^`\n]+)`", name_right, text)


# Lean's `cos x ^ 2` is (cos x)²: applying a function binds tighter than `^`. Copied
# into LaTeX as "\cos x^2" it displays as the cosine of x².
_POWER_FUNCTIONS = {
    "cos": ("cos",), "sin": ("sin",), "tan": ("tan",), "cot": ("cot",), "cosh": ("cosh",),
    "sinh": ("sinh",), "tanh": ("tanh",), "log": ("log",), "ln": ("log",), "exp": ("exp", "rexp"),
    "arctan": ("arctan",), "arcsin": ("arcsin",), "arccos": ("arccos",),
}
_RAISED_IN_PLACE = {"cos", "sin", "tan", "cot", "cosh", "sinh", "tanh"}  # \cos^2 x is how these are written
_GROUP = r"\((?:[^()]|\([^()]*\))*\)"
_GREEK = (r"\\(?:alpha|beta|gamma|delta|epsilon|varepsilon|zeta|eta|theta|kappa|lambda|mu|nu|xi|pi|rho|"
          r"sigma|tau|phi|varphi|chi|psi|omega)(?![A-Za-z])")
_FUNCTION_POWER_RE = re.compile(
    r"\\(" + "|".join(sorted(_POWER_FUNCTIONS, key=len, reverse=True)) + r")(?![A-Za-z])\s*"
    r"(" + _GROUP + r"|(?:\d+\s*)?(?:[A-Za-z]|" + _GREEK + r")'*)\s*"
    r"\^\s*(\{[^{}]*\}|\d|[A-Za-z])")


def _power_readings(sh: Sheet, function: str) -> tuple[bool, bool]:
    """Whether the part has Lean's `f x ^ n`, the power of a value of the function, and
    whether it has `f (x ^ n)`, the function of a power."""
    names = "(?:" + "|".join(_POWER_FUNCTIONS[function]) + ")"
    of_value = re.search(r"(?<![\w.])(?:Real\.|Complex\.)?" + names + r" (?:[\w.↑'✝]+|" + _GROUP + r") \^", sh.text)
    of_power = re.search(r"(?<![\w.])(?:Real\.|Complex\.)?" + names + r" \((?:[^()]|\([^()]*\))*\^", sh.text)
    return bool(of_value), bool(of_power)


def _function_powers(text: str, sh: Sheet) -> str:
    """Write "\\cos x^2" as "\\cos^2 x" where the part only has Lean's `cos x ^ 2`,
    which is (cos x)². Where the part also has the cosine of a power, a rule asks for
    brackets instead (see `sentence_problems`)."""
    def fix(m: re.Match) -> str:
        function, argument, power = m.groups()
        of_value, of_power = _power_readings(sh, function)
        if not of_value or of_power:
            return m.group(0)
        number = power.strip("{}").strip()
        if function in _RAISED_IN_PLACE and number.isdigit() and int(number) >= 2:
            return f"\\{function}^{power} {argument}"
        return f"(\\{function} {argument})^{power}"  # "\cos^{-1} x" would read as the inverse function

    return _MATH_RE.sub(lambda maths: _FUNCTION_POWER_RE.sub(fix, maths.group(0)), text)


# A set given by listing one element that is a function's value: #\{f(j)\}, not #\{j \in s \mid ...\}.
_SIZE_OF_ONE_RE = re.compile(r"\\#\s*\\\{\s*([A-Za-z]\w*(?:\([^(){},|:\\]*\)|_\w|_\{\w+\}))\s*\\\}")
_UPRIGHT_RE = re.compile(r"(\\(?:text|textit|textrm|mathrm|mathit|operatorname)\{)([^{}]*)\}")


_SUBSET_SIGN_RE = re.compile(r"\\subset(?:eq)?(?![a-z])|⊂")

# A word of a formula that is no command, and does not stand in upright text already.
_WORD_IN_MATHS_RE = re.compile(
    r"\\(?:text\w*|math\w+|operatorname\*?|begin|end|left|right|big\w*)\s*\{[^{}]*\}|\\[A-Za-z]+"
    r"|(?<![A-Za-z0-9_.])([A-Za-z]{3,})(?![A-Za-z0-9_'])"
    r"(\s+(?=[A-Za-z]|\\(?:alpha|beta|gamma|delta|varepsilon|epsilon|lambda|mu|sigma|tau|varphi|phi|psi|omega)\b))?")


def _names_in_maths(text: str, sh: Sheet) -> str:
    """Inside a formula an underscore makes a subscript, so Lean's name `h_zero` displays as
    h with a small z and then "ero", and `#` is not a sign LaTeX will print. Write the names
    of this part upright with their underscores, and the signs so that they display."""
    # Not `x_1` or `a_n`, which read well as a letter with a subscript.
    named = sorted({n for n in (*sh.facts, *sh.labels, *sh.objects, *sh.lemmas)
                    if any(len(part) > 1 and not part.isdigit() for part in n.split("_")[1:])}
                   # `this : a < b` in slanted letters reads as a product, t times h times i times s.
                   | {n for n in sh.facts if len(n) > 1 and n.isascii() and n.isalpha()},
                   key=len, reverse=True)
    # So do Lean's own words, `equivShrink α`, `card s`, `deriv f`.
    words = set(re.findall(r"(?<![\w'])[A-Za-z]{3,}(?![\w'])", " ".join(re.findall(r"`([^`]*)`", " ".join(sh.shown)))))
    lone = re.search(r"#\{[^|{}]*\}|card \(?\{|Set\.ncard|encard", sh.text)

    def fix(found: re.Match) -> str:
        maths = found.group(0)
        # An unescaped `#` (Lean's count of a finite set), and the braces of the set after it.
        maths = re.sub(r"(?<!\\)#", r"\\#", maths)
        # `e.symm` is Lean's name for a part of e, not an exponent.
        maths = re.sub(r"\.\^\{(\\text\{\w+\})\}", r".\1", maths)
        # Lean's f^[n], f applied n times: only the bracket would be raised.
        maths = re.sub(r"\^\[([^\[\]]{1,30})\]", r"^{[\1]}", maths)
        out, at = [], 0
        while (start := maths.find("\\#{", at)) >= 0:
            depth, end = 0, -1
            for i in range(start + 2, len(maths)):
                depth += (maths[i] == "{") - (maths[i] == "}")
                if depth == 0:
                    end = i
                    break
            if end < 0:
                break
            out.append(maths[at:start] + "\\#\\{" + maths[start + 3:end] + "\\}")
            at = end + 1
        maths = "".join(out) + maths[at:]
        # Lean's `#(f j)`, the size of the set f j, told as #{f(j)}, the size of a set of one element.
        if not lone:
            maths = _SIZE_OF_ONE_RE.sub(r"\\#(\1)", maths)
        for name in named:
            maths = re.sub(r"(?<![\\A-Za-z0-9_{.])" + re.escape(name) + r"(?![A-Za-z0-9_'])",
                           lambda _: "\\text{" + name + "}", maths)
        maths = _WORD_IN_MATHS_RE.sub(
            lambda m: "\\text{" + m.group(1) + "}" + ("\\, " if m.group(2) else "")  # not "cards" for card s
            if m.group(1) in words else m.group(0), maths)
        # Upright text takes an underscore only when it is escaped.
        return _UPRIGHT_RE.sub(lambda m: m.group(1) + re.sub(r"(?<!\\)_", r"\\_", m.group(2)) + "}", maths)

    return _MATH_RE.sub(fix, text)


def _image(maths: str) -> str:
    maths = maths.replace("\\text{''}", "''")
    maths = re.sub(r"(?<=[\w)}])\s*''\s*(?=\()", "", maths)
    called = r"\\(?:text|operatorname|mathrm)\{[^{}]*\}"  # a name in several letters, with its argument if any
    maths = re.sub(r"(?<=[\w)}])\s*''\s*(\\uparrow\s*)?(" + called + r"(?:\s*\((?:[^()]|\([^()]*\))*\)|(?:\s|\\[ ,])+[A-Za-z]'*(?![A-Za-z]))?)",
                   lambda m: f"({(m[1] or '')}{m[2]})", maths)
    return re.sub(r"(?<=[\w)}])\s*''\s*((?:\\uparrow\s*)?)(\\(?!uparrow|text|operatorname|mathrm)[A-Za-z]+|[A-Za-z])((?:_\{[^{}]*\}|_\w|')*)",
                  r"(\1\2\3)", maths)


_EXPONENT = r"(\{(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*\}|\w)"
_INVERSE_POWER_RE = re.compile(r"(?<![A-Za-z\\])([A-Za-z]'*)\s*\^\{-1\}\s*(?:\^\s*" + _EXPONENT
                               + r"|\{\s*\^\s*" + _EXPONENT + r"\s*\})")
_POWER_OF_MINUS_ONE_RE = re.compile(r"(?<![A-Za-z\\])([A-Za-z]'*)\s*\^\{-1\s*\^\s*" + _EXPONENT + r"\}")


def _inverse_powers(maths: str, quoted: str) -> str:
    """Lean's `g⁻¹ ^ n` is the power of an inverse. `g^{-1}^{n}` is no formula and does not display;
    `g^{-1^{n}}` is another number."""
    maths = _INVERSE_POWER_RE.sub(lambda m: f"({m[1]}^{{-1}})^{m[2] or m[3]}", maths)
    return _POWER_OF_MINUS_ONE_RE.sub(
        lambda m: f"({m[1]}^{{-1}})^{m[2]}" if f"{m[1]}⁻¹ ^" in quoted else m[0], maths)


def _own_dots(text: str, sh: Sheet) -> str:
    """A `\\cdot` inside quoted code is made Lean's `*`, though it may stand for Lean's `•`.
    Where the quote is the lines' but for that sign, it gets the sign the lines have."""
    whole = "".join(sh.text.split())
    if "•" not in whole:
        return text

    def quote(m: re.Match) -> str:
        said = "".join(m.group(1).split())
        if "*" not in said or said in whole:
            return m.group(0)
        meant = re.search(re.escape(said).replace(r"\*", "[*•]"), whole)
        signs = iter(re.findall(r"[*•]", meant.group(0))) if meant else None
        return "`" + re.sub(r"[*•]", lambda _: next(signs), m.group(1)) + "`" if meant else m.group(0)

    return re.sub(r"`([^`\n]+)`", quote, text)


def _settled(text: str, sh: Sheet, lines: list[int], audience: str | None) -> str:
    """Everything fixed code does to a sentence a model wrote, given the lines it restates
    (numbered from 1). Doing it twice changes nothing."""
    # The arrow of a cast, ↑n, is noise to a reader who does not know Lean, except in a part
    # where a division or a subtraction rounds: there the arrows are what tells `↑n / ↑d`, an
    # exact quotient, from `n / d`, a rounded one.
    quoted = " ".join(sh.shown[n - 1] for n in lines)
    kinds = quoted_traps(_daggers(quoted), sh.sub.traps) | quoted_traps(quoted, sh.sub.traps)
    casts = not kinds & {"natDiv", "intDiv", "mixedDiv", "natSub", "otherSub", "divZero"}
    text = _names_in_maths(_function_powers(_whole_quotes(_fix_latex(text, audience, casts), sh, lines), sh), sh)
    text = _own_dots(signs.code(text), sh)
    record = sh.text + " " + sh.known(lines)
    text = signs.put_right(text, record, sh.objects, audience == "lean_learner")
    text = _MATH_RE.sub(lambda m: _inverse_powers(m.group(0), quoted), text)
    # `f '' s`, the image of s, displays as the second derivative of f. Written f(s), as usual.
    if re.search(r" '' ", sh.text) and not re.search(r"\w''", sh.text):
        text = _MATH_RE.sub(lambda m: _image(m.group(0)), text)
    # `x : ↑X`, an element of X, told as x : 𝟙X, with the identity of X from the same line.
    text = re.sub(r"(?<![\w\\])([A-Za-z]\w*'?)(\s*:\s*)\\mathbb\{1\}\s*([A-Za-z]\w*)",
                  lambda m: m[1] + m[2] + m[3] if f"`{m[1]} : ↑{m[3]}`" in quoted else m[0], text)
    # `intro s` over an earlier s, which Lean's record then shows as s': the new one is s.
    text = names.brackets(names.put_new_names_right(text, quoted), quoted)
    # `f ≫ g`, first f then g, told as f ∘ g, which is first g: turned round, or given Lean's sign.
    text = compose.put_right(text, quoted, record, audience == "lean_learner")
    # `Algebra R S`, S over R, told the other way round.
    text = signs.over_the_right_way(text, record)
    # Code is not typeset: `colimit.\iota` would be shown just so.
    text = re.sub(r"`[^`\n]+`", lambda code: re.sub(
        r"\\([A-Za-z]+)", lambda m: compose._GREEK.get(m[1], m[0]), code[0]), text)
    # Lean's ⊔ and ⊓ (join and meet) come back as \uplus and the like: signs of other operations.
    if "⊔" in sh.text and "⊎" not in sh.text:
        text = re.sub(r"\\uplus(?![A-Za-z])", r"\\sqcup", text)
    # Once more, now that a quote with `\mathbb{1}` in it has Lean's 𝟙 and can be found in the lines.
    return _own_dots(plain.put_right(text, [sh.shown[n - 1] for n in lines], record, audience == "lean_learner"), sh)


def _formulas_of(sh: Sheet) -> matching.Lines:
    """Every formula of the part: of its lines, and of what is known and to be proved before and after its steps."""
    if sh.formulas is None:
        codes = {}
        for node in sh.sub.walk():
            for g in node.goals_before + node.goals_after:
                codes[_one_line(g["target"])] = None
                codes.update({_shown(h["name"]) + " : " + _one_line(h["type"])
                              + (" := " + _one_line(h["value"]) if h.get("value") else ""): None for h in g["hyps"]})
        codes = dict.fromkeys(re.findall(r"`([^`]+)`", " ".join(sh.shown)) + [sh.plain(code) for code in codes])
        write = openings.writer(sh.stated, sh.around, sh.things, sh.kinds, sh.over, _names_here(sh, 1))
        sh.formulas = matching.Lines(codes, write, sh.lemmas.values())
    return sh.formulas


def _other_formula(sh: Sheet, quoted: str, text: str) -> str:
    """A formula of the sentence that this part of the proof does not have, in whatever notation."""
    found = matching.strange(text, _formulas_of(sh)) if "$" in text else []
    if not found:
        return ""
    formula, how = found[0]
    near = matching.nearest(formula, re.findall(r"`([^`]+)`", quoted))
    near = f" The nearest one in these lines is `{near}`." if near and len(near) <= 300 else ""
    if how == "brackets":
        return (f"In ${formula.strip()}$ other things stand under a fraction bar than in the lines.{near} "
                "Give every formula as the line has it, with its brackets.")
    return (f"The formula ${formula.strip()}$ does not occur in this part of the proof.{near} "
            "Give every formula as the line has it, sign for sign, and none of your own.")


_QUOTED_STEP_RE = re.compile(r"\w+\[(.*?)\]?")


def _quote_from_nowhere(sh: Sheet, lines: list[int], text: str) -> str:
    """Code quoted from Lean that this part of the proof does not have: `f^i` for `f^[i]`, signs gone wrong."""
    def bare(code: str) -> str:
        return re.sub(r"_(?=\d)", "", "".join(code.split()).translate(_SUB_SUPER)).replace("✝", "'")

    codes = [code for code in re.findall(r"`([^`\n]+)`", text) if len(code) > 2]
    if not codes:
        return ""
    record = bare(" ".join([sh.text, sh.known(lines), *sh.lemmas, *sh.lemmas.values(), *(line["lean"] for line in sh.lines)]))
    for code in codes:
        for piece in re.split(r"…|\.\.\.", bare(code).rstrip(".,;:")):
            step = _QUOTED_STEP_RE.fullmatch(piece)  # `rw [h]`, for one rule of a longer rewrite
            if piece not in record and not (step and all(rule in record for rule in step[1].split(","))):
                return (f"It quotes `{code}`, which is nowhere in this part of the proof. Copy code from the line, "
                        "sign for sign, or write it as a formula.")
    return ""


def _against_the_record(sh: Sheet, lines: list[int], text: str) -> list[str]:
    """What a sentence gets wrong that a comparison with Lean's own lines shows: the order of a
    composition, which of two variables of one name is meant, an object taken for another."""
    quoted = " ".join(sh.shown[n - 1] for n in lines)
    return [p for p in (compose.problem(text, quoted, sh.text + " " + sh.known(lines)),
                        names.other_list(text, quoted + " " + sh.known(lines)),
                        names.wrong_newcomer(text, quoted), names.misread(text, quoted, sh.text),
                        facts.problem(text, quoted + " " + sh.known(lines), sh.text + " " + sh.known(lines)),
                        facts.average(text, quoted)) if p]


def _not_in_the_record(sh: Sheet, lines: list[int], text: str) -> list[str]:
    """What a sentence has of its own: a formula, or code quoted from Lean, that the proof does not have."""
    quoted = " ".join(sh.shown[n - 1] for n in lines)
    return [p for p in (_quote_from_nowhere(sh, lines, text), _other_formula(sh, quoted, text)) if p]


# Lean's own way to write a function, in a formula: \text{fun } x \Rightarrow e, or \lambda x. e.
_LEANS_FUNCTION_RE = re.compile(r"\\(?:text|mathrm|mathsf|operatorname)\{\s*fun(?![A-Za-z])|(?<![A-Za-z\\{])fun(?![A-Za-z])|"
                                r"\\lambda\s*[A-Za-z]\w*'*\s*(?:\.\s*[^\s$]|\\(?:Rightarrow|mapsto)(?![A-Za-z])|=>)")


def _leans_functions(audience: str, text: str) -> list[str]:
    """For a reader who does not know Lean: a formula with Lean's notation for a function. Of 19 such
    sentences that were judged, 15 were called imprecise and 4 wrong."""
    if audience == "lean_learner" or not any(_LEANS_FUNCTION_RE.search(m) for m in _MATH_RE.findall(text)):
        return []
    return ["A formula has Lean's notation for a function (`fun x => e`), which this reader does not know. Write the "
            "function as $x \\mapsto e$; where it is applied to something, as in `(fun x => e) a`, write its value there."]


_ALSO = " Also assumed"  # what earlier versions added to a sentence that left a condition out
def sentence_problems(sh: Sheet, audience: str, item: dict, many: bool = False) -> list[str]:
    """What fixed rules find wrong with one sentence, given the lines it restates.
    `item` is {"lines": [numbers from 1], "text"}. `many`: the sentence is one of an
    overview, which may draw on any number of lines."""
    lines, text, maths = item["lines"], item["text"], _MATH_RE.findall(item["text"])
    if not lines:
        return ["It does not say which lines it restates."]
    if len(text) > MAX_ITEM_CHARS or re.search(r'"(lines|items|title|text|content)"\s*:', text):
        return ["This is not one or two sentences."]  # e.g. a whole answer pasted into one item
    found = [unclosed] if (unclosed := signs.unclosed(text)) else []
    if len(lines) > MAX_LINES_PER_ITEM and not many:
        found.append(f"It restates {len(lines)} lines at once. Restate at most three lines in one "
                     "item, so that each step is said clearly.")
    about = [n for n in lines if sh.lines[n - 1]["lean"]]
    steps = [sh.node(n) for n in about]
    if about and all("(a backward step" in sh.lines[n - 1]["text"] for n in about) \
            and not _BACKWARD_RE.search(text):
        found.append("The lines replace the claim by another one (a backward step), and nothing new "
                     "is known yet. Say that it now suffices to prove the new claim; do not say "
                     "that it holds or has been shown.")
    if about and all("link of the calc chain" in sh.lines[n - 1]["text"] for n in about) \
            and _REDUCES_RE.search(text):
        found.append("The lines are links of a calc chain. A link states a relation between two "
                     "expressions (the left side is the previous link's right side); it does not "
                     "replace the claim. Say what the link relates, for example \"next, A is "
                     "equivalent to B\", and do not say that the claim reduces to or becomes something.")
    # "It suffices", "the claim reduces to": only where a line does put another claim in the
    # place of the old one. A block that simply proves its own goal (one of several in a
    # term proof, say) reduces nothing to anything.
    changes_claim = ("replaces the claim", "the claim becomes", "splits this into", "takes up",
                     "replaces what is to be given", "what is asked for becomes",
                     "remains to be proved", "of the equivalence this leaves", "run ")
    if about and not any(mark in sh.lines[n - 1]["text"].lower() for n in about for mark in changes_claim) \
            and re.search(r"\breduc\w*|\bsuffic\w*", text, re.I):
        found.append("It says that something suffices or that the claim reduces to something. None "
                     "of these lines puts a new claim in place of the old one: they say what is "
                     "proved. Say that, for example \"first, A is proved\".")
    # A step that changes a known fact and leaves the claim alone, told as changing the claim:
    # the altered fact then reads as what remains to be proved.
    if about and all("the claim is unchanged" in sh.lines[n - 1]["text"] for n in about) \
            and not any(mark in sh.lines[n - 1]["text"].lower() for n in about for mark in changes_claim) \
            and (_CLAIM_CHANGED_RE.search(text) or re.search(
            r"\b(?:simplif\w*|reduc\w*|chang\w*|transform\w*|rewrit\w*|turn\w*)\s+the\s+(?:claim|goal)\b|"
            r"\b(?:claim|goal)\b[^.$]{0,30}\b(?:becomes?|is now|turns? into|simplifies|reduces)\b", text, re.I)):
        found.append("It says the claim changes, or that it suffices to prove something else. In these "
                     "lines the claim is unchanged: what changes is a known fact. Say that the known "
                     "fact now reads as the line gives it.")
    # A variable given another kind of number than the line gives it: `R : NNReal` told as
    # a real number, `k : ℤ` as a natural number.
    declared = {}
    for code in re.findall(r"`([^`]+)`", " ".join(sh.shown[n - 1] for n in lines)):
        typed = re.fullmatch(r"((?:[^\s:()]+ )+): (\S+)(?: := .*)?", code)
        if typed:
            declared.update({name: typed.group(2) for name in typed.group(1).split()})
    for name, letter in re.findall(r"(?<![A-Za-z\\])([A-Za-z]\w*'?)\s*(?::|\\in)\s*\\mathbb\{([A-Z])\}", " ".join(maths)):
        kind = declared.get(name)
        if kind and _NUMBER_SETS.get(kind, "") != letter:
            found.append(f"It gives {name} as an element of $\\mathbb{{{letter}}}$. The line has "
                         f"`{name} : {kind}`: keep that kind of number.")
            break
    # The same where the formula said to "suffice" is the very claim the lines prove, as
    # when one block of a term proof is introduced by "it suffices to prove A".
    proved = {_skeleton(c) for n in about for c in re.findall(
        r"(?:proves|proof of) `([^`]+)`", sh.lines[n - 1]["text"])}
    replaced_by = {_skeleton(c) for n in about for c in re.findall(
        r"(?: by|becomes) `([^`]+)`", sh.lines[n - 1]["text"])}
    for said in re.findall(r"(?:suffices to (?:prove|show)|reduces to(?: showing| proving)?)(?: that)?\s*"
                           r"\$([^$]+)\$", text, re.I):
        if _skeleton(_plain_code(said)) in proved - replaced_by:
            found.append(f"It says it suffices to prove ${said.strip()}$, or that the claim reduces to "
                         "it. That is the claim these lines prove, not one that something else was "
                         "reduced to. Say that it is proved: \"first, A is proved\".")
            break
    # Only automation that finishes its goal outright: where a step leaves a goal
    # behind, Lean did record what the claim became, and saying so is fine.
    if steps and all(n.automation and n.is_leaf and not n.focus()[1] for n in steps) \
            and _INTERMEDIATE_RE.search(text):
        found.append("It says what the claim \"simplifies to\" or \"reduces to\" inside an automation "
                     "step. Lean records no intermediate form there: state the claim as it is in "
                     "the line and say only that it follows by simplification or arithmetic.")
    # 0, 1 and 2 come in with ordinary notation (the length of the empty list,
    # $2k$ for `k + k`), so only other numbers count as invented.
    # Quoted Lean code is checked too: a long number copied with digits doubled is another number.
    in_code = {n for code in re.findall(r"`([^`\n]+)`", text)
               for n in re.findall(r"(?<![\w.])\d+(?:\.\d+)?(?![\w])", code)}
    invented = sorted(({n for m in maths for n in _NUMBER_RE.findall(_SUBSCRIPT_RE.sub("", m))} | in_code)
                      - sh.numbers - {"0", "1", "2"}, key=float)
    if invented:
        found.append("The formulas contain " + ", ".join(invented) + ", a number that occurs "
                     "nowhere in this part of the proof. Keep every formula exactly as the lines give it.")
    quoted = " ".join(sh.shown[n - 1] for n in lines)
    found += _against_the_record(sh, lines, text)
    # `A ↪ B` is the injective maps from A to B; `A → B` is all of them, and far more.
    if "↪" in quoted and "→" not in quoted and re.search(r"\\to(?![A-Za-z])|\\rightarrow|→", text) \
            and not re.search(r"\\hookrightarrow|↪", text):
        found.append("The lines have `↪`: the injective maps (embeddings) from one to the other. The "
                     "sentence writes a plain arrow, which stands for all maps. Write $\\hookrightarrow$, "
                     "or say \"injective maps\".")
    # The line's own note says which kind of limit its formulas state.
    if "means that `f` tends to" in quoted and "means that `f` converges to" not in quoted \
            and re.search(r"\bconverg", text, re.I):
        found.append("The lines are about a function that tends to infinity (see the note on Tendsto "
                     "in the line). That is not convergence. Say that it tends to infinity, or grows "
                     "beyond every bound, and do not say that it converges.")
    fact = _INDUCTION_FACT_RE.search(quoted)
    on = _INDUCTION_ON_RE.search(text)
    if fact and on:
        # `_plain_code` turns the sentence's LaTeX back into Lean's symbols, to compare.
        said, meant = ("".join(_plain_code(s).split()) for s in (on.group(1), fact.group(1)))
        simple = _SIMPLE_FORMULA_RE.fullmatch(on.group(1).strip()) and _SIMPLE_FORMULA_RE.fullmatch(fact.group(1))
        if re.fullmatch(r"[A-Za-z]'?", said) or (simple and said != meant):
            found.append(f"It says the induction is on ${on.group(1).strip()}$. The line says it is over "
                         f"the known fact `{fact.group(1)}`, not over a variable. Say that it is an "
                         "induction on that fact, or do not say what the induction is on.")
    # Lean does not mark a fact as an induction hypothesis. Only the author's own name
    # for it (`ih`, `IH`, `ih₁`) in these lines says that it is one.
    if re.search(r"\binducti(?:on|ve) hypothes[ie]s\b", text, re.I) \
            and not re.search(r"(?<![A-Za-z])(?:ih|IH)(?![A-Za-z])", quoted):
        found.append("It calls something the induction hypothesis. The lines do not say which fact, "
                     "if any, is an induction hypothesis. Give the fact as the line has it, without "
                     "calling it that.")
    # A lemma named in these steps may itself be a statement about all n; then leave this be.
    if not any(n.lemmas for n in steps):
        fixed = _fixed_variables(quoted)
        for name in sorted({m.group(1) for m in _FOR_ALL_RE.finditer(text)} & fixed):
            found.append(f"It says \"for all\" about {name}. In these lines {name} is one fixed "
                         f"variable, and no formula in them is a statement about every {name}. "
                         "Give each formula as the line has it, without \"for all\".")
    # `a \\" b` for `a \\cdot b` or `a \\mid b`: a slip in the writing of the reply. It displays as a
    # quotation mark, and the relation is gone.
    if any('"' in re.sub(r"\\text\{[^{}]*\}", "", m) for m in maths):
        found.append("A formula has a quotation mark in it where a sign belongs, such as $\\cdot$ or "
                     "$\\mid$. Write the formula of the line in full.")
    if re.search(r"\breal(?:[- ]valued|[- ]numbers?)\b", text) and not re.search(r"ℝ|[Rr]eal", sh.text):
        found.append("It speaks of real numbers. The lines have none: say what kind of thing it is as "
                     "the line gives it.")
    # "y ⊂ s" for the line's `y ∈ s`: the very same expression, with the other sign.
    bare_lines = "".join(quoted.split())
    for formula in maths:
        said = "".join(_plain_code(_SUBSET_SIGN_RE.sub("⊆", formula)).split())
        wrong = [m for m in re.finditer(r"(?=(.{3,8})⊆(\w'?))", said)
                 if f"{m[1]}∈{m[2]}" in bare_lines and f"{m[1]}⊆{m[2]}" not in bare_lines]
        if wrong:
            found.append(f"It says that something is a subset of {wrong[0][2]}. The line says it is an "
                         f"element: `∈`, not `⊆`. Write $\\in {wrong[0][2]}$.")
            break
    # 2^3^{n}: TeX refuses it, and (2^3)^n is not 2^(3^n).
    if any(re.search(r"\^\s*" + _EXPONENT + r"\s*\^", _INVERSE_POWER_RE.sub("", m)) for m in maths):
        found.append("It writes a power of a power without brackets, which does not display. Write "
                     "$(a^b)^c$ or $a^{b^c}$, whichever the line has.")
    # Seen for an iterated preimage, `f^[j] ⁻¹' s`: a superscript with a bar in it, which means nothing.
    if any(re.search(r"\^\s*\{[^{}]*\\\|[^{}]*\}", m) for m in maths):
        found.append("It writes a superscript with a bar in it, which the lines do not have. In Lean, `f^[j]` "
                     "is f applied j times and `f ⁻¹' s` is the preimage of s under f. Say it in words.")
    # Lean's `x₂` and `x2` are two names; set as x_2 they are one. Told apart, they were still mixed up
    # (x2 + x2 for the line's x2 + x₂), so a formula with either must be the line's, sign for sign.
    for name, index in sorted(set(re.findall(r"(?<!\w)([A-Za-z])([0-9])(?!\w)", quoted))):
        low = name + "₀₁₂₃₄₅₆₇₈₉"[int(index)]
        if not re.search(rf"(?<!\w){low}(?!\w)", quoted):
            continue
        either = re.compile(rf"(?<![A-Za-z\\]){name}_?(?:{index}|\{{{index}\}})(?!\d)")
        for formula in filter(either.search, maths):
            said = re.sub(r"_\{?(\d)\}?", lambda m: "₀₁₂₃₄₅₆₇₈₉"[int(m[1])], formula.strip("$"))
            said = "".join(_plain_code(re.sub(r"\^\{(\w)\}", r"^\1", said)).split())
            if low not in said and name + index not in said or not re.search(r"[=<>≤≥≠]", said):
                looks_alike = len(re.findall(re.escape(low), said)) > 1  # "x_1, x_2, x_2 are integers"
            else:
                looks_alike = said.rstrip(".,") not in "".join(quoted.split())
            if looks_alike:
                found.append(f"The lines have two variables, {low} and {name}{index}, and this formula mixes "
                             f"them up: {formula}. Write ${name}_{index}$ for {low} and $\\text{{{name}{index}}}$ "
                             f"for {name}{index}, and give the formula exactly as the line has it.")
                break
    # A fact's name standing where a number belongs: `a' : b' = a` told as "a' = 2".
    as_facts = set(re.findall(r"`([A-Za-z]\w*'*) : (?:(?!:=)[^`{])*[=<>≤≥≠∈∣][^`{]*`", " ".join(sh.shown)))  # `x' : ℚ := y` is none
    for name in sorted(n for n in as_facts if n in sh.facts or n.endswith("'")):  # a': Lean's own name
        if not re.search(rf"`(?:[^`:]* )?{re.escape(name)}(?: [^`:]*)? : (?:ℕ|ℤ|ℚ|ℝ|ℂ)`", sh.text) and any(
                re.search(rf"(?<![A-Za-z0-9_\\'.^{{(]){re.escape(name)}\s*(?:=|<|>|\\(?:le|ge|lt|gt|ne|leq|geq|neq|in)(?![a-z]))", m)
                for m in maths) or re.search(rf"\bvalues? of \${re.escape(name)}\$", text):
            found.append(f"It writes {name} as if it were a number or an object. In the lines {name} is the "
                         "name of a known fact. Use the names the lines give the variables.")
    # A name of its own making: b' for the b of the lines. (Not f' for a derivative of f.)
    if maths and not re.search(r"deriv|Deriv", sh.text):
        made_up = {m.group(1) for formula in maths for m in re.finditer(r"(?<![A-Za-z\\])([A-Za-z])'(?!')", formula)}
        for name in sorted(made_up):
            if not re.search(rf"(?<!\w){name}'", sh.text) and re.search(rf"(?<!\w){name}(?!\w)", quoted):
                found.append(f"It speaks of {name}', a name the lines do not have. They have {name}. "
                             "Use the names of the lines.")
    for name in sorted(sh.primed):
        # The lines speak of n' (Lean's n✝); the sentence uses n in its formulas and never n'.
        bare = re.compile(rf"(?<![A-Za-z\\]){re.escape(name)}(?![A-Za-z0-9'_^])")
        marked = re.compile(rf"(?<![A-Za-z\\]){re.escape(name)}\s*('|_|\^)")
        if re.search(rf"(?<![A-Za-z]){re.escape(name)}'", quoted) and maths \
                and any(bare.search(m) for m in maths) and not any(marked.search(m) for m in maths):
            found.append(f"The lines are about {name}', which is a different variable from {name}. "
                         f"The formulas only use {name}. Write ${name}'$ wherever the lines have {name}'.")
        # x'' taken for a square, though the lines have no power of anything called x.
        power = re.compile(rf"(?<![A-Za-z\\]){re.escape(name)}'*\s*\^")
        if any(power.search(m) for m in maths) and not re.search(
                rf"(?<![\w.]){re.escape(name)}'*\s*(?:\^|[⁰¹²³⁴⁵⁶⁷⁸⁹])", quoted):
            found.append(f"It writes a power of {name}. The lines have none: {name}', {name}'' and so on "
                         "are names of different variables. Write them with their primes.")
    # Arithmetic that only looks ordinary: the natural-number root, and division that rounds.
    kinds = quoted_traps(_daggers(quoted), sh.sub.traps) | quoted_traps(quoted, sh.sub.traps)
    in_maths = " ".join(maths)
    says_rounding = "\\lfloor" in in_maths or re.search(
        r"natural-number|integer (part|quotient|division|square root)|rounded? down|whole-number|"
        r"\bquotient\b|\bfloor\b", text, re.I)
    # A sentence that keeps Lean's own `(2 * n).sqrt` beside a `\sqrt` has not merged the two.
    if "natSqrt" in kinds and "\\sqrt" in in_maths and not says_rounding \
            and not re.search(r"(?<!\\)sqrt", text):
        found.append("The lines have k.sqrt, the natural-number square root: the largest natural "
                     "number whose square is at most k. Write it as $\\lfloor \\sqrt{k} \\rfloor$, and "
                     "keep a plain $\\sqrt{\\;}$ for the real root only.")
    # Only where no number is cast to another kind: there every / of the formula rounds.
    # The reader learning Lean is shown Lean's `n / 3` as it is, with the line's note on it.
    if "natDiv" in kinds and "↑" not in quoted and re.search(r"/|\\frac|\\div", in_maths) \
            and not says_rounding and audience != "lean_learner":
        found.append("The / in these lines is division of natural numbers, which rounds down. "
                     "Write it as such, $\\lfloor n / 3 \\rfloor$, or say that the division rounds down.")
    # The reader learning Lean sees `↑b / ↑a` as Lean writes it; a fraction is another matter.
    if "intDiv" in kinds and "\\frac" in in_maths and not says_rounding:
        found.append("A / in these lines is division of integers, which gives an integer (it rounds). "
                     "A fraction says exact division. Write $\\lfloor b / a \\rfloor$ where the line "
                     "divides integers, or say that the division rounds.")
    if any("is the theorem being proved itself" in sh.lines[n - 1]["text"] for n in lines) \
            and not re.search(r"recurs|itself|induct|smaller|same (theorem|statement)", text, re.I):
        found.append("A line says the step uses the theorem being proved itself, on other values (a "
                     "recursive use). Say so: \"by the theorem itself, applied to n and k\". It is not "
                     "a hypothesis of the theorem.")
    prose_only = re.sub(r"`[^`\n]*`", " ", _MATH_RE.sub(" ", text))
    numbered = sorted(set(re.findall(r"\blines? \d+\b", prose_only, re.I)))
    if numbered:
        found.append("It refers to the lines by number (" + ", ".join(numbered) + "). The reader does "
                     "not see numbered lines: say what the step does instead.")
    if re.match(r"\s*(is|are) run\b", text, re.I):
        found.append("The sentence has no subject. Say what is run: name the step, or say what it does.")
    if audience == "lean_learner":
        found += _misquotes(sh, about, text)
    if audience != "lean_learner":
        prose = _MATH_RE.sub(" ", text)
        words = sorted(set(_LEAN_WORD_RE.findall(prose)) | set(_LEAN_NAME_RE.findall(prose)))
        if "`" in prose:
            words.append("code in backticks")
        if words:
            found.append("It uses Lean vocabulary this reader does not know: " + ", ".join(words) + ".")
        limit_words = sorted(set(_LIMIT_WORDS_RE.findall(text)))
        if limit_words:
            found.append("It uses Lean's notation for limits (" + ", ".join(limit_words) + "), which "
                         "this reader does not know. Say in words what tends to what, as the note in "
                         "the line does, or write it as a limit: $a_n \\to 0$ as $n \\to \\infty$.")
        lean_math = sorted({hit for m in maths for hit in _LEAN_MATH_RE.findall(m)})
        if lean_math:
            found.append("The mathematics uses Lean notation (" + ", ".join(lean_math) + "). Write it "
                         "in ordinary notation: $|xs|$ for xs.length, $n + 1$ for n.succ, and a "
                         "function applied the Lean way, n.f k, as $\\operatorname{f}(n, k)$.")
        if re.search(r"(?<![A-Za-z])False(?![A-Za-z])", text):
            found.append("It says False, which is Lean's name for a contradiction. Say that a "
                         "contradiction is to be derived, or has been derived, as the line has it.")
        labels = _leaked_labels(sh, text, maths)
        if labels:
            found.append("It uses Lean's labels (" + ", ".join(labels) + "), which this reader does "
                         "not know. State the fact itself in place of its name, and describe a "
                         "case by what is assumed in it.")
        # Only a name the lines have in Lean's dotted form: `Fin n`, "divides" and the like are
        # ordinary writing, and no slip.
        between = sorted({m.group(1) for formula in maths for m in _INFIX_NAME_RE.finditer(formula)
                          if m.group(1).lower() not in _INFIX_WORDS
                          and re.search(r"\." + re.escape(m.group(1)) + r"(?![A-Za-z0-9_])", sh.text)})
        if between:
            found.append("A formula has a name written between the two things it is applied to ("
                         + ", ".join(between) + "), which is Lean's way: `b.gcd c`. Write it as a "
                         "function of both, $\\gcd(b, c)$ or $\\operatorname{f}(b, c)$, and keep "
                         "what comes after it outside: `a ^ b.gcd c - 1` is $a^{\\gcd(b, c)} - 1$.")
        sheet_words = sorted({w.lower() for w in _SHEET_WORDS_RE.findall(_MATH_RE.sub(" ", text))})
        if sheet_words:
            found.append("It speaks of the proof's text (" + ", ".join(sheet_words) + "). Speak of the "
                         "argument: \"this part of the argument\", \"it remains to prove\".")
    # `AddCommMonoidWithOne R` told as "a ring R": a condition the theorem does not have.
    if not re.search(r"[ℝℚℂℤ]", sh.text):
        given = sorted(set(re.findall(r"inst[^:`]* : ([A-Z][A-Za-z]+)", sh.text)))
        for word, classes in _STRUCTURES.items():
            if re.search(rf"\b{word}s?\b", text, re.I) and given \
                    and not re.search(classes, sh.text) and not re.search(rf"\b{word}s?\b", sh.text, re.I):
                found.append(f"It speaks of a {word}. Nothing in this part is given as a {word}: the "
                             "lines have " + ", ".join(f"`{c}`" for c in given) + ". Name the "
                             "structure as the lines have it, or do not name it.")
    # "a c + b d divides a d + b c" told with the divisor of the other case.
    mixed = _mixed_division(sh, text)
    if mixed:
        found.append(f"It says ${mixed}$. No line says that: its two sides come from two different "
                     "facts. Copy each fact from its own line, both sides.")
    misquoted = _misquoted_fact(sh, text)
    if misquoted:
        found.append(f"It quotes `{misquoted}`. The lines have another statement under that name: copy "
                     "it letter for letter, or say it in words.")
    # `MonovaryOn x y`: x and y go the same way.
    if re.search(r"\bopposite (?:directions?|ways?|senses?|monotonicity)\b", text, re.I) \
            and "Monovary" in sh.text and "Antivary" not in sh.text:
        found.append("It speaks of opposite directions. The lines have `Monovary` or `MonovaryOn`, which "
                     "says that the two functions vary in the same direction.")
    # The image of a set under a map, where no line has a map applied to a set.
    if re.search(r"\bthe image of\b", text, re.I) and not _IMAGE_RE.search(sh.text):
        found.append("It speaks of the image of something, and no line has one. Name the set the line "
                     "names, without \"the image of\".")
    # `suffices B`: the steps inside show that B is enough. "It suffices to prove B. This
    # follows by simplification" reads as if B were proved already.
    if any("prove the earlier claim" in sh.lines[n - 1]["text"] for n in about) and _THEN_PROVED_RE.search(text):
        found.append("After saying what it suffices to prove it goes on \"this follows\", which reads as if "
                     "the new claim were proved here. These lines prove only that the new claim is "
                     "enough. Say \"it suffices to prove B, because B gives the earlier claim by routine "
                     "simplification\", or stop after \"it suffices to prove B\".")
    if any("prove the earlier claim" in sh.lines[n - 1]["text"] for n in about) \
            and re.search(r"\bequivalent\b", text, re.I):
        found.append("It calls the two claims equivalent. These lines prove one direction only: that the "
                     "new claim is enough for the earlier one. Say \"it suffices to prove\".")
    # The theorem's own claim, told as the first thing the proof shows.
    if many and 1 in lines and re.search(r"\b(?:begins|starts) by (?:showing|proving|establishing)\b", text, re.I):
        found.append("It says the proof begins by showing what line 1 gives as the claim to be proved. "
                     "That is what the whole proof is for: say \"the aim is to show\".")
    # "The fact F is added to the known facts" where the lines add nothing: F was given, and
    # the step only names it.
    quoted_lines = " ".join(sh.lines[n - 1]["text"] for n in lines)
    if _FACT_ADDED_RE.search(text) and not re.search(
            r"\badds the known fact|\bNew here\b|\bintroduces\b|\bBesides what\b", quoted_lines, re.I):
        found.append("It says a fact is added to the known facts. These lines add none: a fact the "
                     "step names was known already. Say that the step uses that fact, or leave it out.")
    # `induction k generalizing n`: the statement is proved for every n at each stage. A model
    # reads "generalizing" as its opposite and writes "for a fixed n".
    general = [v for m in _GENERALIZING_RE.finditer(sh.text) for v in m.group(1).split()]
    if general and re.search(r"\bfixed\b", text, re.I):
        found.append("It calls a variable fixed. The induction here generalizes "
                     + ", ".join(f"${v}$" for v in dict.fromkeys(general)) + ": at each stage the "
                     "statement is proved for every value of it. Say \"for all\" of it, or do not "
                     "say how it is treated.")
    # `IsCoprime a b` (some u·a + v·b = 1) told as gcd(a, b) = 1: another statement, and in a
    # general ring one that need not even make sense.
    if "IsCoprime" in sh.text and not re.search(r"gcd", sh.text, re.I) \
            and any(re.search(r"\\gcd|\\operatorname\{gcd\}|\\text\{gcd\}", f) for f in maths):
        found.append("It writes $\\gcd(a, b) = 1$ for `IsCoprime a b`. The lines have no gcd: "
                     "`IsCoprime a b` says that $ua + vb = 1$ for some $u$, $v$, which is not the same "
                     "in a general ring. Say that $a$ and $b$ are coprime.")
    # "the case where n is a successor": which variable a goal labelled `succ` is about is not
    # in the lines, and the guess is often the wrong one (the split was on k).
    guessed = _SUCCESSOR_RE.search(text)
    if guessed and "successor" not in sh.text and not any(
            re.search(r"(?<![A-Za-z0-9_'])" + re.escape(guessed.group(1).strip()) + r"(?![A-Za-z0-9_'])", step)
            for step, _ in (sh.origin or {}).values()):
        found.append(f"It says that ${guessed.group(1)}$ is a successor. The lines do not say which "
                     "variable a goal labelled `succ` is about, and it is often another one. Say "
                     "\"in the successor case\" without naming a variable, or describe the case "
                     "by the facts and the claim the line gives.")
    # `↑x` told as "⌊x⌋": a rounding where the lines have a number read as an integer or a real.
    if "⌊" not in sh.text:
        floors = sorted({m.group(1).strip() for formula in maths for m in _FLOOR_RE.finditer(formula)
                         if not re.search(r"/|\\(?:frac|div|sqrt|log)", m.group(1))})
        if floors:
            found.append("It writes a rounding down, $\\lfloor " + floors[0] + " \\rfloor$, where nothing "
                         "is divided. The lines' `↑x` is the number x itself, read as an integer or a "
                         "real number, not a rounding: write $x$ or $\\uparrow x$.")
    if any(_SUM_ARROW_RE.search(m) for m in maths):
        found.append("A formula has an arrow under a sum or union sign ($\\sum_{i \\to s}$). For "
                     "\"i in s\" write $\\sum_{i \\in s}$.")
    if any(_BARE_TEXT_RE.search(m) for m in maths):
        found.append("A formula has \\text with no braces after it; it will not display. Write "
                     "relations as LaTeX commands ($\\le$, $\\in$) and words as \\text{...}.")
    if any(_STRAY_BREAK_RE.search(m) and "\\begin{" not in m for m in maths):
        found.append("A formula has a stray line break (two backslashes) or a backslash before a "
                     "slash; it will not display as meant. Write every sign as one LaTeX command, "
                     "for example $x \\in s$.")
    if text.count("$") % 2 or any(len(re.findall(r"(?<!\\)\{", m)) != len(re.findall(r"(?<!\\)\}", m))
                                  for m in maths):
        found.append("The dollar signs or the braces of a formula do not match; it will not "
                     "display. Put each formula between its own pair of dollar signs, and keep "
                     "words outside them.")
    if any(_ROUND_RE.search(m) for m in maths):
        found.append("It writes \"round\" for a division that rounds down. \"Round\" reads as "
                     "rounding to the nearest whole number, which is another number: write "
                     "$\\lfloor b / a \\rfloor$, or say that the division rounds down.")
    raw = sorted({ch for m in maths for ch in m if ord(ch) > 126})
    if raw:
        found.append("The mathematics contains raw symbols (" + " ".join(raw) + "); write them as "
                     "LaTeX commands such as \\land, \\to, \\le.")
    unknown = sorted({"\\" + c for m in maths for c in _LATEX_COMMAND_RE.findall(m)
                      if c not in LATEX_COMMANDS})
    if unknown:
        found.append("Unknown LaTeX command (" + ", ".join(unknown) + "); it will not display. Use "
                     "standard commands such as \\in, \\circ, \\le.")
    for function in sorted({m.group(1) for formula in maths for m in _FUNCTION_POWER_RE.finditer(formula)}):
        if _power_readings(sh, function) == (True, True):
            # With only `cos x ^ 2` in the part the formula is put right by code (`_function_powers`).
            found.append(f"A formula has \\{function} of something followed by a power with no brackets, "
                         f"which displays as \\{function} of the power. Lean's `{_POWER_FUNCTIONS[function][0]} "
                         f"x ^ 2` is the square of the value, $(\\{function} x)^2$; `{_POWER_FUNCTIONS[function][0]} "
                         f"(x ^ 2)` is $\\{function}(x^2)$. Write the one the line has, with brackets.")
    if any(re.search(r"\\not\s*\\not(?![A-Za-z])", m) for m in maths):
        found.append("A formula has \\not twice in a row, which displays a garbled sign and not "
                     "the relation of the line. Write the relation the line has: \\equiv for a "
                     "congruence, \\ne for an inequality.")
    # Last, as it says the least about what is wrong; and not again of a formula with a number of its own.
    return found + (_not_in_the_record(sh, lines, text) if not invented else []) + _leans_functions(audience, text)


def rule_findings(sh: Sheet, audience: str, items: list[dict]) -> list[dict]:
    """Every problem fixed rules find in a whole answer: {"item": number from 1, or 0 for
    the answer as a whole, "problem"}. The steps that fixed code speaks for need no item."""
    findings = [{"item": i, "problem": p} for i, item in enumerate(items, 1)
                for p in sentence_problems(sh, audience, item)]
    reached = 0  # the last line any earlier item restated
    for i, item in enumerate(items, 1):
        if item["lines"]:
            if item["lines"][0] < reached:
                findings.append({"item": i, "problem": (
                    f"Out of order: it goes back to line {item['lines'][0]} after line {reached} "
                    "was restated. Keep the items in the order of the lines.")})
            reached = max(reached, item["lines"][-1])
    restated = {n for item in items for n in item["lines"]}
    wanted = [n for n in sh.step_lines() if not _said_by_rule(sh, n, audience)]
    missed = [n for n in wanted if n not in restated]
    if items and missed:
        findings.append({"item": 0, "problem": "No item restates " + "; ".join(
            f"line {n} [step: {sh.lines[n - 1]['lean']}]" for n in missed)})
    if not items and wanted:
        findings.append({"item": 0, "problem": "The explanation is empty."})
    return sorted(findings, key=lambda f: f["item"] or len(items) + 1)


# ---------------------------------------------------------------------------
# One sub-proof, one reader
# ---------------------------------------------------------------------------

# LaTeX a model writes inside quoted Lean code, where the page shows it letter for letter.
_CODE_SYMBOLS = {
    "le": "≤", "leq": "≤", "ge": "≥", "geq": "≥", "ne": "≠", "neq": "≠", "lt": "<", "gt": ">",
    "langle": "⟨", "rangle": "⟩", "leftarrow": "←", "gets": "←", "rightarrow": "→", "to": "→",
    "mapsto": "↦", "leftrightarrow": "↔", "iff": "↔", "land": "∧", "wedge": "∧", "lor": "∨",
    "vee": "∨", "lnot": "¬", "neg": "¬", "forall": "∀", "exists": "∃", "in": "∈", "notin": "∉",
    "subseteq": "⊆", "subset": "⊂", "cap": "∩", "cup": "∪", "emptyset": "∅", "varnothing": "∅",
    "mid": "∣", "cdot": "*", "times": "*", "circ": "∘", "sum": "∑", "prod": "∏", "uparrow": "↑",
    "lambda": "λ", "equiv": "≡", "infty": "∞", "top": "⊤", "bot": "⊥", "vdash": "⊢",
    "simeq": "≃", "hookrightarrow": "↪", "lfloor": "⌊", "rfloor": "⌋", "lceil": "⌈", "rceil": "⌉",
    "sqcup": "⊔", "sqcap": "⊓", "alpha": "α", "beta": "β", "gamma": "γ", "delta": "δ",
    "epsilon": "ε", "varepsilon": "ε", "theta": "θ", "mu": "μ", "nu": "ν", "pi": "π", "rho": "ρ",
    "sigma": "σ", "tau": "τ", "phi": "φ", "varphi": "φ", "psi": "ψ", "omega": "ω",
}
_CODE_SETS = {"N": "ℕ", "Z": "ℤ", "Q": "ℚ", "R": "ℝ", "C": "ℂ", "P": "ℙ"}


def _plain_code(code: str) -> str:
    """Quoted Lean code with the LaTeX a model slipped into it turned back into Lean's symbols."""
    if "\\" not in code:
        return code
    code = re.sub(r"\\(?=[^\x00-\x7f])", "", code)  # `\𝕜`: a backslash before one of Lean's own symbols
    code = re.sub(r"\\mathbb\{([NZQRCP])\}", lambda m: _CODE_SETS[m.group(1)], code)
    code = code.replace("\\{", "{").replace("\\}", "}")  # Lean's own braces, escaped as for LaTeX
    code = re.sub(r"\\(?:text|mathrm|operatorname)\{([^{}]*)\}", r"\1", code)
    code = re.sub(r"\\([A-Za-z]+) ?", lambda m: _CODE_SYMBOLS[m.group(1)] + " " if m.group(1) in _CODE_SYMBOLS
                  else m.group(0), code)
    return re.sub(r"\s+([⟩,)\]])", r"\1", re.sub(r"([⟨(\[])\s+", r"\1", code)).strip()


_PMOD_BOUNDARY = {"\\le", "\\leq", "\\ge", "\\geq", "\\ne", "\\neq", "\\lt", "\\gt", "\\leftrightarrow",
                  "\\iff", "\\to", "\\implies", "\\rightarrow", "\\Rightarrow", "\\land", "\\lor", "\\mid",
                  "=", "<", ">", ","}


def _remainders(math: str) -> str:
    """`n \\pmod 3` displays as "n (mod 3)", the notation for a congruence. Where no
    \\equiv stands before it in the same relation it is Lean's remainder `n % 3`, so
    write it with \\bmod, which displays as "n mod 3"."""
    def is_congruence(prefix: str) -> bool:
        depth = 0
        for token in reversed(re.findall(r"\\[A-Za-z]+|[{}()=<>,]", prefix)):
            if token in "})":
                depth += 1
            elif token in "{(":
                if depth == 0:
                    return False  # the remainder sits inside this group, e.g. an exponent
                depth -= 1
            elif depth == 0 and token == "\\equiv":
                return True
            elif depth == 0 and token in _PMOD_BOUNDARY:
                return False
        return False

    out, last = [], 0
    for m in re.finditer(r"\\pmod(?![A-Za-z])", math):
        out.append(math[last:m.start()])
        out.append("\\pmod" if is_congruence(math[:m.start()]) else "\\bmod")
        last = m.end()
    return "".join(out) + math[last:]


def _exponents(math: str) -> str:
    """`a ^ (b + c)` raises `a` to the bracket "(" alone when displayed. Put the whole
    bracketed exponent in braces."""
    out, at = [], 0
    while (found := re.search(r"\^\s*\(", math[at:])):
        start = at + found.end() - 1  # the opening bracket
        depth, end = 0, -1
        for i in range(start, len(math)):
            depth += (math[i] == "(") - (math[i] == ")")
            if depth == 0:
                end = i
                break
        # Never closed, or Lean's `(c % b).gcd b`, where the exponent goes on: leave the rest alone.
        if end < 0 or re.match(r"\.[A-Za-z\\]", math[end + 1:]):
            break
        out.append(math[at:at + found.start()] + "^{" + math[start:end + 1] + "}")
        at = end + 1
    return "".join(out) + math[at:]


def _drop_step_labels(text: str) -> str:
    """Remove the sheet's own labels where a model copies them into a sentence:
    "(inside the step of line 2)" and "[step: rw [h]]" (brackets may nest)."""
    text = re.sub(r"\(inside the step of line \d+\)\s*", "", text, flags=re.I)
    while (at := text.find("[step:")) >= 0:
        depth, end = 0, at
        for end in range(at, len(text)):
            depth += (text[end] == "[") - (text[end] == "]")
            if depth == 0:
                break
        if depth:  # never closed: leave the rest alone
            break
        text = text[:at] + text[end + 1:].lstrip()
    return text


_UPRIGHT = r"\\(?:text|mathrm|operatorname)"
_NAMES = r"[A-Za-z]\w*'*(?:\s*,\s*[A-Za-z]\w*'*)*"
_COLON = r"(?::|" + _UPRIGHT + r"\{\s*:\s*\})"
_NOT_A_MAP = r"(?!\s*(?:\\to|\\rightarrow|\\hookrightarrow|\\times|\\mapsto|\^|\[|\())"
# (2 : ℚ), (n : ℝ): a number or a variable read as a rational, real or complex number.
_READ_AS_RE = re.compile(r"\(\s*(-?\d+(?:\.\d+)?|[A-Za-z]\w*'*)\s*" + _COLON + r"\s*\\mathbb\{[QRC]\}\s*\)")
# \forall (n : ℕ), \exists k : ℕ: after a quantifier the colon says what the variable ranges over.
_SET = r"(\\mathbb\{[NZQRC]\}|\\(?:alpha|beta|gamma|iota|kappa)(?![A-Za-z]))"
_BINDER_RE = re.compile(r"(\\(?:forall|exists)\s*)\(\s*(" + _NAMES + r")\s*" + _COLON + r"\s*" + _SET + r"\s*\)")
_TYPED_RE = re.compile(r"(?<![\w\\(])(" + _NAMES + r")\s*" + _COLON + r"\s*" + _SET + _NOT_A_MAP)
_RANGE_RE = re.compile(r"([A-Za-z]\w*)\s*(?:\\in|\\text\{\s*in\s*\})\s*(?:" + _UPRIGHT + r"\{(?:Finset\.)?range\s*\}\s*(.+)|"
                       + _UPRIGHT + r"\{(?:Finset\.)?range\s+(\w+)\s*\})\s*")
_CAST_RE = re.compile(r"\\uparrow\s*(?=(\(|[A-Za-z0-9\\]))")
_ROUNDS_RE = re.compile(r"/|-|\\bmod|\\%|\\frac|\\div|\\sqrt|\\lfloor")
# A set that a model writes as a formula and not between dollar signs, where its backslashes would show: \{p, q, a \cdot x\}.
_SET_OUTSIDE_RE = re.compile(r"(\$[^$]*\$|`[^`]*`)|\\\{(?:[^$`{}\\]|\\[A-Za-z,;!]+|\{[^$`{}]*\})*\\\}")


def _closing(text: str, start: int, opening: str, closing: str) -> int:
    """Where the bracket opened at `start` closes; -1 if it never does."""
    depth = 0
    for i in range(start, len(text)):
        depth += (text[i] == opening) - (text[i] == closing)
        if depth == 0:
            return i
    return -1


def _ordinary_notation(math: str, casts: bool) -> str:
    """Lean's way of writing things, where there is an ordinary way that says exactly the
    same, for a reader who does not know Lean. Doing it twice changes nothing. `casts`:
    also leave out the arrow of a cast, ↑n."""
    math = _BINDER_RE.sub(r"\1\2 \\in \3", math)
    math = _READ_AS_RE.sub(r"\1", math)
    math = _TYPED_RE.sub(r"\1 \\in \2", math)

    # \sum_{i \in \text{range } n}: Lean's `range n` is 0, 1, ..., n - 1.
    out, at = [], 0
    while (start := math.find("_{", at)) >= 0:
        end = _closing(math, start + 1, "{", "}")
        if end < 0:
            break
        ranged = _RANGE_RE.fullmatch(math[start + 2:end].strip())
        bound = (ranged.group(2) or ranged.group(3) or "").strip() if ranged else ""
        if bound.startswith("(") and _closing(bound, 0, "(", ")") == len(bound) - 1:
            bound = bound[1:-1].strip()
        if bound and re.fullmatch(r"(?:[\w'\s+().^]|\\cdot)+", bound):  # a number, not a set built on
            out.append(math[at:start] + f"_{{{ranged.group(1)} < {bound}}}")
        else:
            out.append(math[at:end + 1])
        at = end + 1
    math = "".join(out) + math[at:]
    if not casts:
        return math

    # ↑n is n itself, read as another kind of number. The arrow stays only where what it is
    # applied to rounds or truncates (↑(a / b), ↑(a - b)): there it says the rounding came first.
    out, at = [], 0
    for m in _CAST_RE.finditer(math):
        keep = False
        if m.group(1) == "(":
            end = _closing(math, m.end(), "(", ")")
            keep = end < 0 or bool(_ROUNDS_RE.search(math[m.end():end + 1]))
        out.append(math[at:m.start()] + (math[m.start():m.end()] if keep else ""))
        at = m.end()
    return "".join(out) + math[at:]


def _sets_in_maths(text: str) -> str:
    return _SET_OUTSIDE_RE.sub(lambda m: m[0] if m[1] else f"${m[0]}$", text) if text.count("$") % 2 == 0 else text


def _fix_latex(text: str, audience: str | None = None, casts: bool = False) -> str:
    """Undo a JSON accident: a model that writes "\\text" or "\\frac" with a single
    backslash has it read as a tab or form feed followed by "ext" or "rac"."""
    for char, letter in (("\t", "t"), ("\b", "b"), ("\f", "f"), ("\r", "r")):
        text = text.replace(char, "\\" + letter)
    text = _sets_in_maths(text)
    # The same for "\\nu", "\\neq" and friends, which turn into a line break inside maths.
    text = _MATH_RE.sub(lambda m: re.sub(r"\n(?=[a-z])", r"\\n", m.group(0)), text)
    # The opposite accident: one backslash too many ("\\\\text"), a line break to LaTeX.
    text = _MATH_RE.sub(lambda m: re.sub(r"(?:\\){2,}(?=[A-Za-z])", r"\\", m.group(0)), text)
    text = _MATH_RE.sub(lambda m: re.sub(r"\\text\{\s*(\\[A-Za-z]+)\s*\}", r" \1 ", m.group(0)), text)
    text = _MATH_RE.sub(lambda m: _remainders(m.group(0)), text)
    # "\text{in}" for membership displays as the letters "in" run into their neighbours.
    text = _MATH_RE.sub(lambda m: re.sub(r"\\text\{in ?\}", r"\\in ", m.group(0)), text)
    # "\text{equiv}" for a congruence displays as the word, not the sign.
    text = _MATH_RE.sub(lambda m: re.sub(r"\\text\{\s*\\?equiv\s*\}", r" \\equiv ", m.group(0)), text)
    text = _MATH_RE.sub(lambda m: _exponents(m.group(0)), text)
    # Lean's `n % 3`, carried over as "n \% 3": write it as a remainder.
    text = _MATH_RE.sub(lambda m: re.sub(r"\\%(?=\s*[\w(\\])", r"\\bmod", m.group(0)), text)
    if audience and audience != "lean_learner":
        # Lean's `2 * m` for a product, where this reader expects a dot.
        text = _MATH_RE.sub(lambda m: re.sub(r"(?<=[\w)}\]'|]) ?\* ?(?=[\w(\\|])", r" \\cdot ", m.group(0)), text)
        text = _MATH_RE.sub(lambda m: _ordinary_notation(m.group(0), casts), text)
    # Step ids belong in "lines"; a model sometimes echoes them, or the sheet's labels, into the prose.
    text = re.sub(r"\s*[\[(]t\d+(?:\.\d+)*[\])]", "", text)
    text = _drop_step_labels(text)
    text = re.sub(r"`([^`\n]+)`", lambda m: "`" + _plain_code(m.group(1)) + "`", text)
    return " ".join(text.split())


def _clean(answer: dict, sh: Sheet, audience: str | None = None) -> dict:
    items = []
    for item in answer.get("items", []):
        lines = sorted({n for n in item.get("lines", [])
                        if isinstance(n, int) and 1 <= n <= len(sh.lines)})
        text = _settled(str(item.get("text", "")), sh, lines, audience)
        if text:
            items.append({"lines": lines, "text": text})
    return {"items": items}  # (it is asked for a title too, and none is taken from it: see `_title`)


def _review_request(sh: Sheet, item: dict) -> str:
    """What a checker of one sentence is shown: nothing but the sentence, the lines it restates,
    the goal the part opens with, and the lemmas the lines name."""
    context = ""
    known = sh.known(item["lines"])
    if known:
        context = f"WHAT IS KNOWN WHERE THESE LINES START (from Lean's record):\n  {known}\n\n"
    elif 1 not in item["lines"] and not sh.lines[0]["lean"]:
        context =f"FOR CONTEXT ONLY, what this part of the proof starts from:\n  {sh.shown[0]}\n\n"
    came = sh.origins(item["lines"])
    if came:
        context += "WHERE THE LABELLED GOALS COME FROM (from Lean's record):\n" + "\n".join(
            "  " + note for note in came) + "\n\n"
    named = {name: s for name, s in sh.lemmas.items()
             if any(name in sh.nodes[sh.lines[n - 1]["steps"][0]].lemmas for n in item["lines"])}
    if named:
        context += "LEMMA STATEMENTS:\n" + "\n".join(f"  {n} : {s}" for n, s in named.items()) + "\n\n"
    terms = _terms_used("\n".join([known, *sh.quote(item["lines"]).split("\n"), *named.values()])
                        + ("\nMatrix" if "Matrix" in sh.text else ""))
    if re.search(r"[≫⋙]", known + sh.quote(item["lines"])):
        terms.append(compose.NOTE)
    if terms:
        context += "WHAT SOME WORDS MEAN (Mathlib's definitions):\n" + "\n".join("  " + t for t in terms) + "\n\n"
    return REVIEW_TASK.format(context=context, lines=sh.quote(item["lines"]), text=item["text"])


def review_sentence(backend, sh: Sheet, item: dict) -> str:
    """Ask the model whether one sentence says only what its lines say. Returns the
    problem it reports, or "" if it finds none."""
    reply = backend.complete(REVIEW_SYSTEM, "", [{"role": "user", "content": _review_request(sh, item)}], REVIEW_SCHEMA)
    if reply.get("verdict") != "not_supported":
        return ""
    nowhere = [c.get("claim", "") for c in reply.get("claims") or [] if isinstance(c, dict) and c.get("found") == "nowhere"]
    said = reply.get("problem") or (f"The lines do not say this: {nowhere[0]}" if nowhere else "")
    return _fix_latex(str(said)) or "not supported by its lines"


def careful_doubt(backend, sh: Sheet, item: dict) -> str:
    """What the model, given time to reason, finds different between a sentence and its lines,
    or "". `backend` has its reasoning switched on: without it this turns down too much."""
    request = _review_request(sh, item).replace(
        "THE LINES THE SENTENCE RESTATES:", "THE RECORD:").replace("THE SENTENCE:", "SENTENCE:")
    reply = backend.complete(CAREFUL_SYSTEM, "", [{"role": "user", "content": request}], CAREFUL_SCHEMA)
    if reply.get("same") is not False:
        return ""
    said = " ".join(str(d) for d in reply.get("differences") or [])
    return _fix_latex(said) or "It does not say the same as its lines."


def _step_in_words(sh: Sheet, number: int) -> str:
    """What fixed code says of the step on line `number` in ordinary words, or "" (see `steps`)."""
    if number not in sh.words:
        line = sh.lines[number - 1]
        sh.words[number] = step_sentence(sh.plain(line["text"]), sh.plain(line["lean"]), sh.stated, sh.around, sh.things,
                                         sh.kinds, sh.over, _names_here(sh, number))
    return sh.words[number]


def _exact_item(sh: Sheet, number: int, audience: str) -> dict:
    """Line `number` of the Exact reading, standing in for a sentence. A reader who does not know
    Lean is shown it in words ("said"), wherever fixed code has words for it."""
    line = sh.lines[number - 1]
    said = "" if audience == "lean_learner" else _step_in_words(sh, number)
    return {"text": line["text"], "lean": line["lean"], "steps": line["steps"],
            "lines": [number - 1], "exact": True, **({"said": said} if said else {})}


def _states_a_goal(sh: Sheet, number: int) -> bool:
    """Whether line `number` says what is given and what is to be proved, not what a step does."""
    return not sh.lines[number - 1]["lean"]


def _said_by_rule(sh: Sheet, number: int, audience: str) -> bool:
    """Whether fixed code speaks for line `number`, whatever a model says of it. It does so for what is given and what
    is to be proved: where a goal is stated and, for a reader who does not know Lean, where a step brings in something
    new, makes an assumption or splits the proof, if it has words for all of that step. Of 527 judged sentences of the
    model that told such a step 79 were wrong (15%), of 1,813 others 170 (9%)."""
    if _states_a_goal(sh, number):
        return True
    if audience == "lean_learner" or not states_anew(sh.lines[number - 1]["text"]):
        return False
    said = _step_in_words(sh, number)
    return bool(said) and "`" not in said


def _stand_in(sh: Sheet, number: int, audience: str) -> dict:
    """What the reader is shown for a line that no sentence of the model speaks for. What is given and to be
    proved is put into words by fixed code (see `openings`, `steps`); any other line is shown as it is."""
    if not _said_by_rule(sh, number, audience):
        return _exact_item(sh, number, audience)
    said = _step_in_words(sh, number) if not _states_a_goal(sh, number) else openings.sentence(
        sh.shown[number - 1], audience, sh.stated, sh.around, sh.things, sh.kinds, sh.over, _names_here(sh, number))
    return {"text": said, "steps": sh.lines[number - 1]["steps"], "lines": [number - 1], "fixed": True}


def _about_steps(sh: Sheet, items: list[dict], audience: str) -> list[dict]:
    """The model's sentences without those that say only what fixed code says anyway (`_said_by_rule`).
    `items` have their lines numbered from 1."""
    return [item for item in items if not item["lines"] or not all(_said_by_rule(sh, n, audience) for n in item["lines"])]


def _left_to_the_model(sh: Sheet, lines: list[int], audience: str) -> list[list[int]]:
    """The lines of one sentence, whole if fixed code speaks for no step among them. Otherwise the steps that are left,
    a list for each run of them: what stands between two runs is said by fixed code, at its own place."""
    if not any(_said_by_rule(sh, n, audience) for n in lines if not _states_a_goal(sh, n)):
        return [lines]
    runs: list[list[int]] = []
    for n in lines:
        if not _said_by_rule(sh, n, audience):
            if runs and runs[-1][-1] == n - 1:
                runs[-1].append(n)
            else:
                runs.append([n])
    return runs


def _title(thm: Theorem, part: Node, consts: dict, sh: Sheet | None = None) -> str:
    """What stands above a part in the readings, said by fixed code: what the part proves. The titles a model gave were
    often about something else: the whole theorem, or a word that a name in Lean reminded it of. "": the page has "Proof"."""
    if part is thm.root:
        return ""
    sh = sh or sheet(thm, part, consts)
    if thm.roles is None:
        thm.roles = principles.roles(thm)
    kind, code = part.proves()
    start = next((i for i, line in enumerate(sh.lines) if line["lean"]), len(sh.lines))
    arithmetic, elsewhere = meant_in(code, part.traps)
    return openings.title(kind, sh.plain(code), thm.roles.get(part.id, ""), sh.stated, sh.around, sh.things, sh.kinds, sh.over,
                          _names_here(sh, 1) if sh.lines else None, line=" ".join(sh.shown[:start]),
                          meant=(arithmetic, [(sh.plain(relation), sh.plain(of)) for relation, of in elsewhere]))


def _spoken_for(sh: Sheet, items: list[dict]) -> set[int]:
    """The lines, from 0, that the model's sentences say enough about. What a part starts from is
    said by fixed code even where a sentence about its first step touches on it."""
    opening = next((n for n, line in enumerate(sh.lines) if line["lean"]), len(sh.lines))
    return {n for item in items for n in item["lines"] if n >= opening}


def _place(sh: Sheet, item: dict) -> tuple[int, bool]:
    """Where a sentence stands in its part: at its first step. One that touches on a goal and then tells the step comes after
    what fixed code says of that goal, or "to prove: …" would follow on a claim that has changed already."""
    steps = [n for n in item["lines"] if sh.lines[n]["lean"]]
    return (steps or item["lines"] or [len(sh.lines)])[0], not item.get("fixed")


def explain_subproof(backend, thm: Theorem, sub: Node, audience: str, consts: dict,
                     should_stop=lambda: False) -> tuple[dict, list[dict]]:
    """Returns (answer, findings) for one sub-proof and one reader.

    The answer's items are, in the order of the lines, either a sentence that passed
    every check ({"text", "steps", "lines"}), or what fixed code says of a goal and of a step
    that makes a new one ({..., "fixed": True}), or a line of the Exact reading shown in place of a sentence that
    did not pass ({..., "exact": True}). The findings say why, for each of the last."""
    sh = sheet(thm, sub, consts)
    system = system_prompt(audience)
    # The model is still asked to tell the whole part, openings and all: its other sentences were
    # measured so, and refer back to them. Only what it says of the steps is used.
    said = lambda reply: {**(a := _clean(reply, sh, audience)), "items": _about_steps(sh, a["items"], audience)}
    turns = [{"role": "user", "content": EXPLAIN_TASK.format(id=sub.id, last=len(sh.lines))}]

    # An answer the model fails to give (cut off, or not what was asked for) costs only
    # the sentences that depended on it: those lines are shown exactly instead. One bad
    # answer must not lose the reading of the whole proof.
    unusable = ""
    try:
        answer = said(backend.complete(system, sh.text, turns, ANSWER_SCHEMA))
    except AnswerError as e:
        answer, unusable = {"items": []}, f"The model gave no usable answer for this part ({e})."
    problems = rule_findings(sh, audience, answer["items"]) if not unusable else []
    if problems:
        # One chance to repair, as a whole, what the rule checks caught.
        described = "\n".join(
            f"- {'Item ' + str(p['item']) + ': ' if p['item'] else ''}{p['problem']}" for p in problems)
        try:
            repaired = said(backend.complete(system, sh.text, turns + [
                {"role": "assistant", "content": json.dumps(answer, ensure_ascii=False)},
                {"role": "user", "content": REPAIR_TASK.format(problems=described)},
            ], ANSWER_SCHEMA))
        except AnswerError:
            repaired = None
        if repaired and len(rule_findings(sh, audience, repaired["items"])) <= len(problems):
            answer = repaired

    def check(item: dict) -> tuple[str, str]:
        """(problem, who found it) for one sentence; ("", "") if it passes."""
        by_rule = sentence_problems(sh, audience, item)
        if by_rule:
            return " ".join(by_rule), "rule"
        try:
            # A second model may be set to do the checking (see backends.WithChecker).
            doubt = review_sentence(getattr(backend, "checker", backend), sh, item)
        except AnswerError as e:
            return f"This sentence could not be checked ({e}).", "rule"
        return (doubt, "model") if doubt else ("", "")

    # A sentence for more lines than the rules allow (a `rw` with a dozen rules, told in one
    # breath) cannot be put right by writing that one sentence again. It is asked for in
    # pieces instead, each checked like any other sentence, so that only the pieces that
    # fail are shown as exact lines and not the whole dozen. A sentence that also tells a step which
    # fixed code speaks for is asked for again without that step.
    pieces: list[dict] = []
    for item in answer["items"]:
        runs = _left_to_the_model(sh, item["lines"], audience)
        if runs == [item["lines"]] and len(item["lines"]) <= MAX_LINES_PER_ITEM:
            pieces.append(item)
            continue
        why = (f"It restated {len(item['lines'])} lines at once. " if runs == [item["lines"]] else
               "It also restated a step that is told elsewhere on the page. ") + (
            "Write one or two sentences for these lines only, so that each step is said clearly.")
        for run in runs:
            size = LINES_PER_PIECE if len(run) > MAX_LINES_PER_ITEM else len(run)
            pieces += [dict(item, lines=run[i:i + size], why=why) for i in range(0, len(run), size)]

    kept: list[dict] = []  # sentences and exact lines alike
    failed: list[tuple[int, str, str]] = []  # (line, problem, source) of each replacement
    for item in pieces:
        if should_stop():
            raise Cancelled("stopped")
        if item.get("why"):
            problem, source = item["why"], "rule"
        else:
            problem, source = check(item)
        if problem and item["lines"]:
            # One rewrite of just this sentence, told what was wrong with it.
            try:
                reply = backend.complete(
                    "\n".join([BASE, READERS[audience], "", REWRITE_FORMAT]), sh.text,
                    [{"role": "user", "content": REWRITE_TASK.format(
                        lines=sh.quote(item["lines"]), text=item["text"], problem=problem)}], REWRITE_SCHEMA)
            except AnswerError:
                reply = {}
            again = {"lines": item["lines"],
                     "text": _settled(str(reply.get("text", "")), sh, item["lines"], audience)}
            if again["text"] and not check(again)[0]:
                item, problem = again, ""
        if not problem:
            steps = list(dict.fromkeys(s for n in item["lines"] for s in sh.lines[n - 1]["steps"]))
            kept.append({"text": item["text"], "steps": steps, "lines": [n - 1 for n in item["lines"]]})
        else:
            # Fail closed: show what Lean's goals say instead of a sentence in doubt.
            failed += [(n, problem, source) for n in item["lines"]]

    # Every line reaches the reader, in a sentence or as it stands. That includes the
    # lines that state a goal: a part whose opening goal is missing uses facts the reader
    # was never given.
    covered = _spoken_for(sh, kept)
    items = sorted(kept + [_stand_in(sh, n, audience) for n in range(1, len(sh.lines) + 1) if n - 1 not in covered],
                   key=lambda item: _place(sh, item))
    findings = []
    for position, item in enumerate(items, 1):
        if item.get("exact"):
            why = next(((p, s) for n, p, s in failed if n == item["lines"][0] + 1), None)
            why = why or (unusable or "The model left this line out.", "rule")
            findings.append({"item": position, "problem": why[0], "source": why[1]})
    return {"title": _title(thm, sub, consts, sh), "items": items}, findings


class Cancelled(ExplainError, Stopped):
    pass


def wants_overview(thm: Theorem) -> bool:
    """Whether a proof is long enough for an overview to say anything its steps do not."""
    if thm.root is None or thm.pieces:
        return False  # of a term proof Lean records only the tactic blocks, not the route
    return thm.shape()["steps"] >= OVERVIEW_MIN_STEPS


def parts_of(thm: Theorem) -> list[str]:
    """What is written for one reader of `thm`, in order: the overview, then every part."""
    return ([OVERVIEW] if wants_overview(thm) else []) + [sub.id for sub in thm.subproofs()]


def _overview_hash(key: str, thm: Theorem, consts: dict) -> str:
    parts = [key, OVERVIEW_VERSION, OVERVIEW_BASE, OVERVIEW_FORMAT, OVERVIEW_TASK, REVIEW_SYSTEM, REVIEW_TASK,
             *READERS.values()]
    return _digest(parts, thm, [thm.root], consts)


def _forget_overview(over: dict, audience: str) -> None:
    """Take one reader's overview out of `over`, with all that was noted about it."""
    over.pop(audience, None)
    for notes in ("by", "dropped", "failed"):
        over.get(notes, {}).pop(audience, None)


def _take_overviews(entry: dict, audiences) -> dict:
    """Take the overviews of these readers out of `entry`, to be written anew. What is returned
    goes back with `_put_back` where that fails: an old summary is better than none."""
    over, taken = entry.get("overview") or {}, {}
    for audience in audiences:
        if isinstance(over.get(audience), list):
            taken[audience] = (over[audience], (over.get("by") or {}).get(audience),
                               (over.get("dropped") or {}).get(audience, 0))
        _forget_overview(over, audience)
    return taken


def _put_back(entry: dict, taken: dict) -> None:
    for audience, (sentences, by, dropped) in taken.items():
        over = entry.setdefault("overview", {})
        if not isinstance(over.get(audience), list):
            over[audience] = sentences
            over.setdefault("dropped", {})[audience] = dropped
            if by:
                over.setdefault("by", {})[audience] = by


def _overviews_by_others(entry: dict | None, thm: Theorem, consts: dict) -> dict:
    """The overviews in `entry` that a backend of their own wrote, if the proof and the
    instructions are still the same. They were paid for, and hold whatever model writes
    the steps."""
    over = (entry or {}).get("overview") or {}
    kept: dict = {}
    for audience, by in (over.get("by") or {}).items():
        if (wants_overview(thm) and isinstance(over.get(audience), list)
                and by.get("hash") == _overview_hash(by.get("key", ""), thm, consts)):
            kept[audience] = over[audience]
            kept.setdefault("by", {})[audience] = by
            kept.setdefault("dropped", {})[audience] = (over.get("dropped") or {}).get(audience, 0)
    return kept


def explain_overview(backend, thm: Theorem, audience: str, consts: dict,
                     should_stop=lambda: False) -> tuple[list[dict], int]:
    """The overview of a proof for one reader: (sentences, how many were dropped).

    Each sentence cites lines of the proof's Exact reading and is checked against them like
    any other, by the fixed rules and by the reviewing model, with one rewrite. A sentence
    that does not pass is left out: the step-by-step account below it says the same in full,
    so nothing is lost, and an overview may come out shorter than asked or empty."""
    sh = sheet(thm, thm.root, consts)
    system = "\n".join([OVERVIEW_BASE, READERS[audience], "", OVERVIEW_FORMAT])
    turns = [{"role": "user", "content": OVERVIEW_TASK.format(last=len(sh.lines))}]
    try:
        answer = _clean(backend.complete(system, sh.text, turns, OVERVIEW_SCHEMA), sh, audience)
    except AnswerError:
        return [], 0

    def check(item: dict) -> str:
        by_rule = sentence_problems(sh, audience, item, many=True)
        if by_rule:
            return " ".join(by_rule)
        try:
            return review_sentence(getattr(backend, "checker", backend), sh, item)
        except AnswerError as e:
            return f"This sentence could not be checked ({e})."

    kept, dropped = [], 0
    for item in answer["items"][:OVERVIEW_MAX_ITEMS]:
        if should_stop():
            raise Cancelled("stopped")
        problem = check(item)
        if problem and item["lines"]:
            try:
                reply = backend.complete(
                    "\n".join([OVERVIEW_BASE, READERS[audience], "", REWRITE_FORMAT]), sh.text,
                    [{"role": "user", "content": REWRITE_TASK.format(
                        lines=sh.quote(item["lines"]), text=item["text"], problem=problem)}], REWRITE_SCHEMA)
            except AnswerError:
                reply = {}
            again = {"lines": item["lines"],
                     "text": _settled(str(reply.get("text", "")), sh, item["lines"], audience)}
            if again["text"] and not check(again):
                item, problem = again, ""
        if problem:
            dropped += 1
            continue
        steps = list(dict.fromkeys(s for n in item["lines"] for s in sh.lines[n - 1]["steps"]))
        kept.append({"text": item["text"], "steps": steps, "lines": [n - 1 for n in item["lines"]]})
    return kept, dropped


def print_report(event: dict) -> None:
    """Default progress reporter: one line per event on stderr."""
    kind = event["type"]
    if kind == "theorem_start":
        line = f"  {event['name']}: explaining with {event['model']}"
    elif kind == "part":
        line = f"    [{event['subproof']}] {event['audience']}: {event['seconds']:.0f}s"
    elif kind == "overview_failed":
        line = f"    [overview] {event['audience']}: no summary, {event['error']}"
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


def missing_parts(entry: dict | None, thm: Theorem, audiences=AUDIENCES, which: str = "all") -> list[tuple[str, str]]:
    """The (part, reader) pairs of `thm` that `entry` has no reading for yet, in the order
    they are written: one reader at a time, so that the reading someone is waiting for is
    whole before the next is begun. `which`: "all" parts, only the "steps", or only the
    "overview"."""
    saved = (entry or {}).get("subproofs", {})
    over = (entry or {}).get("overview", {})
    anew = (entry or {}).get("anew", {})  # parts that have a reading which is to be replaced
    return [(part, audience) for audience in audiences for part in parts_of(thm)
            if which in ("all", "overview" if part == OVERVIEW else "steps")
            and (not isinstance((over if part == OVERVIEW else saved.get(part, {})).get(audience), list)
                 or part in anew.get(audience, ()))]


def _no_longer_anew(entry: dict, sub_id: str, audience: str) -> None:
    left = [part for part in entry.get("anew", {}).pop(audience, []) if part != sub_id]
    if left:
        entry["anew"][audience] = left
    elif not entry.get("anew"):
        entry.pop("anew", None)


def explain_theorem(backend, thm: Theorem, consts: dict, report=print_report,
                    should_stop=lambda: False, audiences=AUDIENCES, entry: dict | None = None,
                    checkpoint=lambda: None, summaries=None, which: str = "all") -> dict:
    """Write the readings of `thm` that `entry` lacks, for the readers in `audiences`, and
    return the entry. `checkpoint` is called after every part: a run that is stopped keeps
    what it wrote, and the next one goes on from there. `summaries` is another backend that
    writes and checks the overviews; if it cannot be used, the steps are written all the same
    and the overview stays missing, with the reason beside it."""
    entry = {} if entry is None else entry
    entry.setdefault("subproofs", {})
    entry.setdefault("findings", [])
    subs = {sub.id: sub for sub in thm.subproofs()}
    failed = {a: m for a, m in entry.pop("failed", {}).items() if a not in audiences}
    for sub_id, audience in missing_parts(entry, thm, audiences, which):
        if should_stop():
            raise Cancelled("stopped")
        started = time.monotonic()
        if sub_id == OVERVIEW:
            over = entry.setdefault("overview", {})
            try:
                if hasattr(summaries, "check_room"):
                    summaries.check_room()
                sentences, dropped = explain_overview(summaries or backend, thm, audience, consts, should_stop)
            except BackendError as e:
                if summaries is None:
                    raise
                over.setdefault("failed", {})[audience] = str(e)
                checkpoint()
                report({"type": "overview_failed", "theorem": thm.id, "audience": audience, "error": str(e)})
                continue
            _forget_overview(over, audience)
            if summaries is None:
                over["hash"] = _overview_hash(_key(backend), thm, consts)
            else:  # it stands on its own: another model for the steps does not make it out of date
                over.setdefault("by", {})[audience] = {
                    "key": _key(summaries), "name": summaries.name,
                    "hash": _overview_hash(_key(summaries), thm, consts)}
            over[audience] = sentences
            over.setdefault("dropped", {})[audience] = dropped
            checkpoint()
            report({"type": "part", "theorem": thm.id, "subproof": OVERVIEW, "audience": audience,
                    "seconds": time.monotonic() - started})
            continue
        try:
            answer, found = explain_subproof(backend, thm, subs[sub_id], audience, consts, should_stop)
        except AnswerError as e:
            # One part the model could not handle: the other parts are requests of their own.
            failed[audience] = str(e)
            entry["failed"] = failed
            _no_longer_anew(entry, sub_id, audience)  # an older reading is better than none
            checkpoint()
            continue
        part = entry["subproofs"].setdefault(sub_id, {"title": ""})
        if audience in part:
            entry["findings"] = [f for f in entry["findings"] if (f.get("subproof"), f.get("audience")) != (sub_id, audience)]
        _no_longer_anew(entry, sub_id, audience)
        part[audience] = answer["items"]
        part["title"] = answer["title"]
        entry["findings"] += [dict(f, subproof=sub_id, audience=audience) for f in found]
        checkpoint()
        report({"type": "part", "theorem": thm.id, "subproof": sub_id, "audience": audience,
                "seconds": time.monotonic() - started})
    if failed:
        entry["failed"] = failed
    return entry


def _key(backend) -> str:
    return getattr(backend, "cache_key", backend.name)


def _hash(key: str, thm: Theorem, consts: dict) -> str:
    """Changes whenever the proof, the model (`key`) or the prompts change."""
    parts = [key, PROMPT_VERSION, BASE, FORMAT, EXPLAIN_TASK, REPAIR_TASK, REWRITE_TASK, REWRITE_FORMAT,
             REVIEW_SYSTEM, REVIEW_TASK, *READERS.values()]
    return _digest(parts, thm, thm.subproofs(), consts)


def _digest(parts: list[str], thm: Theorem, subs: list[Node], consts: dict) -> str:
    """One number for these instructions and what the model is shown of these parts of a proof, which
    stay as they are for as long as the file is open."""
    told = "\n".join(parts)
    if (told, len(subs)) not in thm.brought:
        text = "\n".join([told, *(sheet(thm, sub, consts).text for sub in subs)])
        thm.brought[told, len(subs)] = hashlib.sha256(text.encode("utf-8")).hexdigest()
    return thm.brought[told, len(subs)]


def brought_up_to_date(entry: dict, thm: Theorem, consts: dict) -> dict:
    """A saved explanation whose proof has not changed, with what fixed code has since
    learned to do applied to it. No model is asked: a formula such as "\\cos x^2" is put
    right from the lines (`_function_powers`), and a line that no saved sentence covers
    is shown as it stands (earlier versions showed only the lines about steps). A sentence
    that a comparison with Lean's lines now shows to be wrong gives way to those lines, and
    what a model said of a goal, or of a step that makes a new one, gives way to what fixed code says of it.
    Doing it again changes nothing."""
    over = entry.get("overview")
    if over is not None and (not wants_overview(thm)
                             or over.get("hash") != _overview_hash(entry.get("key", ""), thm, consts)):
        # Not wanted for so short a proof, or written under other instructions.
        kept = _overviews_by_others(entry, thm, consts)
        if wants_overview(thm) and over.get("failed"):
            kept["failed"] = over["failed"]
        if kept:
            entry["overview"] = kept
        else:
            del entry["overview"]
    elif over is not None:
        for audience in set(over.get("by") or {}) - set(_overviews_by_others(entry, thm, consts)):
            _forget_overview(over, audience)
        for item in (item for audience in AUDIENCES if isinstance(over.get(audience), list) for item in over[audience]):
            item["text"] = _sets_in_maths(item["text"])
    for sub in thm.subproofs():
        saved = entry["subproofs"].get(sub.id)
        if not saved:
            continue
        sh = None
        for audience in AUDIENCES:
            items = saved.get(audience)
            if not isinstance(items, list):
                continue
            # The page is made anew after every part that is written, and all the others are as they were.
            others, found = _findings_of(entry, sub.id, audience)
            before = json.dumps([items, found])
            was, became = thm.brought.get((sub.id, audience), ("", ""))
            if was == before:
                saved[audience], found = json.loads(became)
                entry["findings"] = others + found
                continue
            sh = sh or sheet(thm, sub, consts)
            refused = {}  # line, from 0: what a rule of today has against the sentence for it
            passed = []
            for item in items:
                lines = [n + 1 for n in item["lines"]]
                if item.get("fixed") or lines and all(_said_by_rule(sh, n, audience) for n in lines):
                    continue  # said anew by `_give_way`
                if _left_to_the_model(sh, lines, audience) != [lines]:
                    refused.update({n: "The model's sentence for this step also told another one, which is now said by "
                                       "fixed rules." for n in item["lines"]})
                    continue
                if item.get("exact") and lines:  # what it says in words is made anew, like all that fixed code says
                    item.pop("said", None)
                    item.update(_exact_item(sh, lines[0], audience))
                elif not item.get("exact"):
                    text = _settled(item["text"].split(_ALSO)[0], sh, lines, audience)
                    wrong = (_against_the_record(sh, lines, text) + _not_in_the_record(sh, lines, text)
                             + _leans_functions(audience, text))
                    item["text"] = text
                    if wrong and lines:
                        refused.update({n: " ".join(wrong) for n in item["lines"]})
                        continue
                passed.append(item)
            _give_way(entry, sub.id, audience, sh, passed, refused, "rule")
            others, found = _findings_of(entry, sub.id, audience)
            entry["findings"] = others + found
            thm.brought[sub.id, audience] = before, json.dumps([saved[audience], found])
        if sub.id not in thm.titles:
            thm.titles[sub.id] = _title(thm, sub, consts, sh)
        saved["title"] = thm.titles[sub.id]
    return entry


def _findings_of(entry: dict, sub_id: str, audience: str) -> tuple[list[dict], list[dict]]:
    """The findings about all else, and those about one reading of one part."""
    split = ([], [])
    for finding in entry["findings"]:
        split[(finding.get("subproof"), finding.get("audience")) == (sub_id, audience)].append(finding)
    return split


def _give_way(entry: dict, sub_id: str, audience: str, sh: Sheet, passed: list[dict],
              refused: dict[int, str], source: str) -> None:
    """Keep only the sentences in `passed` of one saved reading of one part, and have fixed code
    speak for every line that none of them covers (`_stand_in`). `refused`: what `source` has against a sentence that
    went, by the numbers (from 0) of its lines."""
    was = entry["subproofs"][sub_id][audience]
    covered = _spoken_for(sh, [item for item in passed if not item.get("fixed")])  # from 0, as the page stores them
    covered |= {n for item in passed if item.get("fixed") for n in item["lines"]}
    missing = [n for n in range(len(sh.lines)) if n not in covered]
    if not missing and len(passed) == len(was):
        return
    now = passed + [_stand_in(sh, n + 1, audience) for n in missing]
    placed = sorted(now, key=lambda item: _place(sh, item))
    moved = {id(item): position for position, item in enumerate(placed, 1)}
    kept = []
    for finding in entry["findings"]:
        if finding.get("subproof") == sub_id and finding.get("audience") == audience and 1 <= finding["item"] <= len(was):
            if id(was[finding["item"] - 1]) not in moved:
                continue  # about a sentence that is gone
            finding["item"] = moved[id(was[finding["item"] - 1])]
        kept.append(finding)
    entry["findings"] = kept + [
        {"item": position, "problem": refused[item["lines"][0]], "source": source,
         "subproof": sub_id, "audience": audience}
        for position, item in enumerate(placed, 1)
        if item.get("exact") and item["lines"][0] in refused and item["lines"][0] in missing]
    entry["subproofs"][sub_id][audience] = placed


def careful_left(entry: dict | None, audience: str) -> int:
    """How many sentences of one reading of a proof the careful check has not looked at."""
    return sum(1 for part in ((entry or {}).get("subproofs") or {}).values() for item in part.get(audience) or []
               if not item.get("exact") and not item.get("fixed") and not item.get("careful"))


def careful_check(doc: Document, out_path: Path, backend, tid: str, audience: str,
                  report=lambda event: None, should_stop=lambda: False) -> None:
    """Have the model reason about every sentence of one saved reading of one proof, one at a
    time. A sentence it turns down gives way to Lean's exact lines; the others are marked as
    looked at ("passed", or "no answer"), so that a check that is stopped is gone on with, not
    begun again. Saved after every sentence: Stopped is raised with all of that kept."""
    backend.should_stop = should_stop
    result = valid_cached(doc, out_path)
    entry, thm = result["theorems"].get(tid), doc.theorem(tid)
    if entry is None:
        raise ExplainError("This proof has no reading to check yet.")
    whole = saved_readings(out_path)[0]
    whole["theorems"][tid] = entry
    for sub in thm.subproofs():
        if audience not in (entry["subproofs"].get(sub.id) or {}):
            continue
        sh = sheet(thm, sub, doc.consts)
        for item in list(entry["subproofs"][sub.id][audience]):
            if item.get("exact") or item.get("fixed") or item.get("careful"):
                continue
            if should_stop():
                raise Cancelled("stopped")
            started, doubt = time.monotonic(), ""
            try:
                doubt = careful_doubt(backend, sh, {"lines": [n + 1 for n in item["lines"]], "text": item["text"]})
                item["careful"] = "passed"
            except AnswerError:
                item["careful"] = "no answer"
            if doubt:
                now = entry["subproofs"][sub.id][audience]
                _give_way(entry, sub.id, audience, sh, [other for other in now if other is not item],
                          {n: doubt for n in item["lines"]}, "careful")
            safely.write_text(out_path, json.dumps(whole, ensure_ascii=False, indent=1))
            report({"type": "careful", "turned_down": bool(doubt), "answered": item["careful"] == "passed",
                    "seconds": time.monotonic() - started})


def saved_readings(out_path: Path) -> tuple[dict, Path | None]:
    """The saved explanations, whatever proofs they belong to: empty if there are none, or if the
    file is damaged. It is then kept under another name, which is returned beside them."""
    def right(data) -> bool:
        return isinstance(data, dict) and all(isinstance(data.get(k, {}), dict) for k in ("theorems", "failed"))
    data, aside = safely.read_json(out_path, right)
    return {"theorems": {}, "failed": {}, **(data or {})}, aside


def valid_cached(doc: Document, out_path: Path) -> dict:
    """The saved explanations that still belong to the current proofs, in the shape
    of the saved file. An explanation written for an earlier version of a proof is
    left out, so a page can never pair old prose with new Lean steps. No model is
    needed for this: it only compares hashes."""
    result = {"model": None, "theorems": {}, "failed": {}}
    if out_path.exists():
        saved = saved_readings(out_path)[0]
        for thm in explainable(doc):
            entry = saved.get("theorems", {}).get(thm.id)
            if entry and entry.get("hash") == _hash(entry.get("key", ""), thm, doc.consts):
                result["theorems"][thm.id] = brought_up_to_date(entry, thm, doc.consts)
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
                     should_stop=lambda: False, audiences=None, summaries=None,
                     which: str = "all") -> dict:
    """Explain every verified tactic proof in `doc`, reusing unchanged results in `out_path`.

    `audiences` names the readers to write for (all of them by default), in that order. A
    saved explanation that lacks one of them is completed, not begun again, and `force`
    rewrites only the readers named. `report` receives progress events; `should_stop` is
    polled while the model works so a caller (the app) can cancel a run, and what was
    written by then is kept. `summaries`: another backend for the overviews (see
    `explain_theorem`). It writes the ones that are missing; one that is there is
    written again only with `force`, so that nothing is paid for unasked. `which`: what is
    written, or with `force` written again (see `missing_parts`).
    """
    for part in {id(b): b for b in (backend, getattr(backend, "writer", None),
                                    getattr(backend, "checker", None))}.values():
        if hasattr(part, "should_stop"):
            part.should_stop = should_stop  # so that it need not finish its answer first
    audiences = tuple(a for a in (audiences or AUDIENCES) if a in AUDIENCES)
    saved = saved_readings(out_path)[0]
    previous, previous_failed = saved["theorems"], saved["failed"]

    prepared = False
    result = {"model": backend.name, "theorems": {}, "failed": {}}

    def save(entry: dict | None = None, replaced: dict | None = None) -> None:
        """`replaced`: older summaries of `entry` that are to be replaced. As long as the new one
        is not there the older one is what is saved: the computer may go down before it is."""
        absent = [a for a in replaced or {} if not isinstance((entry.get("overview") or {}).get(a), list)]
        if absent:
            _put_back(entry, {a: replaced[a] for a in absent})
        safely.write_text(out_path, json.dumps(result, ensure_ascii=False, indent=1))
        for audience in absent:  # out again, for the new one; why that could not be written stays noted
            for notes in (entry["overview"], entry["overview"].get("by", {}), entry["overview"].get("dropped", {})):
                notes.pop(audience, None)

    todo = explainable(doc)
    # A run that stops early, however it stops, must not throw away saved work on the
    # theorems it did not reach: they are in the result from the start.
    for t in todo:
        if t.id in previous:
            result["theorems"][t.id] = previous[t.id]

    for index, thm in enumerate(todo, 1):
        digest = _hash(_key(backend), thm, doc.consts)
        cached = previous.get(thm.id)
        # `only`: one theorem's name, or several; an id (`t3`) names one of several of a name.
        skip = only is not None and not ({thm.name, thm.id} & ({only} if isinstance(only, str) else set(only)))
        if cached and cached.get("hash") == _hash(cached.get("key", ""), thm, doc.consts):
            cached = brought_up_to_date(cached, thm, doc.consts)  # not one kept for a proof since changed
        if skip:
            if cached:
                result["theorems"][thm.id] = cached
            if thm.id in previous_failed:
                result["failed"][thm.id] = previous_failed[thm.id]
            continue
        entry = cached if cached and cached.get("hash") == digest else None
        if entry is None and (kept := _overviews_by_others(cached, thm, doc.consts)):
            entry = {"subproofs": {}, "findings": [], "overview": kept}
        replaced = _take_overviews(entry, audiences) if entry is not None and force and which != "steps" else {}
        if entry is not None and force and which != "overview":
            # Written again for the readers asked for; what another reader has is kept, and so is each
            # older part until the new one is there.
            for audience in audiences:
                if old := [sub for sub, part in entry["subproofs"].items() if isinstance(part.get(audience), list)]:
                    entry.setdefault("anew", {})[audience] = old
        if entry is not None and not missing_parts(entry, thm, audiences, which):
            result["theorems"][thm.id] = entry
            save()
            report({"type": "theorem_done", "theorem": thm.id, "name": thm.name, "index": index,
                    "total": len(todo), "flagged": len(entry["findings"]), "reused": True})
            continue
        try:
            # Only now is the model needed; a fully cached file never gets here. Nor is the model
            # of the steps where only a summary is missing and another one writes those.
            steps_missing = any(part != OVERVIEW for part, _ in missing_parts(entry, thm, audiences, which))
            try:
                if not prepared and (summaries is None or steps_missing):
                    backend.prepare()
                    prepared = True
                    result["model"] = backend.name
                report({"type": "theorem_start", "theorem": thm.id, "name": thm.name, "index": index,
                        "total": len(todo), "model": backend.name})
                entry = {} if entry is None else entry
                entry.update(hash=digest, key=_key(backend), model=backend.name)
                result["theorems"][thm.id] = entry
                # Saved after every part, so an interrupted run keeps its work.
                explain_theorem(backend, thm, doc.consts, report, should_stop, audiences, entry, checkpoint=lambda: save(entry, replaced),
                                summaries=summaries, which=which)
            finally:
                _put_back(entry, replaced)
        except Stopped:  # between two requests (Cancelled) or in the middle of one
            save()
            raise
        except BackendError as e:
            save()
            raise ExplainError(f"{thm.name}: {e}") from e
        if entry.get("failed"):
            # Some part the model could not handle. Note it and go on to the next proof.
            error = "; ".join(dict.fromkeys(entry["failed"].values()))
            result["failed"][thm.id] = error
            save()
            report({"type": "theorem_failed", "theorem": thm.id, "name": thm.name, "index": index,
                    "total": len(todo), "error": error})
            continue
        save()
        report({"type": "theorem_done", "theorem": thm.id, "name": thm.name, "index": index,
                "total": len(todo), "flagged": len(entry["findings"])})

    save()
    return result
