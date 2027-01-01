"""What a step does, said by fixed code to a reader who does not know Lean.

A step that brings in something new, makes an assumption or splits the proof says what is given and
what is to be proved from there on. A model gets that wrong too often, so fixed code always says it (`states_anew`). Of any
other step it speaks where no sentence of the model passed the checks. There the reader used to be shown Lean's record of the
step as it stands: "Replaces the claim `a ≤ b` by `b ≥ a` (a backward step: nothing new is known
yet, ...)". In long proofs that was every third line. The record is itself put together by fixed
code, from a small number of wordings (`model.Node.effect`, `Node._exact_steps`), so it can be taken
apart again without guessing: each wording has its one sentence here, and the formulas in it are
written by `openings`, as in the sentences on what is given and to be proved.

A line with a wording that this file does not know gets no sentence, and is shown as it stands."""
from __future__ import annotations

import re

from .openings import _and, _BY_VALUE, _codes, _formula, _listing, _now_written, _note, _phrases, _Speaker, told_apart, with_remarks

_C = r"`([^`]*)`"
_MANY = r"((?:`[^`]*`(?:, )?)+)"
_NAMED = r"`[^`]*`(?: \((?:`[^`]*` in (?:runs?|goals?) [\d, and]+(?:, )?)+\))?"  # a fact, with what it says in each of several goals
_END = re.compile(r"((?:`[^`]*`|[^`])*?)\.(?= |$)")  # the first sentence of a line: what the step does
_LABEL = re.compile(r"The goal Lean labels `[^`]*`: ")
_ANEW = re.compile(r"(?:^|[ (])(?:[Ii]ntroduces `|[Ss]plits this into \d+ goals, each to be proved separately|the claim becomes `)")

# Steps whose new variables are any whatever, and whose new facts are assumed.
_SUPPOSING = {"intro", "intros", "rintro", "ext", "ext1", "funext", "by_contra", "by_contra!", "refine", "refine'",
              "apply", "apply'", "fapply", "eapply"}
_NOT_ONLY = re.compile(r"(?<![\w.])(?:have|let|obtain|match|show|suffices)(?![\w.'])")  # `refine have h := ...; ?_`
# Steps that are made of what they name. (What `simp [h]` or `omega` is told, it need not use.)
_FROM = {"exact", "refine", "refine'", "apply", "apply'", "fapply", "eapply", "exacts", "have", "haveI", "replace", "obtain",
         "rcases", "cases", "cases'", "choose", "specialize", "subst", "use", "exists", "absurd", "let", "letI", "set"}
_REWRITES = {"rw", "rwa", "erw", "rewrite", "nth_rw", "nth_rewrite"}
_AUTOMATIC = re.compile(r"(?<![\w.])(?:by|simp\w*|omega|linarith|nlinarith|norm_num|positivity|decide|aesop|grind|tauto|ring\w*|field_simp)(?![\w.'])")

MOST_FACTS_FIRST = 3  # named before what the step does; more than that, and they get a sentence after it
# What is left to prove need not come from a fact: `Quot.lift _ h c` in `refine` has h only for Lean's sake.
_ENOUGH = re.compile(r"it now suffices|it is now enough|the claim")
# What cannot follow "from P, ..." either: "from x = y, no longer available: ..."
_STANDS_ALONE = re.compile(r"let |suppose|new here|this argues|this is done|no longer|instead of|one link|a chain|\d+ claims|the earlier")


def states_anew(line: str) -> bool:
    """Whether this line about a step says what is given and what is to be proved from there on: the step brings in
    something new, assumes something and leaves a new claim ("the claim becomes"), or splits the goal."""
    return bool(_ANEW.search(line))


class _Unknown(Exception):
    """A wording that this file has no sentence for."""


class _Step:
    """The sentence for one line. `lean`: the step as written, the first line of it."""

    def __init__(self, speaker: _Speaker, lean: str):
        self.speaker = speaker
        self.head = re.match(r"[\w.']*!?", lean.lstrip("·. "))[0]
        self.lean = lean
        self.supposing = self.head in _SUPPOSING and not _NOT_ONLY.search(lean)
        self.codes: list[str] = []  # the formulas of the line

    # --- formulas

    def that(self, code: str) -> str:
        """A statement, to stand after "that"."""
        return self.speaker.quoted(code)

    def fact(self, code: str) -> str:
        """The statement of `h : P`."""
        return self.that(code.partition(" : ")[2])

    def cited(self, code: str) -> str:
        """The same in the middle of a sentence: a formula, or words in quotation marks."""
        return self.speaker.short(code.partition(" : ")[2] if re.match(r"[^\s()∀∃{}]+ : ", code) else code)

    def things(self, codes: list[str], line: str, verb: str) -> str:
        """What is brought in: "let $x \\in X$ and let $s$ be a subset of $X$", or, with the other `verb`,
        "this brings in $x \\in X$ and $s$, a subset of $X$"."""
        self.speaker.supposing = verb == "let"
        clauses = re.findall(r"(?:\$[^$]*\$|`[^`]*`|[^$`;]|;(?! ))+", self.speaker.given(codes, line))
        self.speaker.supposing = False
        clauses = [c.strip().removeprefix("and ") for c in clauses]
        # Of `s : Lattice α` what is new is not α, so "this brings in α, a lattice" would be wrong.
        new = {self.speaker.name(n).strip("$") for code in codes for n in code.partition(" : ")[0].split()}
        said = []
        for clause in clauses:
            is_ = re.fullmatch(r"(\$[^$]*\$(?:(?:, | and )\$[^$]*\$)*) (?:is|are) ((?!each ).*)", clause)
            if re.fullmatch(r"\$[^$]*\$", clause):
                said.append(clause)
            elif is_ and (verb == "let" or re.match(r"an? ", is_[2]) or " are " in clause) and not _BY_VALUE.search(clause) \
                    and new.issuperset(n for who in re.findall(r"\$([^$]*)\$", is_[1]) for n in who.partition(" : ")[0].split(", ")):
                said.append(f"{is_[1]} be {is_[2]}" if verb == "let" else f"{is_[1]}, {is_[2]}")
            else:
                return "new here: " + self.speaker.given(codes, line)
        if verb == "let":
            return "let " + (_listing(said) if all(c.endswith("$") for c in clauses) and said == clauses else _and([said[0], *("let " + c for c in said[1:])]))
        return "this brings in " + (_listing(said) if said == clauses else "; ".join(said[:-1]) + ("; and " if said[1:] else "") + said[-1])

    # --- one goal that became another: what is new, what is gone, and what the claim is now

    def change(self, phrases: list[str], line: str, listed: bool = False) -> list[str]:
        """What the phrases say of one goal, a sentence each; `listed`: a piece each, for a list of goals."""
        new, facts, said, claim = [], [], [], ""
        rest = list(phrases)
        while rest:
            phrase = rest.pop(0)
            if m := re.fullmatch(r"introduces " + _MANY, phrase):
                new += _codes(m[1])
            elif m := re.fullmatch(r"adds the known facts? " + _MANY, phrase):
                facts += _codes(m[1])
            elif m := re.fullmatch(r"changes the known fact `[^`]*` from " + _C + " to " + _C, phrase):
                was, now = self.cited(m[1]), self.cited(m[2])
                # `n ≠ 0` and `¬n = 0`, `↑(a + b)` and `↑a + ↑b`: two ways to write it in Lean, one on paper.
                said.append(f"the known fact {was} " + (f"becomes {now}" if was != now else "reads the same after this step"))
            elif m := re.fullmatch(r"changes the type of " + _C + " from " + _C + " to " + _C, phrase):
                was, now = (self.speaker.given([f"{m[1]} : {kind}"], line) for kind in (m[2], m[3]))
                said.append(f"instead of {was} there is now {now}" if _formula(was) and _formula(now) else f"“{was}” now reads “{now}”")
            elif m := re.fullmatch(_MANY + r" (?:is|are) no longer available", phrase):
                said.append("no longer available: " + self.gone(_codes(m[1]), line))
            elif m := re.fullmatch(r"the ((?:`[^`]*`(?:, )?)+) here (?:is a new|are new) (variable|fact)s?, brought in by (?:this step|this case)", phrase):
                if rest and re.fullmatch(r"(?:it is not the earlier `[^`]*`|they are not the earlier ones)", rest[0]):
                    rest.pop(0)
                if m[2] == "variable":  # (the reader is not told the names of facts)
                    names = [self.speaker.name(c) for c in _codes(m[1])]
                    said.append(f"the {names[0]} here is new and not the earlier {names[0]}" if len(names) == 1
                                else f"the {_listing(names)} here are new and not the earlier ones")
            elif m := re.fullmatch(r"the earlier (`[^`]*` is now shown as `[^`]*`(?:, the earlier `[^`]*` is now shown as `[^`]*`)*)", phrase):
                said += [s[0].lower() + s[1:-1] for s in _now_written(self.speaker, _codes(m[1]))]
            elif m := re.fullmatch(r"replaces the claim " + _C + " by " + _C + r"(?: \(a backward step.*\))?", phrase):
                same = m[1] != m[2] and self.that(m[1]) == self.that(m[2])
                claim = (f"the claim reads the same after this step: {self.that(m[2])}" if same and not listed
                         else self.to_prove(m[2], listed, enough=True))
            elif m := re.fullmatch(r"the claim becomes " + _C, phrase):
                claim = self.to_prove(m[1], listed, enough=False)
            elif re.fullmatch(r"the claim is unchanged|what is to be given is unchanged", phrase):
                claim = "the claim is unchanged" if listed else ""
            elif re.fullmatch(r"no visible change to this goal", phrase):
                claim = "the claim is unchanged" if listed else "this step changes nothing that can be seen in the claim"
            elif m := re.fullmatch(r"the claim is the same, now shown as " + _C, phrase):
                claim = f"the claim is the same, now written {self.cited(m[1])}"
            elif m := re.fullmatch(r"the claim reads the same, " + _C + r", but is now about the new " + _MANY, phrase):
                claim = (f"the claim reads the same, {self.cited(m[1])}, but is now about the new "
                         + _listing([self.speaker.name(c) for c in _codes(m[2])]))
            elif m := re.fullmatch(r"what is asked for becomes the claim " + _C, phrase):
                claim = self.to_prove(m[1], listed, enough=False)
            elif m := re.fullmatch(r"what is asked for becomes an element of " + _C + r"(?:, which is to be given \(.*\))?", phrase):
                claim = f"to be given now: {self.speaker.asked(m[1])}"
            elif m := re.fullmatch(r"replaces (?:what is to be given, an element of `[^`]*`,|the claim `[^`]*`) by an element of " + _C
                                   + r"(?:, which is to be given \([^)]*\))?(?: \(a backward step.*\))?", phrase):
                claim = f"to be given: {self.speaker.asked(m[1])}" if listed else f"it is now enough to give {self.speaker.asked(m[1])}"
            elif m := re.fullmatch(r"replaces what is to be given, an element of `[^`]*`, by the claim " + _C + r"(?: \(a backward step.*\))?", phrase):
                claim = self.to_prove(m[1], listed, enough=True)
            elif m := re.fullmatch(r"changes what is in focus from " + _C + " to " + _C, phrase):
                was, now = self.cited(m[1]), self.cited(m[2])
                claim = f"the expression in focus, {was}, " + (f"becomes {now}" if was != now else "reads the same after this step")
            elif re.fullmatch(r"what is in focus is unchanged|no visible change to what is in focus", phrase):
                claim = "the expression in focus is unchanged"
            elif m := re.fullmatch(r"of the equivalence this leaves the direction from " + _C + " to " + _C, phrase):
                if not (rest and re.fullmatch(r"the other direction, from `[^`]*` to `[^`]*`, is proved by this step itself", rest[0])):
                    raise _Unknown(phrase)
                rest.pop(0)
                claim += (("; t" if listed else ". T") if claim else "t") + (
                    "hat is one direction of the equivalence, and the other one is proved by this step itself")
            else:
                raise _Unknown(phrase)
        first = []
        that = (" that " if len(facts) == 1 else ": ") + self.known(facts) if facts else ""
        if listed:
            first += [f"new here: {self.speaker.given(new, line)}"] if new else []
            first += ["known: " + self.known(facts)] if facts else []
        elif self.supposing:
            first += [self.things(new, line, "let")] if new else []
            if that and first and first[0].startswith("let "):
                first[0] += (", and" if ", " not in re.sub(r"\$[^$]*\$", "", first[0]) else "; and") + " suppose" + that
            elif that:
                first.append("suppose" + that)
        else:
            first += [self.things(new, line, "brings")] if new else []
            first += ["we now know" + that] if that else []
        return [*first, *said, *([claim] if claim else [])]

    def known(self, codes: list[str]) -> str:
        said = [self.fact(c) for c in codes]
        return said[0] if len(said) == 1 else "; ".join(said[:-1]) + "; and " + said[-1]

    def gone(self, codes: list[str], line: str) -> str:
        """Facts and variables that are not there any more, in Lean's order."""
        names = {c: set(c.partition(" : ")[0].split()) for c in codes}
        facts = [c for c in codes if names[c] <= self.speaker.fact_names]
        things = [c for c in codes if c not in facts]
        said = [self.cited(c) for c in facts] + ([self.speaker.given(things, line, gone=True)] if things else [])
        return "; ".join(said[:-1]) + ("; and " if len(said) > 1 else "") + said[-1]

    def to_prove(self, code: str, listed: bool, enough: bool) -> str:
        if code == "False":
            return "to derive: a contradiction" if listed else "it now suffices to derive a contradiction" if enough else "we now have to derive a contradiction"
        if listed:
            return "to prove: " + self.that(code)
        return ("it now suffices to prove that " if enough else "we now have to prove that ") + self.that(code)

    def contraposed(self, phrases: list[str]) -> list[str] | None:
        """`contrapose! h`: what was known and what was to be proved change places, each negated."""
        if len(phrases) < 3 or not phrases[2].startswith("this is a contraposition: "):
            return None
        fact = re.fullmatch(r"changes the known fact `[^`]*` from " + _C + " to " + _C, phrases[0])
        claim = re.fullmatch(r"the claim becomes " + _C, phrases[1])
        if not fact or not claim:
            return None
        simplified = ", simplified" if phrases[2].endswith("(both in simplified form)") else ""
        del phrases[:3 + (len(phrases) > 3 and re.fullmatch(r"the earlier `[^`]*` is no longer known", phrases[3]) is not None)]
        return ["this argues by contraposition", f"suppose the negation of the claim{simplified}: {self.that(fact[2])}",
                self.to_prove(claim[1], False, enough=False),
                f"that is the negation of what was known, {self.cited(fact[1])}{simplified}"]

    # --- a goal that is proved

    def closing(self, phrases: list[str]) -> list[str] | None:
        """What is said of a step that ends a goal; None if these phrases do not say that. Takes them off the list."""
        first = phrases[0]
        automatic = len(phrases) > 1 and phrases[1] == "Lean records no intermediate steps for it"
        if m := re.fullmatch(r"(?:proves " + _C + r" outright|finishes the proof of " + _C + r"|this block as a whole proves " + _C + ")", first):
            code = next(c for c in m.groups() if c is not None)
            del phrases[:1 + automatic]
            who = "automatic reasoning" if automatic else "this part" if first.startswith("this block") else "this"
            if code != "False" and any(re.fullmatch(r"the step names the known fact `[^\s`]+ : " + re.escape(code) + "`", p) for p in phrases):
                phrases[:] = [p for p in phrases if not p.startswith("the step names the known fact ")]
                return [f"what is to be proved is a fact already known: {self.that(code)}"]
            return [f"{who} derives a contradiction from what is known" if code == "False" else f"{who} proves that {self.that(code)}"]
        if m := re.fullmatch(r"(?:gives|this block as a whole gives) the element of " + _C + " that is asked for", first):
            del phrases[:1 + automatic]
            return [f"this gives what is asked for, {self.speaker.asked(m[1])}" + (", found automatically" if automatic else "")]
        if m := re.fullmatch(r"finishes the proof of " + _C + r", except that (.*)", first):
            said = [f"this proves that {self.that(m[1])}, except for what is said next"]
            phrases[0] = m[2]
            return said
        if m := re.fullmatch(r"finishes (\d+) goals at once: (.*)", first):
            del phrases[:1]
            all_ = self.several(m[2], phrases)
            return [f"this {'settles' if ') to give ' in all_ else 'proves'} {m[1]} claims at once: {all_}"]
        if m := re.fullmatch(r"this (?:step|block as a whole) ends the rewriting of what was in focus, " + _C, first):
            del phrases[:1]
            return [f"this ends the rewriting of the expression in focus, {self.cited(m[1])}"]
        if m := re.fullmatch(r"puts the expression it names in the place of what was in focus, " + _C, first):
            del phrases[:1]
            return [f"another expression takes the place of the one in focus, {self.cited(m[1])}"]
        return None

    def several(self, first: str, phrases: list[str]) -> str:
        """Claims in a row, `A`; `B`; and 2 more: the first is given, the others stand at the front of `phrases`."""
        said, one = [], first
        while True:
            if m := re.fullmatch(r"(to give an element of )?" + _C, one):
                said.append(f"({len(said) + 1}) " + (f"to give {self.speaker.asked(m[2])}" if m[1] else self.that(m[2])))
            elif m := re.fullmatch(r"and (\d+) more", one):
                return "; ".join(said) + f"; and {m[1]} more"
            else:
                raise _Unknown(one)
            if not phrases or not re.fullmatch(r"(?:to give an element of )?`[^`]*`|and \d+ more", phrases[0]):
                return "; ".join(said)
            one = phrases.pop(0)

    # --- a step that works on several goals, or leaves several

    def splits(self, phrases: list[str], line: str) -> list[str] | None:
        m = re.fullmatch(r"splits this into (\d+) goals, each to be proved separately: \(1\) (.*)", phrases[0])
        if not m:
            return None
        del phrases[0]
        goals, last = [[self.no_label(m[2])]], 1
        while phrases and not self.about_the_step(phrases[0]):
            phrase = phrases.pop(0)
            if n := re.match(rf"\({last + 1}\) ", phrase):
                goals.append([self.no_label(phrase[n.end():])])
                last += 1
            else:
                goals[-1].append(phrase)
        if last != int(m[1]):
            raise _Unknown("goals")
        said = [self.change(g, line, listed=True) for g in goals]
        only = [s[0].removeprefix("to prove: ") for s in said if len(s) == 1 and s[0].startswith("to prove: ")]
        if len(only) == len(said):
            return [f"it now suffices to prove {m[1]} claims, each separately: " + "; ".join(f"({i}) {s}" for i, s in enumerate(only, 1))]
        return [f"this leaves {m[1]} parts, each to be proved separately",
                *(f"({i}) " + "; ".join([s[0][0].upper() + s[0][1:], *s[1:]]) for i, s in enumerate(said, 1))]

    @staticmethod
    def no_label(phrase: str) -> str:
        return re.sub(r"^the goal labelled [^\s:]+(?: [^\s:]+)*: ", "", phrase)

    def runs(self, phrases: list[str], line: str) -> list[str] | None:
        m = re.fullmatch(r"is run (\d+) times, on different goals: run 1(?: \([^)]*\))?: (.*)", phrases[0])
        if not m:
            return None
        del phrases[0]
        goals, last, left = [[m[2]]], 1, ""
        while phrases and not self.about_the_step(phrases[0]):
            phrase = phrases.pop(0)
            if n := re.match(rf"run {last + 1}(?: \([^)]*\))?: ", phrase):
                goals.append([phrase[n.end():]])
                last += 1
            elif n := re.fullmatch(r"the other (?:run|\d+ runs)(?:, (\d+) of which changes? nothing,)? (?:(changes? nothing)|(?:is|are) not listed here)", phrase):
                rest = int(m[1]) - last
                idle = f", {n[1]} of which {'stays as it was' if n[1] == '1' else 'stay as they were'}," if n[1] else ""
                left = "nothing changes for the last one" if n[2] and rest == 1 else f"nothing changes for the other {rest}" if n[2] else \
                    "the last one is not listed here" if rest == 1 else f"the other {rest}{idle} are not listed here"
            else:
                goals[-1].append(phrase)
        if last != int(m[1]) and not left:
            raise _Unknown("runs")
        said = [f"this is done for {m[1]} goals"]
        for i, goal in enumerate(goals, 1):
            if goal == ["closes no goal and creates none"]:
                each = ["nothing changes"]
            else:
                each = self.what(goal, line)
                if goal:
                    raise _Unknown(goal[0])
                each = _with_letters(each)
            said.append(f"({i}) " + ". ".join(_capital(s) for s in each))
        return said + ([left] if left else [])

    # --- the whole of it

    @staticmethod
    def about_the_step(phrase: str) -> bool:
        """Whether this is said of the step and not of the goal that was spoken of before it."""
        return bool(re.match(r"the (?:step|link) names|the rule is|a side condition|\d+ side conditions|the rewrite still|after its rewrites|"
                             r"this is a contraposition|the induction is over|what was left open|`[^`]*` here is the theorem|the steps written", phrase))

    def what(self, phrases: list[str], line: str) -> list[str]:
        """What the step does to the goal, from the front of `phrases`, which loses what was read."""
        if len(phrases) == 3 and phrases[1] == "the claim is unchanged" and (new := re.fullmatch(r"adds the known fact " + _C, phrases[0])) \
                and (old := re.fullmatch(r"the step names the known fact " + _C, phrases[2])) and _statement(new[1]) == _statement(old[1]):
            del phrases[:]  # `have k := h`: "from P, we now know that P"
            return [f"the known fact {self.cited(new[1])} is noted a second time"]
        if said := self.closing(phrases) or self.contraposed(phrases) or self.splits(phrases, line) or self.runs(phrases, line):
            return said
        if m := re.fullmatch(r"takes up (\d+) goals at once \((.*)", phrases[0]):
            del phrases[0]
            before = [m[2]]
            while phrases and ") and leaves " not in before[-1]:
                before.append(phrases.pop(0))
            now = re.fullmatch(r"(.*)\) and leaves (\d+) in their place \((.*)", before[-1])
            if not now:
                raise _Unknown("several goals")
            before[-1] = now[1]
            after = [now[3]]
            while phrases and not after[-1].endswith(")"):
                after.append(phrases.pop(0))
            after[-1] = after[-1][:-1]
            was, left = self.several(before[0], before[1:]), self.several(after[0], after[1:])
            return [f"{m[1]} claims are taken up at once: {was}", f"in their place {now[2]} {'is' if now[2] == '1' else 'are'} left: {left}"]
        if m := re.fullmatch(r"is run (\d+) times, each time on the goal the run before left(?: \(the last [^)]*\))?", phrases[0]):
            del phrases[0]
            if phrases and phrases[0].startswith("taken together it "):
                phrases[0] = phrases[0].removeprefix("taken together it ")
                return [f"this is done {m[1]} times over", *self.what(phrases, line)]
            raise _Unknown("runs")
        if phrases[0] == "reorders the pending goals":
            del phrases[:1]
            if phrases and phrases[0] == "it neither closes a goal nor creates one":
                del phrases[:1]
            return ["what remains to be proved is taken in another order"]
        if phrases[0] == "neither closes a goal nor creates one":
            del phrases[:1]
            return ["this step changes nothing in what has to be proved"]
        if phrases[0] == "Lean records no goals for this step":
            del phrases[:1]
            return ["what this step does is not recorded"]
        if phrases[0] == "the expression the calc chain starts from":
            del phrases[:2]
            return ["a chain of relations begins here"]
        if phrases[0] == "one link of the calc chain, as the author wrote it":
            del phrases[:1]
            if phrases and (m := re.fullmatch(r"(?:the steps written for it prove|it states) " + _C, phrases[0])):
                del phrases[:1]
                if phrases and phrases[0] == "Lean records no goals for it":
                    del phrases[:1]
                return [f"one link of the chain: {self.that(m[1])}"]
            if phrases and phrases[0] == "Lean records no goals for it":
                del phrases[:1]
                return ["one link of the chain; what it says is not recorded"]
            if phrases and phrases[0].startswith("the steps written inside it prove only "):
                return ["one link of the chain"]
            raise _Unknown("a link that is not stated")
        goal = []
        while phrases and not self.about_the_step(phrases[0]):
            goal.append(phrases.pop(0))
        return self.change(goal, line) or ["this step changes nothing that can be seen in the claim"]

    def step_too(self, phrases: list[str], first: str) -> tuple[str, list[str]]:
        """What is said of the step besides: (what stands before its `first` sentence, the sentences after it)."""
        front, after = "", []
        while phrases:
            phrase = phrases.pop(0)
            if m := re.fullmatch(r"the rule is the known fact " + _C, phrase):
                front = f"rewriting with {self.cited(m[1])}, "
            elif m := re.fullmatch(r"the (?:step|link) names the known facts? ((?:" + _NAMED + r"(?:, )?)+)(?: and (\d+) more)?", phrase):
                each = [c[0] for c in re.finditer(_NAMED, m[1])]
                facts = list(dict.fromkeys(self.cited(c[1:-1]) for c in each if not c.endswith(")")))
                differ = [self.by_goal(c) for c in each if c.endswith(")")]
                named = _listing(facts + ([f"{m[2]} more"] if m[2] else [])) if facts else ""
                if front or differ or m[2] or len(facts) > MOST_FACTS_FIRST or _STANDS_ALONE.match(first):
                    after.append("this step refers to " + _and([
                        *([f"the known fact{'s' if len(facts) > 1 or m[2] else ''} {named}"] if named else []), *(f"a known fact that is {d}" for d in differ)]))
                elif self.head in _REWRITES:
                    front = f"with {named} at hand, "
                elif self.head in _FROM and not _AUTOMATIC.search(self.lean) and not _ENOUGH.match(first):
                    front = f"from {named}, "
                else:
                    front = f"with {named} at hand, "
                after += self.alike([c[1:-1] for c in each if not c.endswith(")")], first)
            elif m := re.fullmatch(r"the rewrite still has to be given ((?:an element of `[^`]*`(?:, | and )?)+)", phrase):
                after.append("still to be given for the rewriting: " + _listing([self.speaker.asked(c) for c in _codes(m[1])]))
            elif m := re.fullmatch(r"(?:(a) side condition|(\d+) side conditions) of the rewrite (?:remains|remain) to be proved: (.*)", phrase):
                conditions = [m[3]]
                while phrases and re.match(r"`[^`]*`(?:, given |$)", phrases[0]):
                    conditions.append(phrases.pop(0))
                said = []
                for one in conditions:
                    c = re.fullmatch(_C + r"(?:, given " + _MANY + ")?", one)
                    if not c:
                        raise _Unknown(one)
                    said.append(self.that(c[1]) + (f" (given: {self.speaker.given(_codes(c[2]), '')})" if c[2] else ""))
                after.append(f"a side condition of the rewriting remains to be proved: {said[0]}" if m[1] else
                             f"{m[2]} side conditions of the rewriting remain to be proved: " + "; ".join(f"({i}) {s}" for i, s in enumerate(said, 1)))
            elif m := re.fullmatch(r"after its rewrites (?:what is left, " + _C + r", is the known fact `[^`]*`, and `rwa` closes it with that"
                                   r"|`rwa` closes what is left, " + _C + ", with a fact already known)", phrase):
                after.append(f"after the rewriting, what is left to prove is a fact already known: {self.that(m[1] or m[2])}")
            elif m := re.fullmatch(r"this is a contraposition: the new `[^`]*` is the negation of the earlier claim and the new claim is the "
                                   r"negation of the earlier `[^`]*`( \(both in simplified form\))?", phrase):
                if phrases and re.fullmatch(r"the earlier `[^`]*` is no longer known", phrases[0]):
                    phrases.pop(0)
                after.append("this argues by contraposition: the new fact is the negation of the earlier claim, and the new claim is the negation "
                             "of the earlier fact" + (", both simplified" if m[1] else ""))
            elif re.fullmatch(r"`[^`]*` here is the theorem being proved itself, used on other values \(a recursive use\)", phrase):
                after.append("the theorem itself is used here, for other values")
            elif m := re.fullmatch(r"the induction is over the known fact " + _C + r" itself \((?:(over the ways Lean's definition lets that fact hold)"
                                   r"|by the cases of the rule `[^`]*`)\), not over a variable", phrase):
                after.append(f"the induction is on the ways in which {self.cited(m[1])} can hold, and not on a variable" if m[2] else
                             f"the induction is on the known fact {self.cited(m[1])}, by a rule for facts of this kind, and not on a variable")
            elif phrase == "what was left open in this claim has been filled in since":
                after.append("what was left open in this claim has been filled in since")
            elif m := re.fullmatch(r"the steps written inside it prove only " + _C + r", which the link needs on the way, and not the link itself", phrase):
                after.append(f"the steps written for it prove only that {self.that(m[1])}, which the link needs on the way")
            elif phrase == "the steps written inside it prove only what the link needs on the way, and not the link itself":
                after.append("the steps written for it prove only what the link needs on the way")
            else:
                raise _Unknown(phrase)
        return front, after

    def alike(self, facts: list[str], first: str) -> list[str]:
        """How Lean tells a fact apart from what the step makes of it, where the two read the same: 0 < b for a natural
        number b, and for the same b among the real numbers."""
        for fact in facts:
            said = self.that(_statement(fact))
            for made in self.codes if said in first else []:
                if _statement(made) != _statement(fact) and self.that(_statement(made)) == said:
                    return [f"the two read the same here; Lean tells them apart as `{_statement(fact)}` and `{_statement(made)}`"]
        return []

    def by_goal(self, one: str) -> str:
        """`h` (`P` in run 1, `Q` in run 2): a name that stands for another fact in each goal."""
        return _listing([f"{self.cited(what)} in {_listing([f'({n})' for n in re.findall(r'[0-9]+', where)])}"
                                              for what, where in re.findall(_C + r" in (?:runs?|goals?) ([^`]*?)(?=, `|\))", one[one.index("("):])])

    def inside(self, text: str) -> str:
        """What is said of the steps that follow inside this one."""
        m = re.fullmatch(r"The steps inside it(?: (.*?))?(?:; they follow\.|:| follow\.)", text)
        if not m:
            raise _Unknown(text)
        proves = m[1] or ""
        if not proves:
            return "The details follow."
        if proves == "prove that fact":
            return "The steps that follow prove this fact."
        if proves == "prove the other direction":
            return "The steps that follow prove the other direction."
        if m := re.fullmatch(r"prove only " + _C + ", which the step needs on the way", proves):
            return f"The steps that follow prove only what is needed on the way: {self.that(m[1])}."
        if m := re.fullmatch(r"prove the earlier claim " + _C + " from the new one, which is why the new one is enough", proves):
            return f"The steps that follow prove the earlier claim, {self.cited(m[1])}, from the new one, which is why the new one is enough."
        if m := re.fullmatch(r"rewrite a part of (the claim|the known fact `[^`]*`): what they work on is an expression in focus, not a claim", proves):
            return f"The steps that follow rewrite a part of {'the claim' if m[1] == 'the claim' else 'a known fact'}."
        if m := re.fullmatch(r"prove the claim in the case of the one pattern written, " + _C
                             + r" \(a name in the pattern is a new variable, even where it repeats an earlier one\)", proves):
            return (f"The steps that follow prove the claim in the one case there is, {self.cited(m[1])}; the variables of that case are new, "
                    "even where they have the name of an earlier one.")
        raise _Unknown(proves)


def _statement(code: str) -> str:
    """`P` of `h : P`."""
    name, _, says = code.partition(" : ")
    return says if says and re.fullmatch(r"[^\s()∀∃{}]+", name) else code


def _capital(said: str) -> str:
    return said[:1].upper() + said[1:]


def _with_letters(said: list[str]) -> list[str]:
    """(a), (b) for the cases inside a case (1)."""
    letter = lambda m: m[1] + f"({chr(96 + int(m[2]))}) " if int(m[2]) <= 26 else m[0]
    if len(said) == 1 and (m := re.match(r"it now suffices to prove \d+ claims, each separately: ", said[0])):
        parts = re.split(r"(?<=; )(?=\(\d+\) )", said[0][m.end():])
        return [m[0] + "".join(re.sub(r"^()\((\d+)\) ", letter, p) for p in parts)]
    return [re.sub(r"^()\((\d+)\) ", letter, s) for s in said]


def cases(speaker: _Speaker, effect: str) -> list[str]:
    """What a step that "splits this into 2 goals ..." leaves, a piece for each goal that has more to say than its
    claim; none where the claims are all there is to say, or where the wording is not known here."""
    try:
        said = _Step(speaker, "").splits([p.strip() for p in _phrases(effect)], effect) or []
    except _Unknown:
        return []
    return said[1:]


def sentence(line: str, lean: str, facts: set[str], local: set[str], things: set[str] = frozenset(),
             kinds: set[str] = frozenset(), over: dict[str, str | dict[str, str]] | None = None,
             here: dict[str, tuple[str, bool]] | None = None) -> str:
    """What the step of one line does, in ordinary words and formulas, or "" where the line has a wording
    that is not known here. `line`: as the sheet shows it, without the step; `lean`: the step as written.
    The other arguments are those of `openings.sentence`."""

    def say(apart: frozenset[str]) -> tuple[str, dict[str, set[tuple]]]:
        speaker = _Speaker(facts, local, things, kinds, over, here)
        speaker.writer.apart = apart
        speaker.leave = {m for m in re.findall(r"Not every `(.)` (?:here|in this part) is of that kind", line)}
        step = _Step(speaker, lean)
        text, _, note = line.partition(" Notation: ")
        text = text[label.end():] if (label := _LABEL.match(text)) else text
        first = _END.match(text)
        if not first:
            raise _Unknown(text)
        inner = text[first.end():].strip()
        body, set_out = first[1], ""
        if m := re.search(r" \((?:its steps are set out separately|the steps of every run are set out together, separately) below\)$", body):
            body, set_out = body[:m.start()], "The details are set out separately below."
        phrases = [p.strip() for p in _phrases(body[:1].lower() + body[1:] if not body.startswith("Lean ") else body)]
        step.codes = _codes(body)
        done = step.what(phrases, line)
        front, after = step.step_too(phrases, done[0])
        said = [_capital(front + done[0]), *map(_capital, done[1:]), *map(_capital, after)]
        text = ". ".join(said) + "."
        if inner.startswith("The steps inside it prove the other direction"):  # said right after this
            text = text.replace(", and the other one is proved by this step itself", "")
        text += "".join(" " + s for s in (step.inside(inner) if inner else "", set_out) if s)
        if note:
            text += " " + _note(speaker, " Notation: " + note, line)
        return text.strip(), speaker.writer.hidden

    try:
        return with_remarks(told_apart(say), local, line)
    except _Unknown:
        return ""
