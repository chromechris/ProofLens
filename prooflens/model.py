"""Turn the extractor's flat trace into a tree of proofs, sub-proofs and steps.

Nothing in here interprets the mathematics. It only reorganises what Lean
reported: which tactic sits inside which, and what the goals were around it.
"""
from __future__ import annotations

import re
from dataclasses import dataclass, field

from . import conventions

Pos = tuple[int, int]  # (1-based line, 0-based codepoint column)

# Syntax kinds that only group other tactics and are never a step themselves.
# Bare tokens such as `by` are recognised separately (see Node.is_atom).
WRAPPER_KINDS = {
    "null",  # anonymous groupings: `induction n with`, `| zero =>`, one rule of `rw [...]`
    "Lean.cdot",  # a `·` bullet: focuses one goal, adds no reasoning of its own
    "Lean.cdotTk",
    "Lean.Parser.Term.byTactic",
    "Lean.Parser.Tactic.tacticSeq",
    "Lean.Parser.Tactic.tacticSeq1Indented",
    "Lean.Parser.Tactic.tacticSeqBracketed",
    "Lean.Parser.Tactic.paren",
    "Lean.calcSteps",  # the body of a `calc`; its steps are recorded separately
    # The body of a `conv` block, which Lean records once per layer of its syntax.
    "Lean.Parser.Tactic.Conv.convSeq", "Lean.Parser.Tactic.Conv.convSeq1Indented",
    "Lean.Parser.Tactic.Conv.convSeqBracketed",
    # Names and patterns inside a tactic, such as the `y` of `intro x y`, and the `⟨u, hu⟩` or the
    # `(hx : 0 < x)` of `intro k ⟨u, hu⟩` and `filter_upwards [h] with x (hx : 0 < x)`. Not steps.
    "ident", "Lean.binderIdent", "Lean.Parser.Term.hole", "Lean.Parser.Term.syntheticHole",
    "Lean.Parser.Term.anonymousCtor", "Lean.Parser.Term.typeAscription", "Lean.Parser.Term.tuple", "Lean.Parser.Term.paren",
}

# Tactics that search for a proof themselves. Lean records that they succeeded and
# the proof term they built, but that term reflects the search, not an argument a
# reader would follow.
AUTOMATION = {
    "simp", "simp_all", "simpa", "dsimp", "norm_num", "norm_cast", "push_cast", "ring", "ring_nf",
    "field_simp", "linarith", "nlinarith", "positivity", "omega", "decide", "native_decide",
    "aesop", "tauto", "gcongr", "polyrith", "bound", "grind", "abel", "group", "noncomm_ring",
    "module", "fun_prop", "continuity", "measurability", "exact?", "apply?", "trivial", "bv_decide",
    "lia", "field", "finiteness", "ac_rfl", "linear_combination", "norm_num1", "simp_arith",
    "exact_mod_cast", "assumption_mod_cast", "apply_mod_cast", "cancel_denoms", "simp_rw",
}
# Tactics that rewrite with lemmas and leave a lemma's hypotheses as goals of their own.
REWRITERS = {"rw", "rwa", "rewrite", "nth_rewrite", "nth_rw", "erw", "grw", "grewrite", "nth_grw", "nth_grewrite"}
MAX_UNNAMED_LEMMAS = 4
MAX_CLAIMS_SHOWN = 3  # of goals that a step takes up or leaves together
MAX_RUNS_SHOWN = 4  # of a tactic Lean ran on many goals in turn

# Our own kind for a sub-step Lean records without a kind: one rule of `rw [...]`,
# or the `]` where `rw` closes the goal by reflexivity.
PART_KIND = "ProofLens.part"
# The kinds of the tactics that rewrite with a list of rules: `rwSeq`, `rwa`, `grwSeq`, `tacticSimp_rw___`, `convRw__`, ...
_REWRITE_KIND_RE = re.compile(r"(?:rw|rewrite)(?:Seq|a|aAt|_mod_cast)?_*$", re.I)

# Declaration kinds whose body is a proof worth explaining.
PROOF_DECL_KINDS = {
    "Lean.Parser.Command.theorem",
    "Lean.Parser.Command.example",
    "lemma",
}

# Logical plumbing that shows up in almost every proof term and explains nothing.
NOISE_CONSTS = {
    "Eq.mpr", "Eq.mp", "Eq.refl", "Eq.symm", "Eq.trans", "Eq.subst", "Eq.ndrec", "Eq.rec",
    "congrArg", "congrFun", "congr", "id", "rfl", "trivial", "absurd", "False.elim",
    "of_eq_true", "eq_true", "eq_self", "eq_false", "of_eq_false", "eq_true_of_decide",
    "of_decide_eq_true", "propext", "funext", "letFun", "Iff.mp", "Iff.mpr", "Iff.intro",
    "And.intro", "Exists.intro", "implies_congr", "forall_congr", "True.intro",
    "Eq.mpr_prop", "cast", "HEq.refl", "eq_of_heq", "Classical.choice", "Quot.sound",
    "congrFun'", "congrArg'", "Decidable.byContradiction", "Decidable.decide",
}


# Lemmas that belong to the machinery of a tactic (`ring`, `linarith`, `omega`, ...).
# They show how the automation certifies its answer, not the mathematics of the proof.
NOISE_PREFIXES = (
    "Mathlib.Tactic.", "Mathlib.Meta.", "Mathlib.Util.", "Linarith.", "Polyrith.", "Aesop.",
    "Lean.", "Std.Tactic.", "Batteries.Tactic.", "Int.Linear.", "Nat.Linear.", "Omega.",
    "Int.OfNat.", "Nat.ToInt.", "Simp.", "Classical.", "Decidable.", "Bool.", "Nat.cast_",
    "Int.cast_", "Nat.rawCast", "Int.rawCast",
)


_INSTANCE_NAME_RE = re.compile(r"^(inst([A-Z_]|$)|to[A-Z])")
_NAME_RE = re.compile(r"[A-Za-z_][\w.'!?]*")
_ANY_NAME_RE = re.compile(r"[^\W\d][\w.'!?]*")  # `ε` too


def _is_noise(const: str) -> bool:
    parts = const.split(".")
    return (const in NOISE_CONSTS or const.startswith(NOISE_PREFIXES)
            # Components starting with "_" are Lean's own auxiliary declarations.
            or any(part.startswith("_") for part in parts)
            # Instance names: Real.instIsOrderedRing, IsOrderedRing.toPosMulMono, ...
            or bool(_INSTANCE_NAME_RE.match(parts[-1])))


# The word that says which tactic runs: at the start of a step, after `by`, after `;` or `<;>`.
_INNER_TACTIC_RE = re.compile(r"(?:\bby\s|<;>|[;·])\s*[A-Za-z_][\w?!']*(?![\w.])")
_TACTIC_WORD_RE = re.compile(r"(?:^|\bby\s|<;>|[;·])\s*[A-Za-z_][\w?!']*(?![\w.])")


def _first_word(text: str) -> str:
    match = re.match(r"[A-Za-z_][\w?!]*", text.strip())
    return match.group(0) if match else ""


def _named_in(const: str, tokens: set[str]) -> bool:
    """Is `const` written in the step, possibly without its namespace
    (`Finset.sum_range_succ` as `sum_range_succ`)?"""
    parts = const.split(".")
    return any(".".join(parts[i:]) in tokens for i in range(len(parts)))

MAX_LEMMAS = 12


@dataclass
class Node:
    """A proof, a case inside one, or a single tactic step."""

    lean_kind: str
    start: Pos
    end: Pos
    goals_before: list[dict]
    goals_after: list[dict]
    used: list[str]
    is_atom: bool = False  # a bare token such as `by` or `]`
    synthetic: bool = False  # a place in the source (a `calc` step) with no goals of its own
    automation: bool = False  # the tactic searches for the proof itself
    # (goals before, goals after) of each time Lean ran this; more than one after `<;>` etc.
    runs: list[tuple[list[dict], list[dict]]] = field(default_factory=list)
    children: list["Node"] = field(default_factory=list)
    head_end: Pos | None = None  # where the author's own text for this node stops
    # Filled in once the tree is final:
    id: str = ""
    kind: str = "step"  # "proof" | "case" | "step"
    text: str = ""  # full source text
    head: str = ""  # what to show for this node: the tactic, or the opening of a block
    label: str = ""
    lemmas: list[str] = field(default_factory=list)
    is_subproof: bool = False
    rule_of_rewrite: bool = False  # one rule of a `rw [...]`, or the `rfl` that `rw` tries last
    own_use: str = ""  # the theorem's own name, where this step uses the theorem being proved
    came_from: dict | None = None  # the one goal the enclosing step acted on, if it is one
    states: str = ""  # for a link of a calc chain: the relation it states, as Lean elaborated it
    states_traps: tuple = ()  # the look-alike arithmetic in that relation
    # Read by the extractor from the proof Lean built, for `principles`: by which rule the step proves
    # each goal it took up, and which terms in it argue by contradiction, by cases or by induction.
    # None in a trace from before the extractor recorded this.
    rules: list[dict] | None = None
    indirect: list[dict] = field(default_factory=list)
    defines: bool = False  # on the root: the declaration is a definition or an instance, not a theorem
    # For every formula of this proof (as Lean prints it): the operations in it that look
    # like ordinary arithmetic and are not. One table, shared by the nodes of a proof.
    traps: dict = field(default_factory=dict)
    names: frozenset = frozenset()  # what is called something in this proof, for a note that needs a name of its own

    @property
    def is_wrapper(self) -> bool:
        return self.is_atom or self.lean_kind in WRAPPER_KINDS

    @property
    def is_leaf(self) -> bool:
        return not self.children

    def walk(self):
        yield self
        for c in self.children:
            yield from c.walk()

    def leaves(self):
        return [n for n in self.walk() if n.is_leaf]

    def changed_goals(self) -> bool:
        return {g["id"] for g in self.goals_before} != {g["id"] for g in self.goals_after}

    def focus(self) -> tuple[list[dict], list[dict], int]:
        """(goals this step acted on, goals it produced, goals left untouched)."""
        before_ids = {g["id"] for g in self.goals_before}
        after_ids = {g["id"] for g in self.goals_after}
        acted = [g for g in self.goals_before if g["id"] not in after_ids]
        produced = [g for g in self.goals_after if g["id"] not in before_ids]
        untouched = len([g for g in self.goals_before if g["id"] in after_ids])
        if not acted and self.goals_before:
            # Nothing was replaced (rare); show the main goal so the step is not blank.
            acted = self.goals_before[:1]
            untouched = max(0, untouched - 1)
        return acted, produced, untouched

    @property
    def no_change(self) -> bool:
        """Lean recorded goals here, and the same ones before and after."""
        return bool(self.goals_before) and not self.changed_goals()

    def effect(self) -> str:
        """What this step did, computed from Lean's goals alone (no model, no guessing):
        which facts it added, how it changed the claim, whether it finished the goal.
        In particular it says when a step works backwards, replacing the claim by
        something sufficient, which is the direction a reader most easily gets wrong."""
        if self.synthetic or self.kind == "proof":
            return ""
        if self.no_change:
            if [g["id"] for g in self.goals_before] != [g["id"] for g in self.goals_after]:
                return "reorders the pending goals; it neither closes a goal nor creates one"
            return "neither closes a goal nor creates one"
        acted, produced, _ = self.focus()
        if not acted:
            return ""
        if len(acted) > 1 and len(self.runs) > 1:
            # Lean ran this once per goal (after `<;>`, inside `all_goals`, ...): say what
            # each run did, not just how many goals there were.
            said = []
            for i, (before, after) in enumerate(self.runs[:MAX_RUNS_SHOWN], 1):
                gone = [g for g in before if g["id"] not in {a["id"] for a in after}]
                new = [g for g in after if g["id"] not in {b["id"] for b in before}]
                tag = f" (case {gone[0]['tag']})" if gone and gone[0].get("tag") else ""
                what = self._describe(gone, new, in_list=True) if gone else "closes no goal and creates none"
                said.append(f"run {i}{tag}: {what}")
            rest = self.runs[MAX_RUNS_SHOWN:]
            if rest:  # `repeat` ends on a run that changes nothing
                idle = sum({g["id"] for g in before} == {g["id"] for g in after} for before, after in rest)
                others = "the other run" if len(rest) == 1 else f"the other {len(rest)} runs"
                said.append(f"{others} {'changes' if len(rest) == 1 else 'change'} nothing" if idle == len(rest) else
                            others + (f", {idle} of which {'changes' if idle == 1 else 'change'} nothing," if idle else "")
                            + f" {'is' if len(rest) == 1 else 'are'} not listed here")
            return f"is run {len(self.runs)} times, on different goals: " + "; ".join(said)
        if len(self.runs) > 1 and len(acted) == 1 and all(
                any(g["id"] in {a["id"] for a in after} for g in later_before)
                for (_, after), (later_before, _) in zip(self.runs, self.runs[1:])):
            # `iterate 6 apply Or.inr`: each run works on the goal the run before left. Told as
            # one change it reads as if a single `apply Or.inr` did all of it. `repeat` ends on
            # a run that changes nothing; what the runs did is what the last one before it left.
            def changed(run) -> bool:
                return [g["id"] for g in run[0]] != [g["id"] for g in run[1]]

            done = [run for run in self.runs if changed(run)]
            idle = len(self.runs) - len(done)
            times = f"is run {len(self.runs)} times, each time on the goal the run before left"
            if idle:
                times += f" (the last {'one changes' if idle == 1 else str(idle) + ' change'} nothing)"
            if not done:
                return times + "; it neither closes a goal nor creates one"
            start = {g["id"] for g in done[0][0]}
            left = [g for g in done[-1][1] if g["id"] not in start]
            return times + "; taken together it " + self._describe(acted, left)
        side = self.side_goals() if len(acted) == 1 else []
        if side:
            # A rewrite with a lemma that has hypotheses leaves them as goals of their own.
            # Such a goal is a condition for the rewrite, not what the claim was turned into.
            main = [g for g in produced if g not in side]
            left = _side_conditions(side, acted[0])
            if not main:
                return f"finishes the proof of `{_one_line(acted[0]['target'])}`, except that {left}"
            if len(main) == 1:
                return _delta(acted[0], main[0], backward_note=True) + "; " + left
        return self._describe(acted, produced)

    def tells(self) -> list[dict]:
        """The goals this step leaves that `effect` states in full: not one that it only counts ("and 2
        more"), and not one of several goals taken up together where a variable or a fact is new in it."""
        def stated(acted: list[dict], produced: list[dict]) -> list[dict]:
            return produced if len(acted) == 1 else [
                g for g in produced[:MAX_CLAIMS_SHOWN] if any(not _compare(a["hyps"], g["hyps"])[0] for a in acted)]

        acted, produced, _ = self.focus()
        if len(acted) < 2 or len(self.runs) < 2:
            return stated(acted, produced)
        return [g for before, after in self.runs[:MAX_RUNS_SHOWN]
                for g in stated([b for b in before if b["id"] not in {a["id"] for a in after}],
                                [a for a in after if a["id"] not in {b["id"] for b in before}])]

    def own_text(self) -> str:
        """The author's text for this step without the tactic steps nested in it, which
        have lines of their own. (The rules of a rewrite stay: they are the step.)"""
        text = self.text
        for k in self.children:
            if k.lean_kind != PART_KIND and k.text:
                text = text.replace(k.text, " ", 1)
        return text

    def _inner_starts(self) -> dict:
        """The goals, other than this step's own, that the tactic steps written inside it start from."""
        own = {g["id"] for g in self.goals_before}
        made = {g["id"] for k in self.children if not k.no_change and k.goals_before for g in k.focus()[1]}
        starts = {}
        for k in self.children:
            first = (k.focus()[0] if k.goals_before and not k.no_change else [])[:1]
            if len(k.runs) > 1:
                # Each run's goal, unless an earlier run of the same step left it: `repeat rw [h]`
                # works on its own results, which are stages of one claim and not side goals.
                left = {a["id"] for before, after in k.runs for a in after
                        if a["id"] not in {b["id"] for b in before}}
                first = [g for before, after in k.runs for g in before
                         if g["id"] not in {a["id"] for a in after} and g["id"] not in left]
            for g in first:
                if g["id"] not in own and g["id"] not in made:
                    starts[g["id"]] = g
        return starts

    def _inner_goal(self) -> dict | None:
        """For a step with tactic steps written inside its own text: the goal those prove, where
        that is one goal other than the step's own."""
        own = {g["id"] for g in self.goals_before}
        made = {g["id"] for k in self.children if not k.no_change and k.goals_before for g in k.focus()[1]}
        starts = {}
        for k in self.children:
            first = (k.focus()[0] if k.goals_before else [])[:1]
            if len(k.runs) > 1:
                # `rw [f (by aesop)] at ⊢ h` runs its `aesop` twice, on two side goals: the
                # steps then do not "prove only" the first of them. (Not the goals a run of
                # the same step left for the next: those are stages of one claim.)
                left = {a["id"] for before, after in k.runs for a in after
                        if a["id"] not in {b["id"] for b in before}}
                first = [g for before, after in k.runs for g in before
                         if g["id"] not in {a["id"] for a in after} and g["id"] not in left]
            for g in first:
                if g["id"] not in own and g["id"] not in made:
                    starts[g["id"]] = g
        return None if len(starts) != 1 or self.no_change or not self.goals_before else next(iter(starts.values()))

    def inner_goal_note(self) -> str:
        """What the tactic steps written inside a step prove. In `have : t < 3 := Nat.mod_lt _ (by decide)`
        the `decide` proves `0 < 3`, which the step needs, and not `t < 3`, which it adds."""
        inner = self._inner_goal()
        if inner is None:
            return ""
        if _first_word(self.head) == "match":
            # `match k with | k + 1 => ...`: the one arm proves the claim in the form its
            # pattern gives it, and the names in that form are the pattern's own.
            return (f"prove the claim in the case of the one pattern written, `{_one_line(inner['target'])}` "
                    "(a name in the pattern is a new variable, even where it repeats an earlier one)")
        acted, produced, _ = self.focus()
        added = {_one_line(h["type"]) for g in produced[:1] for h in _compare(acted[0]["hyps"], g["hyps"])[0]
                 if h.get("isProp")} if acted else set()
        claim = _one_line(inner["target"])
        if _in_conv(inner):
            at = re.match(r"conv(?:_lhs|_rhs)?\s+at\s+([^\s]+)", self.head)  # `conv_rhs at h => ...`
            return (f"rewrite a part of {f'the known fact `{_shown(at[1])}`' if at else 'the claim'}: "
                    "what they work on is an expression in focus, not a claim")
        if claim in added and acted and len(produced) == 1 and _iff_direction(acted[0], produced[0]):
            # `refine ⟨fun h ↦ ?_, fun h ↦ by grind⟩`: the fact added is the assumption of the
            # direction left open, and happens to be what the other direction concludes.
            return "prove the other direction"
        if claim in added and not _compare(acted[0]["hyps"], inner["hyps"])[0]:
            # (Where they assume something of their own, as in `refine Iff.not ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩`,
            # they prove another direction that happens to end in the words of what is assumed in this one.)
            return "prove that fact"
        if acted and not produced and claim == _one_line(acted[0]["target"]):
            return ""  # the step's own claim again (`next ih _ _ =>` only renames what is known)
        if acted and len(produced) == 1 and claim == _one_line(acted[0]["target"]) != _one_line(
                produced[0]["target"]) and any(_one_line(h["type"]) == _one_line(produced[0]["target"])
                                               for h in inner["hyps"]):
            # `suffices B by tac`: the block derives the old claim from the new one. Told as
            # "prove only A, which the step needs" it reads as if A were a fact already had.
            return f"prove the earlier claim `{claim}` from the new one, which is why the new one is enough"
        return f"prove only `{claim}`, which the step needs on the way"

    def proves(self) -> tuple[str, str]:
        """What this part establishes, for its title. ("claim", a statement) or ("object", its type), where the goal asks for one;
        for steps that prove something else ("enough", ""): why a new claim is enough, ("other", ""): the other direction of an
        equivalence, ("rewrite", what they rewrite), ("several", what they do with several goals), ("step", ""): several things that
        one step needed; and ("", "") for all else."""
        goal = self.opening_goal()
        if goal is None and (self.no_change or not self.goals_before):
            goal = self.link_goal() or self._side_goal()
            if goal is None:
                return ("step" if self.synthetic and self.children else ""), ""
        if goal:
            if _in_conv(goal):
                return "rewrite", "an expression"
            return "claim" if goal.get("isProp") is not False else "object", _one_line(goal["target"])
        own, produced, _ = self.focus()
        if len(own) > 1:  # as `effect` tells it
            return "several", (f"The same steps, run {len(self.runs)} times on different goals" if len(self.runs) > 1 else
                               f"Steps that {'take up' if produced else 'finish'} {len(own)} goals at once")
        if not own:
            return "", ""
        inner = self.inner_goal_note()
        if inner.startswith("prove the earlier claim"):
            return "enough", ""
        if inner.startswith("prove the other direction"):
            return "other", ""
        if m := re.match(r"rewrite a part of the (claim|known fact)", inner):
            return "rewrite", "a part of the claim" if m[1] == "claim" else "a part of a known fact"
        if len(produced) == 1 and _one_line(own[0]["target"]) == _one_line(produced[0]["target"]):
            new, gone, _ = _compare(own[0]["hyps"], produced[0]["hyps"])
            # `have h : P := ...`: here P is proved, whatever the steps inside show of it. (Not so where a step only
            # gives a known fact another form: the steps inside `rw [show a = b by simp] at h` prove what it is rewritten with.)
            if len(new) == 1 and new[0].get("isProp") and (
                    _first_word(self.head) in _DERIVING or new[0]["name"] not in {h["name"] for h in gone}):
                return "claim", _one_line(new[0]["type"])
        if goal := self._inner_goal():  # what the step needs on the way
            return "claim" if goal.get("isProp") is not False else "object", _one_line(goal["target"])
        return "step", ""

    def _side_goal(self) -> dict | None:
        """For a link of a calc chain justified by a term with tactic steps inside it: the goal
        those prove, where it is one. It is not the link, but something the link needs."""
        if not self.synthetic:
            return None
        made = {g["id"] for k in self.children if not k.no_change and k.goals_before for g in k.focus()[1]}
        starts = {}
        for k in self.children:
            for g in (k.focus()[0] if k.goals_before and not k.no_change else [])[:1]:
                if g["id"] not in made:
                    starts[g["id"]] = g
        return next(iter(starts.values())) if len(starts) == 1 else None

    def side_proof_note(self) -> str:
        """What the steps inside a link of a calc chain prove, where that is not the link."""
        if inner := self._side_goal():
            return (f"the steps written inside it prove only `{_one_line(inner['target'])}`, which the "
                    "link needs on the way, and not the link itself")
        return "the steps written inside it prove only what the link needs on the way, and not the link itself"

    def contraposition_note(self, said: str) -> str:
        """`contrapose! h` swaps a fact and the claim for each other's negations. Told as
        "changes the fact `h` from A to B" it reads as if B followed from A."""
        words = self.head.split()
        if len(words) < 2 or words[0] not in ("contrapose", "contrapose!"):
            return ""
        name = words[1]
        if f"changes the known fact `{_shown(name)}` from" not in said:
            return ""
        simplified = " (both in simplified form)" if words[0].endswith("!") else ""
        return (f"; this is a contraposition: the new `{_shown(name)}` is the negation of the earlier "
                f"claim and the new claim is the negation of the earlier `{_shown(name)}`{simplified}; "
                f"the earlier `{_shown(name)}` is no longer known")

    def closing_fact_note(self) -> str:
        """`rwa [...]` rewrites and then closes what is left with a known fact. The lines
        of its rewrites end on a claim that "suffices", and nothing says it was proved."""
        if _first_word(self.head) != "rwa" or not self.children or self.no_change or not self.goals_before:
            return ""
        acted, produced, _ = self.focus()
        last = self.children[-1]
        if len(acted) != 1 or produced or last.no_change or not last.goals_before:
            return ""
        left = last.focus()[1]
        if len(left) != 1:
            return ""
        claim = _one_line(left[0]["target"])
        fact = next((h for h in left[0]["hyps"] if h.get("isProp") and _one_line(h["type"]) == claim), None)
        if fact is None:
            return f"; after its rewrites `rwa` closes what is left, `{claim}`, with a fact already known"
        return (f"; after its rewrites what is left, `{claim}`, is the known fact "
                f"`{_shown(fact['name'])}`, and `rwa` closes it with that")

    def side_goals(self) -> list[dict]:
        """Goals this step produced that are side conditions of a rewrite rule. Lean's `rw`
        puts the rewritten goal first and the hypotheses of the rule it used after it."""
        if self.no_change or not self.goals_before:
            return []
        produced = self.focus()[1]
        if self.rule_of_rewrite:
            return produced[1:]
        if _first_word(self.text) not in REWRITERS:
            return []
        if not self.children:  # a single rule: the step's own goals are that rule's
            return produced[1:]
        ids = {g["id"] for c in self.children if c.rule_of_rewrite for g in c.side_goals()}
        return [g for g in produced if g["id"] in ids]

    def _describe(self, acted: list[dict], produced: list[dict], in_list: bool = False) -> str:
        """The effect of one run: the goals it took up and the goals it left in their place."""
        claim = _one_line(acted[0]["target"])
        named = tuple(sorted(_introduced(self.own_text()))) if self.kind == "step" else ()
        if len(acted) > 1:
            if not produced:
                return f"finishes {len(acted)} goals at once: {_claims(acted)}"
            return (f"takes up {len(acted)} goals at once ({_claims(acted)}) and leaves "
                    f"{len(produced)} in their place ({_claims(produced)})")
        if not produced:
            if _in_conv(acted[0]):
                if _first_word(self.head) == "equals":
                    # `equals 2 ^ 9 => norm_num`: the new expression is in the step's text, and
                    # the steps inside prove that it equals the old one.
                    return f"puts the expression it names in the place of what was in focus, `{claim}`"
                return (("this block as a whole" if self.children else "this step")
                        + f" ends the rewriting of what was in focus, `{claim}`")
            if _asks_for_object(acted[0]):
                if self.children:
                    return f"this block as a whole gives the element of `{claim}` that is asked for"
                return (f"gives the element of `{claim}` that is asked for"
                        + ("; Lean records no intermediate steps for it" if self.automation else ""))
            if self.children:
                return f"this block as a whole proves `{claim}`"
            if self.automation:
                return f"proves `{claim}` outright; Lean records no intermediate steps for it"
            return f"finishes the proof of `{claim}`"
        if len(produced) == 1:
            said = _delta(acted[0], produced[0], backward_note=not in_list, named=named)
            direction = _iff_direction(acted[0], produced[0])
            return said + ("; " + direction if direction else "")
        parts = []
        for i, goal in enumerate(produced, 1):
            tag = f"case {goal['tag']}: " if goal.get("tag") else ""
            parts.append(f"({i}) {tag}{_delta(acted[0], goal, backward_note=False, named=named)}")
        return f"splits this into {len(produced)} goals, each to be proved separately: " + "; ".join(parts)

    def opening_goal(self) -> dict | None:
        """The goal the steps inside this node set out to prove, when that is the node's
        own single goal (a tactic proof, a case, a calc), and not for a step such as
        `have h : P := by ...`, whose inner steps prove something else."""
        if self.no_change or not self.goals_before:
            return None
        own, produced, _ = self.focus()
        return own[0] if len(own) == 1 and not produced else None

    def link_goal(self) -> dict | None:
        """For a link of a calc chain justified by a tactic block and nothing else
        (`_ = c := by ...`): the goal Lean records for that block, which is the relation
        the link states. None where the block is only part of the justification, since
        its goal is then some side condition and not the link."""
        if not (self.synthetic and self.children):
            return None
        first, last = self.children[0], self.children[-1]
        at = self.text.find(first.text)
        if at < 0 or not _NOTHING_BUT_STEPS.search(self.text[:at]) or not self.text.rstrip().endswith(last.text.rstrip()):
            return None
        acted = [] if first.no_change or not first.goals_before else first.focus()[0]
        return acted[0] if len(acted) == 1 else None

    def induction_fact(self) -> dict | None:
        """For `induction h ...` where `h` is a known fact of the goal (`h : n < m`) and
        not a variable: that hypothesis. Such an induction runs over the ways the fact
        can hold; read as an induction on `n` it becomes a different argument."""
        match = _INDUCTION_RE.match(self.text)
        if not match or self.no_change or not self.goals_before:
            return None
        acted = self.focus()[0]
        if len(acted) != 1:
            return None
        # The last hypothesis of that name is the one the author's `h` refers to.
        hyp = next((h for h in reversed(acted[0]["hyps"]) if h["name"] == match.group(1)), None)
        return hyp if hyp and hyp.get("isProp") else None

    def exact(self, base: dict | None = None) -> list[dict]:
        """This sub-proof read out step by step, built from Lean's goals by the fixed
        rules of `effect` alone. No model writes or rewords any of it, so it is stiff,
        but it says nothing about a step that Lean's goals do not show.

        Each item is {"lean": the step as written, "text", "steps": [id], "depth"}.
        A nested sub-proof gets one line here and its own reading where it is shown."""
        items: list[dict] = []

        noted: set[str] = set()  # arithmetic this part has already explained

        def say(text: str) -> None:
            items.append({"lean": "", "steps": [self.id], "depth": 0,
                          "text": text + _notes(text, self.traps, noted, self.names)})

        opening = self.opening_goal()
        own, produced = ([], []) if self.no_change or not self.goals_before else self.focus()[:2]
        if opening:
            # The steps inside prove this node's own goal: a tactic proof, a case, a calc.
            # `base` is the goal the whole proof opened with, stated above this part.
            fact = self.induction_fact()
            note = _induction_note(fact, self.text) if fact else ""
            # `exact ⟨_, d.adj, by ext <;> rfl⟩` as a part of its own: the step closes the
            # goal stated here, and the steps written inside it prove one piece of it.
            piece = self.inner_goal_note() if self.kind == "step" else ""
            if not piece and self.kind == "step" and len(self._inner_starts()) > 1                     and _first_word(self.head) in ("exact", "refine", "apply", "use", "exists"):
                # `refine f ?_ (by norm_num) (by norm_num)`: the step closes the goal stated,
                # and the steps set out below it prove several other things on the way.
                piece = ("prove other things, which the step needs on the way; each is stated "
                         "where it is proved")
            say(_goal_line(opening, base, "Besides what the proof started with: ", self.came_from)
                + (" T" + note[1:] + "." if note else "")
                + (f" The steps written inside this step {piece}." if piece else ""))
        elif self.kind == "proof":
            if self.defines:
                say("This is a definition, not a proof. Lean records goals only for the tactic "
                    "blocks inside it. They are read out below, each with its own goal: each proves "
                    "one thing the definition needs at that place, and they are not parts of one "
                    "argument.")
            else:
                say("This proof is written as a term, not as a sequence of tactic steps. Lean records "
                    "goals only for the tactic blocks inside the term. They are read out below, each "
                    "with its own goal, and are not the whole argument.")
        elif len(own) == 1:
            # E.g. `have h : P := ...`: the step changes one goal, and the steps written
            # inside it prove something else, which need not be all of `P`.
            # Where the inner steps rewrite inside `conv`, or derive the old claim from the new
            # one (`suffices P by ...`), say so here too: set out apart, they read like more
            # steps towards the goal.
            inner = self.inner_goal_note()
            if inner.startswith("rewrite a part of "):
                say(f"This step as a whole {self.effect()}. Below are the steps written inside it. "
                    f"They {inner}.")
            else:
                say(f"This step as a whole {self.effect()}. Below are the tactic steps written inside "
                    "it, each block with the goal Lean records for it."
                    + (f" They {inner}." if inner.startswith("prove the earlier claim") else ""))
        elif own:
            say(f"This block {self.effect()}.")  # e.g. a bullet after `<;>`, run on each goal
        # Otherwise (a link of a calc chain) the goal of the steps is stated when they start.
        self._exact_steps(items, 0, opening, {opening["id"]: _one_line(opening["target"])} if opening else {}, base, noted)
        return items

    def _exact_steps(self, items: list[dict], depth: int, outer: dict | None, told: dict[str, str],
                     base: dict | None, noted: set[str]) -> None:
        """`outer` is the goal this block started from, if the reading has stated one;
        `told` holds the goals it has stated, each with its claim, so that it says so when a step turns to another.
        `base` is the goal the whole proof opened with, when this is a part of that proof."""
        expected = outer["id"] if outer else None  # the goal the next step is expected to continue
        for c in self.children:
            lean = c.head.split("\n")[0]
            # The step goes on: over further lines, or (`rw [` before rules on lines of
            # their own) inside a bracket that this line leaves open.
            if "\n" in c.head or sum((ch in _OPENING) - (ch in _CLOSING) for ch in lean) > 0:
                lean += " …"
            goal = None
            if c.synthetic and ":=" not in c.text:
                # `calc a` before `_ ≤ b := ...`: only the term the chain sets out from.
                body = "the expression the calc chain starts from; there is nothing to prove for it"
                prefix = ""
            elif c.synthetic:
                body = "one link of the calc chain, as the author wrote it"
                link = c.link_goal()
                if link:
                    # Without this a reader has to work out what `_ ↔ t = 0` stands for.
                    body += f"; the steps written for it prove `{_one_line(link['target'])}`"
                else:
                    # A link justified by a term: Lean keeps no goal for it, but the extractor
                    # records the relation it elaborated the link to. (Not in older traces.)
                    if c.states:
                        body += f"; it states `{c.states}`"
                    if not c.children:
                        body += "; Lean records no goals for it"
                    else:
                        # `_ < b := lt_add_of_pos_right _ (by positivity)`: the steps prove an
                        # argument of the lemma, not the relation the link states.
                        body += "; " + c.side_proof_note()
                prefix = ""
            else:
                acted, produced, _ = c.focus()
                goal = acted[0] if len(acted) == 1 else None
                body = c.effect() or "Lean records no goals for this step"
                fact = c.induction_fact()
                if fact:
                    body += "; " + _induction_note(fact, c.text)
                prefix = ""
                claim = _one_line(goal["target"]) if goal else ""
                # `trans f ?a` leaves `x = f ?a` to be proved, and a step on another goal then settles
                # what `?a` is. From there on the claim reads otherwise, with no step that changed it.
                filled = goal is not None and told.get(goal["id"], claim) != claim
                if goal and not c.no_change and (goal["id"] != expected or filled):
                    # The step turns to another goal. If the reading has not stated that goal
                    # (a case of an induction, the side goal of a `have`), state it first,
                    # unless the step's own line will: a nested sub-proof opens with its goal,
                    # and a step that closes a goal names the claim it closes.
                    line = (_goal_line(goal, outer) if outer else
                            _goal_line(goal, base, "Besides what the proof started with: "))
                    # (A `have` set out as a part of its own opens with what it adds, not
                    # with this goal: only a part that proves its own goal restates it.)
                    # (Nor does a line that gives a hypothesis its new name, as after
                    # `case inl h =>`: the step below will use that name.)
                    restates = (c.is_subproof and c.opening_goal() is not None) or (
                        not produced and outer is not None and "New here" not in line
                        and "is now shown as" not in line)
                    if filled and restates:
                        body += "; what was left open in this claim has been filled in since"
                    elif filled:
                        line = _goal_line(goal, goal) + " What was left open in this claim has been filled in since."
                    if restates or goal["id"] in told and not filled:
                        prefix = _case(goal, ": ")
                    else:
                        items.append({"lean": "", "steps": [c.id], "depth": depth,
                                      "text": line + _notes(line, self.traps, noted, self.names)})
                    told[goal["id"]] = claim
            if not c.synthetic:
                body += c.contraposition_note(body) + c.closing_fact_note()
            if c.own_use:
                body += (f"; `{c.own_use}` here is the theorem being proved itself, used on other "
                         "values (a recursive use)")
            # The facts the author's text refers to by name, as they stand at this point: a
            # fact may have been rewritten since it was introduced (`hnm : n < m`, by now
            # `hnm : m ! < m !`), and a reader who does not see that tells the step wrongly.
            # A step may act on several goals (run once on each, or `exacts [...]` closing
            # four), and a fact of one name need not say the same in all of them.
            if c.synthetic:
                # A link of a calc chain: what is known is what the calc step itself has before
                # it, which may be more, or stated otherwise, than where the block began.
                own = [] if self.no_change or not self.goals_before else self.focus()[0]
                sources, each = [own[0] if len(own) == 1 else outer], "goal"
            elif len(c.runs) > 1:
                sources, each = [next((g for g in before if g["id"] not in {a["id"] for a in after}),
                                      (before or [None])[0]) for before, after in c.runs], "run"
            else:
                sources, each = (c.focus()[0] or c.goals_before[:1] or [None]), "goal"
            sources = [g for g in sources if g is not None]
            source = sources[0] if sources else None

            def described(name: str) -> bool:
                # "changes the known fact `h` from A to B" has said what `h` is. Not so "adds
                # `hz : ...`; the earlier `hz` is now shown as `hz✝`": the `hz` the text uses
                # is the earlier one, and its statement is not on the line.
                shown = _shown(name)
                return (f"`{shown}`" in body or f"`{shown} : " in body) \
                    and f"the earlier `{shown}` is now shown as" not in body

            facts = [] if source is None or c.kind != "step" else [
                f for f in named_facts(c.own_text(), source) if not described(f["name"])]
            if facts:
                listed = ", ".join(_as_it_stands(f, sources, c.own_text(), each)
                                   for f in facts[:MAX_FACTS_NAMED])
                more = f" and {len(facts) - MAX_FACTS_NAMED} more" if len(facts) > MAX_FACTS_NAMED else ""
                if c.rule_of_rewrite and c.text.strip().removeprefix("←").strip(" ,") == facts[0]["name"]:
                    body += f"; the rule is the known fact {listed}"  # `rw [hm]`: the rule is `hm` itself
                else:
                    body += (f"; the {'link' if c.synthetic else 'step'} names the known fact"
                             f"{'s' if len(facts) > 1 else ''} {listed}{more}")
            if c.is_subproof:
                body += (" (the steps of every run are set out together, separately below)"
                         if len(c.runs) > 1 else " (its steps are set out separately below)")
            if not prefix:
                body = body[:1].upper() + body[1:]
            nested = bool(c.children) and not c.is_subproof
            # Say that the indented lines are inside this step, not further steps after it.
            said = prefix + body + "."
            notes = _notes(said, self.traps, noted, self.names)  # last, so that "it" still reads as the step
            inside = ""
            if nested:
                proves = "" if c.synthetic else c.inner_goal_note()
                inside = " The steps inside it" + (
                    f" {proves}{'; they follow.' if notes else ':'}" if proves
                    else (" follow." if notes else ":"))
            items.append({"lean": lean, "steps": [c.id], "depth": depth, "text": said + inside + notes})
            if nested:
                c._exact_steps(items, depth + 1, goal or outer, told, base, noted)
            if not c.synthetic and not c.no_change:
                stated = c.tells()
                told.update((g["id"], _one_line(g["target"])) for g in stated)
                expected = produced[0]["id"] if len(produced) == 1 == len(stated) else None

    def to_json(self, verified: bool = True, base: dict | None = None, headings=None) -> dict:
        """`headings`: what gives the proof principles of a part of the proof, from `principles.headings`."""
        acted, produced, untouched = self.focus()
        exact = self.exact(base) if self.is_subproof and verified else []
        if self.kind == "proof":
            base = self.opening_goal()  # parts of the proof state their goals relative to it
        return {
            "id": self.id,
            "effect": self.effect(),
            # Only for proofs Lean accepted: an unfinished step would be read as finished.
            "exact": exact,
            # The proof principle of each set of steps, to stand above the line it begins with.
            "headings": headings(self, exact) if headings and exact else [],
            "unchanged": self.no_change,
            "kind": self.kind,
            "leanKind": self.lean_kind,
            "label": self.label,
            "head": self.head,
            "text": self.text,
            "isSubproof": self.is_subproof,
            "isLeaf": self.is_leaf,
            "line": self.start[0],
            "acted": acted,
            "produced": produced,
            "untouched": untouched,
            "synthetic": self.synthetic,
            "automation": self.automation,
            "lemmas": self.lemmas,
            "children": [c.to_json(verified, base, headings) for c in self.children],
        }


def _one_line(text: str) -> str:
    """A formula Lean printed over several lines, on one. In a `do` block the line breaks
    separate the statements: joined by spaces, `do let b ← mb` and `f b a` would read as
    one statement, so those breaks become `;`."""
    if "do\n" not in text:
        return " ".join(text.split())
    out: list[str] = []
    blocks: list[list] = []  # for each `do` block we are in: [indent of its statements, one seen]
    opens = False  # the line before ended in `do`
    for raw in text.split("\n"):
        line = " ".join(raw.split())
        if not line:
            continue
        indent = len(raw) - len(raw.lstrip())
        if opens:
            blocks.append([indent, False])
        while blocks and indent < blocks[-1][0]:
            blocks.pop()
        another = bool(blocks) and indent == blocks[-1][0] and blocks[-1][1]
        if blocks and indent == blocks[-1][0]:
            blocks[-1][1] = True
        out.append(("; " if another else " " if out else "") + line)
        opens = bool(re.search(r"(?<![\w.'])do$", line))  # `=> do`, and `(do` on a line of its own
    return "".join(out)


MAX_FACTS_NAMED = 6


def _numbers(found: list[int]) -> str:
    return str(found[0]) if len(found) == 1 else ", ".join(map(str, found[:-1])) + f" and {found[-1]}"


def _as_it_stands(fact: dict, goals: list[dict], text: str, each: str) -> str:
    """A fact a step names, with its statement: one statement, or, where the step acts on
    several goals in which the fact of that name says different things, each with the
    goals (or runs) it holds in."""
    says: dict[str, list[int]] = {}
    for i, goal in enumerate(goals, 1):
        there = next((f for f in named_facts(text, goal) if f["name"] == fact["name"]), None)
        if there is not None:
            says.setdefault(_one_line(there["type"]), []).append(i)
    name = _shown(fact["name"])
    if len(says) <= 1:
        return f"`{name} : {_one_line(fact['type'])}`"
    return f"`{name}` (" + ", ".join(
        f"`{statement}` in {each}{'s' if len(found) > 1 else ''} {_numbers(found)}"
        for statement, found in says.items()) + ")"
# Tactics whose whole text introduces names, and those that introduce names before `:=`
# or after `with`.
_ONLY_INTRODUCE = {"intro", "intros", "rintro", "ext", "funext", "by_contra", "by_contra!", "push_neg"}
_INTRODUCE_BEFORE_ASSIGN = {"have", "replace", "obtain", "set", "let", "suffices", "rsuffices", "choose"}
_INTRODUCE_AFTER_WITH = {"rcases", "cases", "induction", "by_cases", "match", "generalize"}


def _introduced(text: str) -> set[str]:
    """Names a step's own text brings in. Where such a name is also the name of a fact
    known before, the text means the new one."""
    names = set()
    for binders in re.findall(r"(?:\bfun|λ)\s+([^=↦]*)(?:=>|↦)", text):
        names.update(_ANY_NAME_RE.findall(binders))
    word = _first_word(text)
    if word in _ONLY_INTRODUCE:
        names.update(_ANY_NAME_RE.findall(text))
    elif word in _INTRODUCE_BEFORE_ASSIGN:
        names.update(_ANY_NAME_RE.findall(text.split(":=")[0]))
    elif word in _INTRODUCE_AFTER_WITH:
        names.update(_ANY_NAME_RE.findall(text.partition(" with")[2]))
        if word == "by_cases":
            names.update(_ANY_NAME_RE.findall(text.split(":")[0]))
    return names


def _binders(text: str) -> set[str]:
    """The names bound by `fun x y =>` inside a text."""
    names: set[str] = set()
    for binders in re.findall(r"(?:\bfun|λ)\s+([^=↦]*)(?:=>|↦)", text):
        names.update(_NAME_RE.findall(binders))
    return names


def _used_part(text: str) -> str | None:
    """Where a step's text has one part that brings names in and another that uses what is
    known, the part that uses it: in `rcases f hs with hs | hs` the `hs` before `with` is
    the fact known already, whatever the pattern after it is called; likewise the body of
    `have : P := f this` and the term of `suffices P from f h`. None if there is no such split."""
    word = _first_word(text)
    if word in _INTRODUCE_AFTER_WITH and " with" in text and word != "by_cases":
        return text.partition(" with")[0]
    if word in _INTRODUCE_BEFORE_ASSIGN:
        # `have h : T := body`: only what stands before the colon is brought in; the statement
        # `T` and the body use what is known. Without a statement, what follows `:=`.
        depth, colon = 0, -1
        for i, ch in enumerate(text):
            depth += (ch in "([{⟨") - (ch in ")]}⟩")
            if ch == ":" and depth == 0 and text[i + 1:i + 2] != "=":
                colon = i
                break
        assign = text.find(":=")
        if colon >= 0 and (assign < 0 or colon < assign):
            used = text[colon + 1:]
        elif assign >= 0:
            used = text[assign + 2:]
        elif word in ("suffices", "rsuffices"):
            used = text.partition(" ")[2]  # `suffices P from f h`: nothing is named but `this`
        else:
            return None
        return used.partition(" with")[0] if word == "set" else used  # `set x := e with hx`
    return None


def named_facts(text: str, goal: dict) -> list[dict]:
    """The known facts of `goal` that the text of a step refers to by name, in the order
    it names them. `h.2` and `h.symm` name `h`."""
    facts = {h["name"]: h for h in goal["hyps"] if h.get("isProp") and "✝" not in h["name"]}
    used = _used_part(text)
    introduced = _introduced(text) if used is None else _binders(used)
    text = text if used is None else used
    found: list[dict] = []
    for token in _NAME_RE.findall(text):
        name = token.split(".")[0]
        if name in facts and name not in introduced and facts[name] not in found:
            found.append(facts[name])
    return found


# These get a new fact, also where it takes the name of a known one, which others only give another form.
_DERIVING = {"have", "haveI", "replace", "obtain", "rcases", "apply", "specialize", "suffices"}
# `:= by` and at most a comment before the first step: the steps are the whole proof of what stands before.
_NOTHING_BUT_STEPS = re.compile(r":=\s*(?:by\b)?(?:\s|--[^\n]*\n|/-.*?-/)*$", re.S)
_INDUCTION_RE = re.compile(r"induction'?\s+([A-Za-z_][\w'!?]*)(?=\s|$)")


def _induction_note(fact: dict, step: str) -> str:
    # `induction h using closure_induction`: its cases are those of the theorem named, not of a definition.
    rule = re.match(r"induction'?\s+\S+\s+using\s+([^\s,;()\[\]]+)", step)
    cases = f"by the cases of the rule `{rule[1]}`" if rule else "over the ways Lean's definition lets that fact hold"
    return (f"the induction is over the known fact `{_shown(fact['name'])} : {_one_line(fact['type'])}` "
            f"itself ({cases}), not over a variable")


# Mathlib writes every limit as `Tendsto f l₁ l₂`. What the two filters say is fixed by
# their definitions, and a reader (or a model) who does not know them takes
# `Tendsto f atTop atTop` for a statement of convergence. So a line that shows such a
# formula also says what it means. Only for the filters listed here; any other is left alone.
_TENDSTO_RE = re.compile(r"(?<![\w.])(?:Filter\.)?Tendsto(?= )")
_OPENING, _CLOSING = "([{⟨", ")]}⟩"


def _arguments(text: str, at: int, count: int) -> list[str] | None:
    """The next `count` arguments of an application, from position `at`: each a bracketed
    group or an unbroken word. None if there are not that many."""
    found = []
    for _ in range(count):
        while at < len(text) and text[at] == " ":
            at += 1
        start, depth = at, 0
        while at < len(text):
            ch = text[at]
            if ch in _OPENING:
                depth += 1
            elif ch in _CLOSING:
                if depth == 0:
                    break  # the application itself sits inside brackets, which close here
                depth -= 1
                if depth == 0:
                    at += 1
                    break
            elif ch in " ," and depth == 0:
                break
            at += 1
        if at == start or depth:
            return None
        found.append(text[start:at])
    return found


def _limit(filter_: str, of_argument: bool) -> str | None:
    name = filter_.removeprefix("Filter.")
    if name == "atTop":
        return ("its argument tends to infinity" if of_argument else
                "tends to infinity (it eventually stays above every bound; this is not convergence to a number)")
    if name == "atBot":
        return ("its argument tends to minus infinity" if of_argument else
                "tends to minus infinity (it eventually stays below every bound; this is not convergence to a number)")
    at_point = re.fullmatch(r"\((?:𝓝|nhds) ([^`]+)\)", filter_)
    if at_point:
        point = at_point.group(1)
        return f"its argument tends to `{point}`" if of_argument else f"converges to `{point}`"
    return None


# Arithmetic that Lean prints like the ordinary kind and that is not. The extractor says
# which formulas contain it (`traps`); a line that quotes such a formula says so too.
TRAP_NOTES = {
    "natDiv": "A `/` between natural numbers, here and below, rounds down (`7 / 2 = 3`).",
    "natSub": "A `-` between natural numbers, here and below, stops at 0 (`2 - 5 = 0`).",
    "intDiv": "A `/` between integers, here and below, gives an integer (it rounds).",
    # A formula with a `-`, none of it between natural numbers, in a part that has the note above.
    "otherSub": ("Not every `-` in this part is of that kind: in a formula of this line it stands "
                 "between numbers of another kind (after `↑`, say), where the note above does not apply."),
    # Where one formula has a `/` that rounds and one that divides exactly (see `quoted_traps`).
    "mixedDiv": ("Not every `/` here is of that kind: a formula has one that rounds and one that "
                 "divides exactly (between rationals or reals). An `↑` marks a number carried over "
                 "into another kind of number, and the printed formula does not say which kind."),
    "natSqrt": ("`k.sqrt`, here and below, is the natural-number square root of `k`: the largest natural "
                "number whose square is at most `k`. It is not the real root `√k`."),
    "natPred": "`pred`, here and below, is the predecessor of a natural number: `n - 1`, and `0` for `n = 0`.",
    # Read off the formula as printed: `?a`, `?m.192`, and not the `?` of `l[i]?` or `head?`.
    "open": "A name that begins with `?` stands for something left open here; it is filled in later in the proof.",
    # Read off the formula as printed: a divisor that is `0`, `↑0`, or a product starting with it.
    "divZero": ("A division by `0` is written in this part. Lean gives it a value: for natural, "
                "integer, rational and real numbers `x / 0 = 0`. It is not undefined, as it is on paper."),
    # Read off the formula as printed.
    "average": ("`⨍`, here and below, is an average: the integral, divided by the measure of the whole space (or of the "
                "set named after `in`). It is not the integral itself. Where that measure is 0 or infinite, it is 0."),
}
# How the formula shows it. The extractor also finds what Lean leaves out in print (a proof, `⋯`, or an argument it does
# not mention), and a note on a sign that is nowhere to be seen only puzzles the reader.
_TRAP_SIGNS = {"natDiv": "/", "intDiv": "/", "otherDiv": "/", "natSub": "-", "natSqrt": "sqrt", "natPred": "pred"}
_DIVISION_BY_ZERO_RE = re.compile(r"/ ↑?0(?![\d.])|/ \(↑?0 \* ")
_LEFT_OPEN_RE = re.compile(r"(?<![\w\])}⟩✝'!?.])\?[^\W\d]\w*")


def _hidden_kinds(traps) -> list[str]:
    """`3 ^ m = -1` in the integers modulo n: Lean prints it without a word on what kind of number it is about."""
    of: dict[str, list[str]] = {}
    for trap in traps:
        _, relation, kind = (_one_line(part) for part in trap.split("\t"))
        of.setdefault(kind, []).append(f"`{relation}`")
    said = []
    for kind, relations in of.items():
        modulo = re.fullmatch(r"ZMod (.+)", kind)
        also = ""
        if modulo:
            n = modulo[1]
            also = f", the integers modulo `{n[1:-1] if n.startswith('(') and n.endswith(')') and n.count('(') == 1 else n}`"
        elif below := re.fullmatch(r"Fin (\w+|\(\w+ \+ \d+\))", kind):
            also = f", whose sums and products are taken modulo `{below[1].strip('()')}`"
        what = f"{', '.join(relations[:-1])} and {relations[-1]} are statements" if relations[1:] else f"{relations[0]} is a statement"
        said.append(f"{what} about elements of `{kind}`{also}, not about ordinary numbers.")
    return said


def _as_shown(trap: str, text: str) -> str:
    """A trap of a hidden kind with its relation as a formula quoted in `text` has it, "" where none does: it can stand
    in a proof that Lean leaves out (`⋯`), and a bound variable can go by another name there (`1 i_1 = 0` for `1 i = 0`)."""
    before, relation, kind = trap.split("\t")
    pattern = re.sub(r"[^\W\d][\w'✝]*|\d+|\s+|.", lambda m: r"\s+" if m[0].isspace() else re.escape(m[0])
                     + (r"(?:_\d+)?" if m[0][0].isalpha() else ""), _one_line(relation))
    shown = re.search(r"(?<![\w.'])" + pattern + r"(?![\w'])", " ".join(re.findall(r"`([^`]+)`", text)))
    return "\t".join((before, shown[0], kind)) if shown else ""


def _trap_table(root: "Node") -> dict[str, set[str]]:
    """For each formula in the goals of a proof, what the extractor found in it. A text
    that Lean printed for two different formulas keeps only what both contain, so that
    nothing is said of a formula that is not true of it."""
    table: dict[str, set[str]] = {}

    def add(text: str, traps) -> None:
        key = _one_line(text)
        table[key] = table[key] & set(traps or ()) if key in table else set(traps or ())

    for n in root.walk():
        if n.states:
            add(n.states, n.states_traps)  # a calc link Lean keeps no goal for
        for g in n.goals_before + n.goals_after:
            add(g["target"], g.get("traps"))
            for h in g["hyps"]:
                add(h["type"], h.get("traps"))
    return table


def quoted_traps(text: str, table: dict[str, set[str]]) -> set[str]:
    """The kinds of look-alike arithmetic in the formulas that `text` quotes."""
    found: set[str] = set()
    for code in re.findall(r"`([^`]+)`", text):
        formula = re.sub(r"^[^:()]+ : ", "", code)  # a fact is quoted as `h : formula`
        for kinds in (table.get(code, set()), table.get(formula, set())):
            kinds = {kind for kind in kinds if _TRAP_SIGNS.get(kind, "") in formula}
            found |= kinds - {"otherDiv"}
            if "otherDiv" in kinds and kinds & {"natDiv", "intDiv"}:
                found.add("mixedDiv")
        if _DIVISION_BY_ZERO_RE.search(code):
            found.add("divZero")
        if _LEFT_OPEN_RE.search(formula):
            found.add("open")
        if "⨍" in code:
            found.add("average")
    return found


def meant_in(code: str, table: dict[str, set[str]]) -> tuple[set[str], list[tuple[str, str]]]:
    """What one formula does not show by itself: the look-alike arithmetic in it (`natDiv`, ...), and each relation
    in it that is about another kind of number than it seems (`↑d = 1` in `ZMod p`), with that kind."""
    text = f"`{code}`"
    found = quoted_traps(text, table)
    shown = [_as_shown(trap, text) for trap in sorted(found) if trap.startswith("hidden\t")]
    return {trap for trap in found if "\t" not in trap}, [tuple(s.split("\t")[1:]) for s in shown if s]


def _notes(text: str, table: dict[str, set[str]], noted: set[str], names: frozenset = frozenset()) -> str:
    """What the notation quoted in `text` means where it is not what it looks like: the
    limit formulas, and the arithmetic in `table`. To follow `text`; "" if nothing applies.
    Each kind of arithmetic is explained once in a part: `noted` holds those already done.
    `names`: what is called something in this proof."""
    found = quoted_traps(text, table)
    hidden = {trap: shown for trap in found - noted if trap.startswith("hidden\t") and (shown := _as_shown(trap, text))}
    found = {trap for trap in found if not trap.startswith("hidden\t") or trap in hidden or trap in noted}
    if "natSub" in noted | found and "otherSub" not in noted:
        # The note on natural-number `-` holds "here and below", and a later formula may
        # subtract numbers of another kind (after `zify`, say): the note is not about that one.
        for code in re.findall(r"`([^`]+)`", text):
            formula = re.sub(r"^[^:()]+ : ", "", code)
            kinds = table.get(formula, table.get(code))
            if kinds is not None and "natSub" not in kinds and re.search(r"\S - \S", formula):
                found.add("otherSub")
    arithmetic = " ".join([*(note for kind, note in TRAP_NOTES.items() if kind in found - noted),
                           *_hidden_kinds(hidden[trap] for trap in sorted(hidden))])
    noted |= found
    limits = _limit_notes(text, names)
    if not arithmetic:
        return limits
    return (limits or " Notation:") + " " + arithmetic


def _unbracketed(text: str) -> str:
    """`text` without one pair of brackets around all of it."""
    text = text.strip()
    if text.startswith("("):
        depth = 0
        for i, ch in enumerate(text):
            depth += (ch == "(") - (ch == ")")
            if depth == 0:
                return text[1:-1].strip() if i == len(text) - 1 else text
    return text


def _iff_sides(claim: str) -> tuple[str, str] | None:
    """The two sides of a claim that is an equivalence `A ↔ B` as a whole. None for
    anything else: `∀ x, A ↔ B`, a chain of several ↔, an ↔ inside brackets."""
    if re.match(r"(fun|λ|∀|∃|∑|∏) ", claim):
        return None
    depth, at = 0, []
    for i, ch in enumerate(claim):
        if ch in _OPENING:
            depth += 1
        elif ch in _CLOSING:
            depth -= 1
        elif depth == 0 and ch == ",":
            if not at:
                return None  # a binder in front reaches over the ↔: `∀ x, A ↔ B`
            break  # a binder on the right side: what follows is inside it
        elif depth == 0 and claim.startswith(" ↔ ", i):
            at.append(i)
    if len(at) != 1:
        return None
    return _unbracketed(claim[:at[0]]), _unbracketed(claim[at[0] + 3:])


def _iff_direction(before: dict, after: dict) -> str:
    """Where a step turns an equivalence into one goal that assumes one side and asks for
    the other, only that direction is left: the step has itself proved the other one
    (as in `refine ⟨proof of one direction, fun h => ?_⟩`). Say so, or the reader sees an
    "if and only if" become a one-way claim without a word."""
    sides = _iff_sides(_one_line(before["target"]))
    if not sides:
        return ""
    new = {_unbracketed(_one_line(h["type"])) for h in _compare(before["hyps"], after["hyps"])[0]
           if h.get("isProp")}
    goal = _unbracketed(_one_line(after["target"]))
    for assumed, wanted in (sides, sides[::-1]):
        if goal == wanted and assumed in new:
            return (f"of the equivalence this leaves the direction from `{assumed}` to `{wanted}`; "
                    f"the other direction, from `{wanted}` to `{assumed}`, is proved by this step itself")
    return ""


def _limit_notes(text: str, names: frozenset = frozenset()) -> str:
    """What the limit formulas quoted in `text` mean, to follow it; "" if it quotes none. The function is called
    `f` there, unless the proof has another `f`."""
    quoted = re.findall(r"`([^`]+)`", text)
    limits: dict[tuple[str, str], list[str]] = {}  # of what each is said: once is enough
    for code in quoted:
        for match in _TENDSTO_RE.finditer(code):
            if args := _arguments(code, match.end(), 3):
                limits.setdefault((args[1], args[2]), []).append(args[0])
    taken = names | {name for code in quoted for name in re.findall(r"(?<![\w.✝])[^\W\d][\w'✝]*", code)} if limits else names
    notes: list[str] = []
    for (near, value), functions in limits.items():
        source, target = _limit(near, True), _limit(value, False)
        if source and target:
            f = "f" if "f" not in taken or "f" in functions else next(
                (g for g in [*(g for g in functions if g in taken), *"gFGuvw"] if g in functions or g not in taken), "f")
            notes.append(f"`Tendsto {f} {near} {value}` means that `{f}` {target} as {source}.")
    return " Notation: " + " ".join(notes) if notes else ""


def _shown(name: str) -> str:
    """A hypothesis name as Lean displays it. A name Lean made up itself carries
    internal bookkeeping after `._@.`; Lean shows such a name with a dagger."""
    return name.split("._@.")[0] + "✝" if "._@." in name else name


def _as_lean_shows(goal: dict) -> None:
    """Name a goal and its hypotheses the way Lean displays them. The trace has the raw
    names: with Lean's bookkeeping suffix, and with a shadowed hypothesis (`rw ... at h`
    can leave the old `h` behind) under the same name as the one that replaced it. Lean
    shows a shadowed or made-up name with a dagger; without that, two facts called `h`
    would be read as one fact that changed and another that appeared."""
    if goal.get("tag") and "._@." in goal["tag"]:
        goal["tag"] = goal["tag"].split("._@.")[0]
    later: set[str] = set()  # names a later hypothesis has, which shadow earlier ones
    daggers: dict[str, int] = {}
    for h in reversed(goal["hyps"]):
        stem = h["name"].split("._@.")[0]
        if "._@." in h["name"] or stem in later:
            # Lean numbers these from the bottom up: inst✝, inst✝¹, inst✝², ...
            nth = daggers.get(stem, 0)
            daggers[stem] = nth + 1
            h["name"] = stem + "✝" + (str(nth).translate(_SUPERSCRIPT) if nth else "")
        else:
            later.add(stem)


_SUPERSCRIPT = str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")


def _hyp_id(h: dict):
    """Lean's own identity for a hypothesis. Names will not do: an induction case may
    introduce a new `t` while the old one lives on as `t✝`. (Traces from before the
    extractor recorded this fall back to name and type.)"""
    return h.get("same") or h.get("fvar") or (h["name"], _one_line(h["type"]))


def _follow(root: "Node") -> None:
    """Follows each variable and each fact from step to step. Lean gives one another identity where
    it takes it down and puts it up again: `rw ... at h` does so with everything behind `h`,
    `obtain ⟨_, rfl⟩ := h` with all that speaks of the variable it replaces. `same` then says which
    it was before. One that the step itself names is another one, whatever it is called: `named`."""
    first: dict[str, str] = {}  # an identity: the one it had before
    named: set[str] = set()

    def from_within(step: "Node"):  # a block tells less of what a step inside it names
        for inner in step.children:
            yield from from_within(inner)
        yield step

    for step in from_within(root):
        if step.no_change or not step.goals_before or step.synthetic:
            continue
        text = step.own_text()
        brings = _introduced(text) | {
            n for arm in re.findall(r"\|((?:(?!=>|↦)[^|])*)(?:=>|↦)", text) for n in _ANY_NAME_RE.findall(arm)}
        for before, after in step.runs or [(step.goals_before, step.goals_after)]:
            were, are = {g["id"] for g in before}, {g["id"] for g in after}
            acted = [g for g in before if g["id"] not in are]
            for goal in (g for g in after if g["id"] not in were) if acted else ():
                now = {h.get("fvar") for h in goal["hyps"]}
                source = max(acted, key=lambda g: len(now & {h.get("fvar") for h in g["hyps"]}))
                had = {h.get("fvar") for h in source["hyps"]}
                gone = {h["name"]: h for h in source["hyps"] if h.get("fvar") and h["fvar"] not in now}
                own = brings | set(_brought_in(source, goal))
                others: set[str] = set()  # names that stand for something else from here on
                for h in goal["hyps"]:
                    this = h.get("fvar")
                    if not this or this in had or this in first or this in named:
                        if this in named and this not in had:
                            others.add(h["name"])
                        continue
                    was = gone.get(h["name"])
                    alike = was is not None and _one_line(was["type"]) == _one_line(h["type"])
                    if h["name"] in own:
                        named.add(this)
                    # In other words it is what it was, now for `n + 1`. In the same words about a new `n`
                    # it is not: `hn : 0 < n` once more, after `wlog h : ... generalizing n`.
                    elif was is not None and (not any(_speaks_of(h["type"], n) for n in others) if alike
                                              else "✝" not in h["name"]):
                        first[this] = first.get(was["fvar"], was["fvar"])
                        continue
                    others.add(h["name"])
    for step in root.walk():
        for h in (h for g in [*step.goals_before, *step.goals_after] for h in g["hyps"]):
            this = first.get(h.get("fvar"), h.get("fvar"))
            if this != h.get("fvar"):
                h["same"] = this
            if this in named:
                h["named"] = True


_NAME_END = "⁰¹²³⁴⁵⁶⁷⁸⁹"


_BINDS_RE = re.compile(r"(?:[∀∃λ⨆⨅⋃⋂⨁⨂∐Π]|∃!|∑'?|∏'?|∫[⁻ᵐᶠ]*|\bfun\b|\blet\b|\bhave\b)\s*((?:(?!in\b)[^\W\d][\w'✝.]*\s*|[({\[⦃⟨][^:)}\]⦄⟩]*(?::[^)}\]⦄⟩]*)?[)}\]⦄⟩]\s*)+)"
                       r"|\{\s*([^\W\d][\w']*)\s*(?:\||∈|:|//)|\|\s*([^|=↦]*?)\s*(?:=>|↦)")


_NAME_IN_TEXT_RE = re.compile(rf"(?<![\w.✝'])[^\W\d][\w'!?]*(?:✝[{_NAME_END}]*)?")


def _bound(text: str) -> list[tuple[int, int, list[str]]]:
    """What the text brings in itself: from where to where, and the names. `∃ x, 0 < x`, `{x | 0 < x}`."""
    found = []
    for m in _BINDS_RE.finditer(text):
        # Of `(x y : T)` only what stands before the colon is brought in.
        names = _NAME_IN_TEXT_RE.findall(re.sub(r":[^)}\]⦄⟩]*", " ", m[1]) if m[1] else m[2] or m[3] or "")
        depth, end = 0, len(text)
        for at in range(m.end(), len(text)):  # as far as the bracket around it goes
            depth += (text[at] in "([{⟨⦃⟦") - (text[at] in ")]}⟩⦄⟧")
            if depth < 0:
                end = at
                break
        found.append((m.start(), end, names))
    return found


def _free(text: str, name: str) -> list[int]:
    """Where `text` has the name and means what is called so outside of it: the last `x` of `(fun x => s • x) x`."""
    found = [m.start() for m in re.finditer(rf"(?<![\w.✝]){re.escape(name)}(?![\w'✝{_NAME_END}])", text)]
    within = [(a, b) for a, b, names in _bound(text) if name in names] if found else []
    return [at for at in found if not any(a <= at < b for a, b in within)]


def _whatever_named(text: str) -> str:
    """The text with a number for each name that it brings in itself, in order: `fun j => f j` and
    `fun j_1 => f j_1` say the same, and Lean goes over to the second where there is a `j` already."""
    of: dict[int, tuple[int, str]] = {}
    for a, b, names in reversed(_bound(text)):  # of two with one name the inner one counts
        for m in _NAME_IN_TEXT_RE.finditer(text, a, b):
            if m[0] in names:
                of.setdefault(m.start(), (a, m[0]))
    order: dict[tuple[int, str], int] = {}
    return _NAME_IN_TEXT_RE.sub(lambda m: f"§{order.setdefault(of[m.start()], len(order))}" if m.start() in of else m[0], text)


def _speaks_of(text: str, name: str) -> bool:
    """Whether `text` has the name, and not as one that it brings in itself, `∀ x, ...`."""
    return bool(_free(text, name))


def _with_names(text: str, shown_as: dict[str, str]) -> str:
    """`text` with each hypothesis named as Lean now shows it. Where the text brings in something of its own under
    such a name, that gets another one, as in Lean: `∑ j, f n j` is `∑ j_1, f j j_1` once `n` is shown as `j`."""
    changed = {at: (old, shown_as[old]) for old in shown_as for at in _free(text, old)}
    if not changed:
        return text
    scopes = _bound(text)
    taken = {(a, new) for at, (_, new) in changed.items() for a, b, names in scopes if new in names and a <= at < b}
    if taken:
        there = set(_NAME_IN_TEXT_RE.findall(text)) | set(shown_as.values())
        for m in _NAME_IN_TEXT_RE.finditer(text):  # each such name, where it means what the text brings in there
            own = max(((a, m[0]) for a, b, names in scopes if m[0] in names and a <= m.start() < b), default=None)
            if own in taken:
                changed[m.start()] = m[0], next(n for i in range(1, 99) if (n := f"{m[0]}_{i}") not in there)
    for at, (old, new) in sorted(changed.items(), reverse=True):
        text = text[:at] + new + text[at + len(old):]
    return text


def _today(text: str, renamed: list[tuple[str, str]]) -> str:
    """What was said before, in the names of today, as far as it then still says the same: `k ∈ s k✝` would not tell
    its two `k` apart, were `k✝` now shown as `k`."""
    names = dict(renamed)
    return text if any(_free(text, new) for old, new in renamed if new not in names and _free(text, old)) else _with_names(text, names)


def _instance(was: str, now: str, names: list[str]) -> bool:
    """Whether a text says what the other said, with something else in the place of each of `names`."""
    shown = re.compile(rf"(?<![\w.✝])({'|'.join(re.escape(n) for n in sorted(names, key=len, reverse=True))})(?![\w'✝{_NAME_END}])") if names else None
    at = shown and shown.search(was)
    if not at:
        return False
    pattern, end, group = "", 0, {}
    for m in shown.finditer(was):
        pattern += re.escape(was[end:m.start()]) + r"\(?" + (f"(?P={group[m[1]]})" if m[1] in group else f"(?P<v{len(group)}>.+?)") + r"\)?"
        group.setdefault(m[1], f"v{len(group)}")
        end = m.end()
    return re.fullmatch(pattern + re.escape(was[end:]), now) is not None


def _compare(before: list[dict], after: list[dict],
             bound: tuple = ()) -> tuple[list[dict], list[dict], list[tuple[str, str]]]:
    """(hypotheses new in `after`, hypotheses of `before` that are gone or altered,
    (old name, new name) of those still there but shown under another name).
    `bound`: names that the case `after` belongs to brings in itself (`| cons x xs ih =>`)."""
    old = {_hyp_id(h): h for h in before}
    # Lean shows a hypothesis it kept under another name when a new one takes its name
    # (`head✝` becomes `head✝¹`), and so prints every fact about it differently. That is
    # no change to those facts.
    shown_as = {old[_hyp_id(h)]["name"]: h["name"] for h in after
                if _hyp_id(h) in old and old[_hyp_id(h)]["name"] != h["name"]}

    def same(a: dict, b: dict) -> bool:
        # Printed as before, or as before but for the hypotheses that Lean now shows under another name.
        was, now = _one_line(a["type"]), _with_names(_one_line(a["type"]), shown_as)
        return _one_line(b["type"]) in (was, now) or a.get("fvar") == b.get("fvar") is not None and (
            _whatever_named(now) == _whatever_named(_one_line(b["type"])))  # and for names that the text brings in itself

    kept, unmatched, renamed = set(), [], []
    for h in after:
        was = old.get(_hyp_id(h))
        if was is None or not same(was, h):
            unmatched.append(h)
            continue
        kept.add(_hyp_id(h))
        if was["name"] != h["name"]:
            renamed.append((was["name"], h["name"]))
    # Lean re-creates hypotheses it did not really touch (`rw ... at h` re-introduces
    # everything listed after `h`), under a new identity but the same name and type.
    # Those are the same hypothesis to a reader. Not so a name that the case itself brings
    # in: the `xs` of `| cons x xs ih =>` is a new list, whatever was called `xs` before.
    # Nor a fact about such a new thing: `hf : Nat.Primrec f`, where `f` is now another function.
    new, others = [], set()
    for h in unmatched:
        key = None if h["name"] in bound or h.get("named") or any(_speaks_of(_one_line(h["type"]), n) for n in others) else next(
            (k for k, o in old.items() if k not in kept and o["name"] == h["name"] and same(o, h)), None)
        if key is None:
            new.append(h)
            if not h.get("isProp") and _hyp_id(h) not in old:
                others.add(h["name"])
        else:
            kept.add(key)
    return new, [h for key, h in old.items() if key not in kept], renamed


def _brought_in(before: dict | None, after: dict) -> tuple:
    """The names the case of `after` brings in itself, where `after` is a goal of that case
    reached from a goal outside it. Further on in the same case a hypothesis of one of
    those names is the one already there: `dsimp at *` restating `IH` makes no new `IH`."""
    if before is not None and before.get("tag") == after.get("tag"):
        return ()
    return tuple(after.get("bound", ()))


def _new_under_old_name(names: list[str], hyps: list[dict], by: str = "this case") -> list[str]:
    """That these names stand for something new, for the variables among them and for the facts. `hyps`: what there is now."""
    facts = {h["name"] for h in hyps if h.get("isProp")}
    said = []
    for what, which in (("variable", [n for n in names if n not in facts]), ("fact", [n for n in names if n in facts])):
        listed = ", ".join(f"`{_shown(n)}`" for n in which)
        if len(which) == 1:
            said.append(f"The {listed} here is a new {what}, brought in by {by}; it is not the earlier {listed}")
        elif which:
            said.append(f"The {listed} here are new {what}s, brought in by {by}; they are not the earlier ones")
    return said


_CASE_PATTERN_RE = re.compile(r"(?:\|\s*|\bcase\s+)@?([^\W\d][\w.']*)((?:\s+[^\W\d][\w']*)*)\s*=>")
_UNNAMED_CASE_RE = re.compile(r"\|\s*@?_((?:\s+[^\W\d][\w']*)+)\s*=>")


def case_patterns(source: str) -> dict[str, set[str]]:
    """For each case name written in a proof (`| cons x xs ih =>`, `case succ k ih =>`):
    the names that case brings in."""
    found: dict[str, set[str]] = {}
    for tag, names in _CASE_PATTERN_RE.findall(source):
        found.setdefault(tag.split(".")[-1], set()).update(n for n in names.split() if n != "_")
    return found


def _renamed(pairs: list[tuple[str, str]]) -> str:
    return ", ".join(f"the earlier `{_shown(a)}` is now shown as `{_shown(b)}`" for a, b in pairs)


def _in_conv(goal: dict) -> bool:
    """A goal inside a `conv` block. Lean prints it with `|` where a goal has `⊢`: it is the
    part of the claim that the steps of the block rewrite, an expression in focus, and
    nothing is proved about it. To call it a claim that a step "replaces", so that "it now
    suffices to prove" a number, is false."""
    last = goal.get("pretty", "").rstrip().splitlines()[-1:] or [""]
    return "⊢" not in goal.get("pretty", "") and any(
        line.startswith("| ") for line in goal.get("pretty", "").splitlines()) and bool(last)


def _asks_for_object(goal: dict) -> bool:
    """A goal that is not a statement to prove: `A ≃ B` asks for a bijection to be given.
    (Traces from before the extractor recorded this take every goal for a statement.)"""
    return goal.get("isProp") is False


def _claims(goals: list[dict]) -> str:
    shown = "; ".join(f"{'to give an element of ' if _asks_for_object(g) else ''}`{_one_line(g['target'])}`"
                      for g in goals[:MAX_CLAIMS_SHOWN])
    more = len(goals) - MAX_CLAIMS_SHOWN
    return shown + (f"; and {more} more" if more > 0 else "")


def _side_conditions(side: list[dict], source: dict) -> str:
    """What a rewrite of the goal `source` leaves besides the rewritten goal: the conditions of its rules, each with
    the variables and facts that it brings in (`rw [Finset.sum_congr rfl fun i hi ↦ ?_]`), and what a rule is used with."""
    def said(goal: dict) -> str:
        new = _compare(source["hyps"], goal["hyps"])[0]
        return f"`{_one_line(goal['target'])}`" + (f", given {_context(new)}" if new else "")

    conditions = [said(g) for g in side if not _asks_for_object(g)]
    objects = [f"an element of {said(g)}" for g in side if _asks_for_object(g)]
    left = [f"{'a side condition' if len(conditions) == 1 else f'{len(conditions)} side conditions'} of the "
            f"rewrite {'remains' if len(conditions) == 1 else 'remain'} to be proved: {'; '.join(conditions)}"] if conditions else []
    left += [f"the rewrite still has to be given {_listed(objects, len(objects))}"] if objects else []
    return "; ".join(left)


def _context(hyps: list[dict]) -> str:
    """Hypotheses as Lean lists them, with neighbours of one type grouped: `a b : ℝ`."""
    groups: list[tuple[list[str], str]] = []
    for h in hyps:
        typ = _one_line(h["type"])
        if h.get("value"):
            groups.append(([_shown(h["name"])], f"{typ} := {_one_line(h['value'])}"))
        elif groups and groups[-1][1] == typ:
            groups[-1][0].append(_shown(h["name"]))
        else:
            groups.append(([_shown(h["name"])], typ))
    return ", ".join(f"`{' '.join(names)} : {typ}`" for names, typ in groups)


def _case(goal: dict, end: str) -> str:
    """Lean's own name for a goal, when it has one."""
    return f"Case `{goal['tag']}`{end}" if goal.get("tag") else ""


def _goal_line(goal: dict, outer: dict | None, new_label: str = "New here: ",
               earlier: dict | None = None) -> str:
    """State a goal: in full, or, where the reading has already stated the goal `outer`
    that it grew out of, by what differs from that one. `earlier`: the goal the step that
    made this one acted on, which may have had a variable of a name this case now brings
    in anew (`induction k with | succ k ih`, after an `intro k` that `outer` never saw)."""
    text = _case(goal, ". ")
    if outer is None:
        given = _context(goal["hyps"])
        text += f"Given {given}. " if given else ""
    else:
        bound = _brought_in(outer, goal)
        new, gone, renamed = _compare(outer["hyps"], goal["hyps"], bound)
        again = [h["name"] for h in new if h["name"] in bound and any(g["name"] == h["name"] for g in gone)]
        # A variable that is still there is not gone where its type only speaks of `n + 1`, say, in place of `n`.
        there = {_hyp_id(h): _one_line(h["type"]) for h in goal["hyps"]}
        replaced = [g["name"] for g in gone if not g.get("isProp") and _hyp_id(g) not in there]
        gone = [g for g in gone if (g.get("isProp") or g["name"] not in again and not (
            _hyp_id(g) in there and _instance(_with_names(_one_line(g["type"]), dict(renamed)), there[_hyp_id(g)], replaced)))]
        # The same words about something else. A variable is said to be another one. A fact that is gone is
        # told in the names of today, and not at all where it would read like the one there is now.
        alike = {h["name"]: _one_line(h["type"]) for h in new if any(
            g["name"] == h["name"] and _one_line(g["type"]) == _one_line(h["type"]) for g in gone)}
        others = [n for n in alike if not next(h for h in new if h["name"] == n).get("isProp")]
        gone = [{**g, "type": _today(_one_line(g["type"]), renamed)} for g in gone]
        gone = [g for g in gone if g["name"] not in alike or g.get("isProp") and g["type"] != alike[g["name"]]]
        if earlier is not None and earlier["id"] != goal["id"]:
            had = {h["name"]: h for h in earlier["hyps"]}
            still = {_hyp_id(h) for h in goal["hyps"]}  # an earlier one kept as `n✝` is said to be renamed
            again += [h["name"] for h in goal["hyps"]
                      if h["name"] in bound and h["name"] not in again and h["name"] in had
                      and h.get("fvar") and had[h["name"]].get("fvar") and _hyp_id(h) != _hyp_id(had[h["name"]])
                      and _hyp_id(had[h["name"]]) not in still]
        others = [n for n in others if n not in again]
        text += f"{new_label}{_context(new)}. " if new else ""
        text += "".join(s + ". " for s in _new_under_old_name(again, goal["hyps"]) + _new_under_old_name(others, goal["hyps"], "an earlier step"))
        text += f"No longer available: {_context(gone)}. " if gone else ""
        text += "T" + _renamed(renamed)[1:] + ". " if renamed else ""
    if _in_conv(goal):
        return text + (f"In focus, inside `conv`: `{_one_line(goal['target'])}`. The steps below work on "
                       "this expression: they rewrite it, or move to a part of it. It is not a claim to prove.")
    if _asks_for_object(goal):
        return text + (f"To give: an element of `{_one_line(goal['target'])}` (this goal asks for an "
                       "object, not for the proof of a statement).")
    return text + f"To prove: `{_one_line(goal['target'])}`."


def _delta(before: dict, after: dict, backward_note: bool, named: tuple = ()) -> str:
    """Describe how one goal differs from the goal it came from. `named`: the names the
    step's own text brings in (the pattern of `rcases h with ⟨n, rfl⟩`)."""
    bound = _brought_in(before, after)
    # A variable the step's pattern names is a new one even under the name and type of one
    # that is gone: after `rcases exists_add_of_le hn with ⟨n, rfl⟩` the old `n` is `2 + n`.
    variables = {h["name"] for h in after["hyps"] if not h.get("isProp")}
    by_step = tuple(n for n in named if n in variables and n not in bound)
    new_hyps, lost, renamed = _compare(before["hyps"], after["hyps"], bound + by_step)
    # Facts of the old goal that are absent or altered in the new one, by name.
    same = {h["name"] for h in lost if any(h["name"] == n["name"] and _one_line(h["type"]) == _one_line(n["type"]) for n in new_hyps)}
    gone = {h["name"]: _today(_one_line(h["type"]), renamed) for h in lost}  # see `_goal_line`
    for h in new_hyps:  # the same words about something else
        if h.get("isProp") and h["name"] not in bound + by_step and h["name"] in same and gone[h["name"]] == _one_line(h["type"]):
            del gone[h["name"]]
    phrases = []
    fresh = []
    again = []
    again_by_step = []
    for h in new_hyps:
        if h["name"] in gone and h["name"] in bound:
            again.append(h["name"])  # the case's own variable, under the name of one that is gone
            del gone[h["name"]]
        elif h["name"] in gone and (h["name"] in by_step or not h.get("isProp") and h["name"] in same):
            again_by_step.append(h["name"])
            del gone[h["name"]]
        if h["name"] not in gone:  # also the second of two new hypotheses sharing a name
            fresh.append(h)
            continue
        what = "the known fact" if h.get("isProp") else "the type of"
        phrases.append(f"changes {what} `{_shown(h['name'])}` from `{gone.pop(h['name'])}` "
                       f"to `{_one_line(h['type'])}`")
    # With its type: whether a new `k` is a natural number, an integer or a real decides
    # how the formulas it appears in are to be read, and the formulas do not say.
    objects = [h for h in fresh if not h.get("isProp")]
    facts = [f"`{_shown(h['name'])} : {_one_line(h['type'])}`" for h in fresh if h.get("isProp")]
    if objects:
        phrases.append("introduces " + _context(objects))
    for names, by in ((again, "this case"), (again_by_step, "this step")):
        phrases += [s[0].lower() + s[1:] for s in _new_under_old_name(names, after["hyps"], by)]
    if facts:
        phrases.append("adds the known fact" + ("s " if len(facts) > 1 else " ") + ", ".join(facts))
    if gone:
        # Only that it is gone: Lean's goals do not say whether it was used or just cleared.
        phrases.append(", ".join(f"`{_shown(n)} : {t}`" for n, t in gone.items())
                       + (" are" if len(gone) > 1 else " is") + " no longer available")
    if renamed:
        phrases.append(_renamed(renamed))
    old_claim, new_claim = _one_line(before["target"]), _one_line(after["target"])
    if _in_conv(before) and _in_conv(after):
        # Moving the focus to a part (`enter [2]`) and rewriting what is in focus look alike
        # in Lean's record: the expression in focus is another one afterwards.
        if old_claim == new_claim:
            phrases.append("what is in focus is unchanged" if phrases else "no visible change to what is in focus")
        else:
            phrases.append(f"changes what is in focus from `{old_claim}` to `{new_claim}`")
        return "; ".join(phrases)
    if old_claim != new_claim and _with_names(old_claim, dict(renamed)) == new_claim:
        # Only the names in it are shown differently. (Where only a name that the claim brings in itself is another one,
        # `∏ b, ‖b x‖` and `∏ x_1, ‖x_1 x‖`, it may be a product over other things.)
        phrases.append(f"the claim is the same, now shown as `{new_claim}`")
        return "; ".join(phrases)
    # After `wlog h : m ≤ n generalizing m n` the claim has the same words, but its `m` and
    # `n` are the new variables; the earlier ones are `m✝` and `n✝`. (Not where the claim
    # binds the name itself, `∀ x, ...`: that `x` was never the earlier one.)
    brought = {h["name"] for h in new_hyps}
    again_in_claim = [a for a, b in renamed if a != b and a in brought and re.search(
        rf"(?<![\w.✝]){re.escape(a)}(?![\w'✝{_NAME_END}])", new_claim) and not re.search(
        rf"(?:∀|∃|∃!|fun|λ|∑|∏|⨆|⨅|⋃|⋂)[^,=↦]*(?<![\w.✝]){re.escape(a)}(?![\w'✝{_NAME_END}])[^,=↦]*(?:,|=>|↦)",
        new_claim)]
    if old_claim == new_claim and again_in_claim:
        names = ", ".join(f"`{_shown(a)}`" for a in again_in_claim)
        phrases.append(f"the claim reads the same, `{new_claim}`, but is now about the new {names}")
        return "; ".join(phrases)
    if _asks_for_object(before) or _asks_for_object(after):
        # One of the two is not a statement: say what is asked for, not that a "claim" changed.
        was = (f"what is to be given, an element of `{old_claim}`," if _asks_for_object(before)
               else f"the claim `{old_claim}`")
        now = (f"the claim `{new_claim}`" if not _asks_for_object(after)
               else f"an element of `{new_claim}`" if _asks_for_object(before)  # said when it first came up
               else f"an element of `{new_claim}`, which is to be given (an object, not the proof of a statement)")
        if old_claim == new_claim:
            phrases.append("what is to be given is unchanged" if phrases else "no visible change to this goal")
        elif phrases:
            phrases.append(f"what is asked for becomes {now}")
        else:
            note = (" (a backward step: nothing new is known yet, it now suffices to do that)"
                    if backward_note else "")
            phrases.append(f"replaces {was} by {now}{note}")
        return "; ".join(phrases)
    if old_claim == new_claim:
        phrases.append("the claim is unchanged" if phrases else "no visible change to this goal")
    elif phrases:
        phrases.append(f"the claim becomes `{new_claim}`")
    else:
        note = (" (a backward step: nothing new is known yet, it now suffices to prove the new claim)"
                if backward_note else "")
        phrases.append(f"replaces the claim `{old_claim}` by `{new_claim}`{note}")
    return "; ".join(phrases)


@dataclass
class Theorem:
    id: str
    name: str
    decl_kind: str
    statement: str  # as written in the source
    signature: str  # as pretty-printed by Lean (may be empty, e.g. for `example`)
    doc: str
    start: Pos
    end: Pos
    status: str  # "verified" | "incomplete" | "error" | "term"
    problems: list[str]
    root: Node | None
    # The proof is a term with tactic blocks inside it; `root` holds only those blocks.
    pieces: bool = False
    # What Lean says the proof rests on without its being proved; see `_rests`.
    rests: list[dict] = field(default_factory=list)
    # The other theorems of a `mutual` block, which stands on the page as one proof.
    others: list[str] = field(default_factory=list)
    # What the saved readings of its parts became when they were last brought up to date (see `explain`).
    brought: dict = field(default_factory=dict, repr=False, compare=False)
    titles: dict[str, str] = field(default_factory=dict, repr=False, compare=False)  # what stands above each part, by its id (the same)
    roles: dict[str, str] | None = field(default=None, repr=False, compare=False)  # see `principles.roles`, once read

    @property
    def label(self) -> str:
        """What to call the proof on screen: an `example` has no name, so its line is given."""
        return f"example, line {self.start[0]}" if self.name == "example" else ", ".join([self.name, *self.others])

    def nodes(self) -> dict[str, Node]:
        return {n.id: n for n in self.root.walk()} if self.root else {}

    def subproofs(self) -> list[Node]:
        return [n for n in self.root.walk() if n.is_subproof] if self.root else []

    def shape(self) -> dict | None:
        """The size of the proof, counted from Lean's record: its steps (one rule of a
        rewrite is not a step of its own), its parts, the steps that are searches by an
        automatic tactic, and the lemmas its steps name, in the order they come."""
        if self.root is None:
            return None
        nodes = [n for n in self.root.walk() if n is not self.root]
        lemmas = list(dict.fromkeys(l for n in nodes for l in n.lemmas))
        return {
            "steps": sum(1 for n in nodes if n.kind == "step" and not n.rule_of_rewrite and not n.synthetic),
            "parts": len(self.subproofs()),
            "searches": sum(1 for n in nodes if n.automation and n.is_leaf),
            "lemmas": lemmas,
        }

    def to_json(self) -> dict:
        from . import principles  # it reads the tree this file builds, and so imports it

        return {
            "id": self.id,
            "name": self.name,
            "label": self.label,
            "declKind": self.decl_kind,
            "statement": self.statement,
            "signature": self.signature,
            "doc": self.doc,
            "line": self.start[0],
            "status": self.status,
            "pieces": self.pieces,
            "problems": self.problems,
            "rests": self.rests,
            "conventions": conventions.notes(self) if self.status == "verified" else [],
            "shape": self.shape(),
            "root": self.root.to_json(self.status == "verified", headings=principles.headings(self)) if self.root else None,
        }


@dataclass
class Document:
    file: str
    lean_version: str
    environment: str  # e.g. "Mathlib v4.36.0, Lean v4.36.0"; empty for older traces
    source: "Source"
    theorems: list[Theorem]
    consts: dict[str, dict]
    messages: list[dict]

    def theorem(self, tid: str) -> Theorem | None:
        return next((t for t in self.theorems if t.id == tid), None)


class Source:
    def __init__(self, text: str):
        self.text = text.replace("\r\n", "\n")
        self.lines = self.text.split("\n")

    def slice(self, start: Pos, end: Pos) -> str:
        (l1, c1), (l2, c2) = start, end
        if (l2, c2) <= (l1, c1):
            return ""
        if l1 == l2:
            return self.lines[l1 - 1][c1:c2]
        parts = [self.lines[l1 - 1][c1:], *self.lines[l1:l2 - 1], self.lines[l2 - 1][:c2]]
        return "\n".join(parts)


def _pos(p: dict) -> tuple[Pos, Pos]:
    return (p["line"], p["col"]), (p["endLine"], p["endCol"])


def _merge_goals(into: list[dict], extra: list[dict]) -> None:
    seen = {g["id"] for g in into}
    for g in extra:
        if g["id"] not in seen:
            into.append(g)
            seen.add(g["id"])


def _tree(tactics: list[dict], src: Source, indirect: dict[int, list[dict]] | None = None) -> list[Node]:
    """Rebuild Lean's own nesting of the recorded tactics (its info tree).

    This is not the same as nesting by source range: for example Lean hangs the
    tactics of an induction case under the `| zero =>` marker that precedes them.
    `indirect`: by the number of a tactic, what was found in the terms written in it.
    """
    by_id: dict[int, Node] = {}
    roots: list[Node] = []
    for t in tactics:  # recorded parent-first
        for g in t["goalsBefore"] + t["goalsAfter"]:
            _as_lean_shows(g)
        start, end = _pos(t["pos"])
        node = Node(
            lean_kind=t["kind"], start=start, end=end,
            goals_before=list(t["goalsBefore"]), goals_after=list(t["goalsAfter"]),
            used=list(t["used"]),
            is_atom=t["kind"].strip("«»") == src.slice(start, end),
            synthetic=bool(t.get("synthetic")),
            states=_one_line(t.get("states") or ""), states_traps=tuple(t.get("statesTraps") or ()),
            rules=t.get("rules"), indirect=list((indirect or {}).get(t["id"], ())),
        )
        by_id[t["id"]] = node
        parent = by_id.get(t["parent"])
        (parent.children if parent else roots).append(node)
    roots = _merge_runs(roots)
    for root in roots:
        _place_calc_blocks(root, [])
    return roots


def _place_calc_blocks(n: Node, used: list[str]) -> None:
    """Lean hangs the tactic blocks of a `calc` chain directly under the chain. Move
    each block under the step it justifies (the step whose source range contains it)."""
    used = n.used or used
    steps = [c for c in n.children if c.synthetic]
    if steps:
        for block in [c for c in n.children if not c.synthetic]:
            owner = next((s for s in steps if s.start <= block.start and block.end <= s.end), None)
            if owner is not None:
                owner.children.append(block)
                n.children.remove(block)
        for step in steps:
            step.used = list(used)  # the chain's lemmas; only those named in the step are shown
    for c in n.children:
        _place_calc_blocks(c, used)


def _merge_runs(nodes: list[Node]) -> list[Node]:
    """A tactic Lean ran several times at one place (say on each goal after `<;>`)
    becomes a single node carrying all of its goals."""
    merged: dict[tuple, Node] = {}
    for n in nodes:
        key = (n.start, n.end, n.lean_kind)
        first = merged.get(key)
        run = (list(n.goals_before), list(n.goals_after))
        if first is None:
            merged[key] = n
            n.runs = [run]
        else:
            first.runs.append(run)
            _merge_goals(first.goals_before, n.goals_before)
            _merge_goals(first.goals_after, n.goals_after)
            first.used = sorted(set(first.used) | set(n.used))
            first.rules = (first.rules or []) + (n.rules or []) if first.rules is not None or n.rules is not None else None
            first.indirect += [found for found in n.indirect if found not in first.indirect]
            first.children.extend(n.children)
    out = list(merged.values())
    for n in out:
        n.children = _merge_runs(n.children)
    return out


def _set_head_ends(n: Node, src: "Source | None" = None) -> None:
    """Work out where a block's opening text stops, before grouping nodes are removed."""
    if n.children:
        first = n.children[0]
        if first.start == n.start and first.end < n.end and first.is_wrapper:
            # The `induction n with` marker, or the `rw` before its rules. Not the `intro k`
            # of `intro k _ hnk ⟨u, hu⟩`, which Lean also records as a first part: the names
            # and patterns after it are the step itself.
            if n.lean_kind != "Lean.Parser.Tactic.intro":
                n.head_end = first.end
        elif n.start < first.start < n.end:
            n.head_end = first.start  # e.g. `have h : a ≤ b :=` before its `by`
    for c in n.children:
        _set_head_ends(c, src)


def _simplify(n: Node, in_rewrite: bool = False) -> list[Node]:
    """Remove grouping-only nodes, keeping one only where it separates cases."""
    rewrites = bool(_REWRITE_KIND_RE.search(n.lean_kind))
    kids = [k for c in n.children for k in _simplify(c, rewrites)]
    if n.lean_kind == "Lean.Parser.Tactic.intro":
        kids = []  # `intro k ⟨u, hu⟩`: Lean records `intro k` and the pattern apart, and both are this one step
    parts = n.children + kids
    if len(kids) == 1 and kids[0].is_wrapper:
        kids = kids[0].children
    if not n.is_wrapper and len(kids) == 1 and kids[0].lean_kind == PART_KIND:
        kids = kids[0].children  # a single sub-step says nothing the step itself does not, unless a block stands in it
    for part in parts:  # what was found in a term stays with the step the term stands in
        if not any(part is k for k in kids):
            n.indirect += [found for found in part.indirect if found not in n.indirect]
    n.children = kids
    if n.is_wrapper:
        if not kids:
            # Lean records each rule of `rw [a, b]` as an anonymous node with its own
            # goals, and the closing `]` when `rw` finishes the goal by reflexivity.
            # Those are real sub-steps; every other empty grouping is punctuation.
            is_rule = n.lean_kind == "null"
            is_closing = n.is_atom and n.lean_kind.strip("«»") == "]"
            if (is_rule or is_closing) and n.changed_goals():
                n.label = "closing" if is_closing else "rule"
                n.lean_kind, n.is_atom = PART_KIND, False
                return [n]
            return []
        if in_rewrite and n.lean_kind == "null" and n.changed_goals():
            # `rw [a, f (by simp), b]`: the block proves what `f` asks for, and what the rule itself
            # does is a step like the others. Without it the claim would change with nothing said.
            n.label, n.lean_kind = "rule", PART_KIND
            return [n]
        if len(kids) == 1:
            return kids
    return [n]


def _own_names(name: str, head: str) -> list[str]:
    """What a theorem can be called in its own proof, where that means the theorem itself: `N.t` or `t`.
    `head`: the source up to its proof. Of a protected one Lean asks for `N.t`, and `t` is then another theorem."""
    parts = name.split(".") if name != "example" else []
    protected = re.search(r"\bprotected\s+(?:[a-z]+\s+)*(?:theorem|lemma|def|abbrev|instance)\b", head)
    return [".".join(parts[i:]) for i in range(len(parts) - bool(protected and len(parts) > 1))]


def _finish(n: Node, node_id: str, src: Source, consts: dict, own_name: str, own_names: list[str]) -> None:
    n.id = node_id
    n.text = src.slice(n.start, n.end)
    n.head = n.text
    if n.lean_kind == PART_KIND:
        if n.label.startswith("closing"):
            n.head = f"rfl  -- tried automatically by {n.label.partition(' ')[2] or 'rw'} once the rewrites are done"
        else:
            # The range includes the separator, and a long rule may be broken over lines.
            n.head = " ".join(n.text.rstrip().rstrip(",").split())
        n.label = ""
    elif n.children and any(c.lean_kind != PART_KIND for c in n.children):
        # Everything the author wrote before the first nested block,
        # e.g. `induction n with` or `have h : a ≤ b :=`.
        head = src.slice(n.start, min(n.head_end or n.children[0].start, n.end)).rstrip()
        n.head = head or n.text
        if "\n" not in n.text and src.slice(max(c.end for c in n.children), n.end).strip():
            n.head = n.text  # the block sits inside the step's own expression: `foo (by simp)`
    if n.kind != "proof":
        n.kind = "case" if n.is_wrapper else "step"
    if n.kind == "case":
        tag = next((g.get("tag") for g in n.goals_before if g.get("tag")), None)
        n.label = f"case {tag}" if tag else "case"
        if n.lean_kind == "Lean.Parser.Term.byTactic" and not tag:
            n.label = "tactic block"  # a `by` inside a term, not a case of anything
    n.automation = bool(n.text) and _first_word(n.text) in AUTOMATION
    if _first_word(n.text) in REWRITERS:
        for c in n.children:
            c.rule_of_rewrite = c.lean_kind == PART_KIND
            if c.label == "closing":
                c.label += " " + _first_word(n.text)  # `grw`, `erw` and `nth_rw` try it too
    if n.is_leaf or n.lean_kind == PART_KIND:
        usable = [c for c in n.used if c in consts and c != own_name
                  and not consts[c].get("isInstance") and not _is_noise(c)]
        written = n.own_text()  # `f (by simp [h])`: what `simp` uses is on the line of `simp`
        tokens = set(_NAME_RE.findall(written))
        # A step that names the theorem itself uses it on other values: a recursive proof.
        # (Not for a name that is also a hypothesis here, which is then what the step means.)
        local = {h["name"] for g in n.goals_before for h in g["hyps"]}
        # Look-alikes: a tactic whose name the theorem's name ends in (`ext` in the proof of
        # `SemilatticeSup.ext`), another theorem of the same short name, which Lean's record of the
        # file then lists, the definition that the theorem is named after, `unfold f` in the proof of
        # `Continuous.f`, which stands in the goal, and `congr(f $h)`, which is no name at all.
        # (A recursive use is never in the record under a theorem's name.)
        words = (_INNER_TACTIC_RE if n.lean_kind == PART_KIND else _TACTIC_WORD_RE).sub(
            " ", re.sub(r"(?<![\w.])congr\(", "(", written))
        said = {m[0] for m in _NAME_RE.finditer(words) if words[:m.start()][-1:] != "."}  # not `(N : T).f`
        n.own_use = next((short for short in own_names if short in said and short not in local
                          and not any(c == short or c.endswith("." + short) for c in {*n.used, *consts}
                                      if c != own_name and not (c.startswith("_private.") and c.endswith("." + own_name)))
                          and not any(_speaks_of(t, short) for g in n.goals_before + n.goals_after
                                      for t in [g["target"], *(h["type"] for h in g["hyps"])])), "")
        named = [c for c in usable if _named_in(c, tokens)]
        unnamed = [c for c in usable if c not in named]
        if n.automation or n.synthetic or not n.is_leaf:
            unnamed = []  # what the search happened to use says little about the argument
        n.lemmas = (named + unnamed[:MAX_UNNAMED_LEMMAS])[:MAX_LEMMAS]
    for i, c in enumerate(n.children, 1):
        _finish(c, f"{node_id}.{i}", src, consts, own_name, own_names)


def _mark_subproofs(n: Node) -> None:
    """A sub-proof is a part of the argument big enough to deserve its own explanation."""
    structural = any(c.lean_kind != PART_KIND for c in n.children)
    n.is_subproof = n.kind == "proof" or (structural and len(n.leaves()) >= 2)
    for c in n.children:
        _mark_subproofs(c)


def _drop_redundant_subproofs(n: Node) -> None:
    """If a sub-proof consists of exactly one nested sub-proof, they are the same
    argument: keep the outer one only."""
    if n.is_subproof:
        inner = n
        while len(inner.children) == 1:
            inner = inner.children[0]
            inner.is_subproof = False
    for c in n.children:
        _drop_redundant_subproofs(c)


_DOC_RE = re.compile(r"\A\s*/--.*?-/\s*", re.S)


def _statement(text: str) -> str:
    text = _DOC_RE.sub("", text).rstrip()
    if text.endswith(":="):
        text = text[:-2].rstrip()
    return text


def _rests(said: dict | None, statuses: dict[str, str]) -> list[dict]:
    """What a proof rests on without its being proved, in words. Lean accepts a theorem that uses
    a lemma whose own proof failed, and says nothing at the theorem, so the page has to.
    `statuses` holds how each statement of the file fared, by name."""
    said = said or {}
    out = []
    if unproved := said.get("unproved"):
        why = {"error": "Lean reports an error in it", "incomplete": "it uses sorry"}
        named = [f"`{n}`" + (f" ({why[statuses[n]]})" if statuses.get(n) in why else "") for n in sorted(unproved)]
        many = len(named) > 1
        out.append({"kind": "unproved", "text":
                    f"Not proved yet: Lean accepts the steps of this proof, but they rest on {_listed(named)}, "
                    f"{'none of which is proved' if many else 'which is not proved'}. "
                    "Until then this statement is not established."})
    axioms = said.get("axioms") or []
    # Named by Lean itself, `t._native.native_decide.ax_1`; not an axiom of the author's called alike.
    runs = [a for a in axioms if "._native." in a or a in ("Lean.ofReduceBool", "Lean.trustCompiler")]
    if own := sorted(set(axioms) - set(runs)):
        out.append({"kind": "axiom", "text":
                    f"This proof rests on {'the axioms' if len(own) > 1 else 'the axiom'} {_listed([f'`{a}`' for a in own])}, "
                    "assumed without proof. Lean's three standard axioms are not counted here."})
    if runs:
        out.append({"kind": "compiler", "text":
                    "A step of this proof is settled by running a compiled program (as `native_decide` does), "
                    "so it also relies on Lean's compiler being correct."})
    return out


_USES_SORRY_RE = re.compile(r"declaration uses .?sorry|^The proof uses .?sorry")


def _joined(said: list[dict | None]) -> dict | None:
    """What several declarations shown as one proof rest on together."""
    said = [s for s in said if s]
    if len(said) < 2:
        return said[0] if said else None
    gaps = [s.get("gap") for s in said]
    return {"unproved": sorted({n for s in said for n in s.get("unproved") or []}),
            "axioms": sorted({n for s in said for n in s.get("axioms") or []}),
            "gap": "error" if "error" in gaps else "sorry" if "sorry" in gaps else None}


def _listed(items: list[str], most: int = 5) -> str:
    if len(items) > most:
        items = items[:most] + [f"{len(items) - most} more"]
    return items[0] if len(items) == 1 else ", ".join(items[:-1]) + " and " + items[-1]


def build_document(trace: dict, source_text: str) -> Document:
    src = Source(source_text)
    consts = trace.get("consts", {})
    decls_by_start = {(d["line"], d["col"]): d for d in trace.get("decls", [])}
    tactics_by_cmd: dict[int, list[dict]] = {}
    for t in trace.get("tactics", []):
        tactics_by_cmd.setdefault(t["cmd"], []).append(t)
    indirect: dict[int, list[dict]] = {}
    for found in trace.get("indirect", []):
        kept = indirect.setdefault(found["tactic"], [])
        told = {k: v for k, v in found.items() if k != "tactic"}
        if told not in kept:
            kept.append(told)

    theorems: list[Theorem] = []
    rests: list[dict | None] = []
    ranges = [tuple(_pos(c["pos"])) for c in trace.get("commands", []) if c.get("pos")]
    for cmd in trace.get("commands", []):
        if not cmd.get("pos"):
            continue
        start, end = _pos(cmd["pos"])
        tactics = tactics_by_cmd.get(cmd["index"], [])
        kind = cmd.get("kind") or ""
        if kind not in PROOF_DECL_KINDS and not tactics:
            continue

        decl = decls_by_start.get(start)
        if decl is None and not cmd.get("name") and kind.split(".")[-1] != "example":
            # `open Nat in theorem t ...`: the command starts at `open`, the declaration
            # after it. Take the first declaration that starts inside the command.
            inside = sorted((pos, len(d["name"]), d["name"]) for pos, d in decls_by_start.items()
                            if start < pos < end)
            decl = decls_by_start[inside[0][0]] if inside else None
        name = (decl or {}).get("name") or cmd.get("name") or "example"
        tid = f"t{len(theorems)}"
        others: list[str] = []
        said = [(decl or {}).get("rests") or cmd.get("rests")]
        if kind.split(".")[-1] == "mutual":
            block = [d for pos, d in sorted(decls_by_start.items()) if start < pos < end]
            said = [d.get("rests") for d in block]
            others = [d["name"] for d in block if d["name"] != name and d.get("kind") == "theorem"]
        said = _joined(said)

        problems: list[str] = []
        status = "verified"
        for m in trace.get("messages", []):
            at = (m["line"], m["col"])
            if not (start[0] <= m["line"] <= end[0]):
                continue
            if not start <= at <= end and any(a <= at <= b for a, b in ranges):
                continue  # about another statement on the same line
            if m["severity"] == "error":
                status = "error"
                problems.append(m["text"])
            elif _USES_SORRY_RE.search(m["text"]) and status != "error":
                status = "incomplete"
                problems.append(m["text"])
        if status == "verified" and (gap := (said or {}).get("gap")):
            # A file can switch the warning about `sorry` off, or swallow what Lean reports with
            # `#guard_msgs (drop error) in`. What Lean recorded as the proof still has the gap.
            status = "error" if gap == "error" else "incomplete"
            problems.append("Lean reported an error in this proof and went on without it. The file keeps the "
                            "report from being shown." if gap == "error" else
                            "This proof uses `sorry`. The file keeps Lean's warning about it from being shown.")

        root = None
        statement = _statement(src.slice(start, end))
        # Where the proof starts, and whether all of it is one `by` block. If it is a
        # term that merely contains tactic blocks, their goals are not the theorem's.
        # (Traces from before the extractor reported this are taken to be tactic proofs.)
        body = _pos(cmd["body"])[0] if cmd.get("body") else None
        whole = cmd.get("bodyKind") == "Lean.Parser.Term.byTactic" if "body" in cmd else True
        if tactics:
            tops = _tree(tactics, src, indirect)
            if "body" in cmd and not cmd.get("body"):
                # The extractor reports no body for Mathlib's `lemma` (`theorem` under another
                # keyword) nor for a declaration after `open X in`. Read it off the source:
                # one `by` block that follows the `:=` and runs to the end of the declaration, or to
                # why a recursion ends, is the proof. (A proof by cases, `| 0 => by ...`, has no such block.)
                block = tops[0]
                after = src.slice(block.end, end).strip()
                ends = re.match(r"(?:termination_by|decreasing_by)(?![\w'])", after)
                whole = ((not after and len(tops) == 1 or bool(ends)) and block.lean_kind == "Lean.Parser.Term.byTactic"
                         and src.slice(start, block.start).rstrip().endswith(":="))
                body = block.start if whole else None
            root = Node(
                lean_kind="proof", kind="proof",
                start=min(t.start for t in tops), end=max(t.end for t in tops),
                goals_before=list(tops[0].goals_before) if whole else [], goals_after=[], used=[],
                children=tops,
            )
            _set_head_ends(root, src)
            (root,) = _simplify(root)
            _finish(root, tid, src, consts, name, _own_names(name, src.slice(start, root.start)))
            _follow(root)
            _mark_subproofs(root)
            _drop_redundant_subproofs(root)
            for node in root.walk():
                if node.kind != "proof" and not node.no_change and node.goals_before:
                    acted = node.focus()[0]
                    for inner in node.children if len(acted) == 1 else ():
                        inner.came_from = acted[0]
            root.label = "proof"
            root.defines = kind.split(".")[-1] in ("definition", "abbrev", "instance")
            table = _trap_table(root)
            names = frozenset(_shown(h["name"]) for node in root.walk() for g in node.goals_before + node.goals_after for h in g["hyps"])
            patterns = case_patterns(src.slice(start, end))
            for t in tactics:  # `| _ x ih =>`: which case that is stands in Lean's record
                if t["goalsBefore"] and (arm := _UNNAMED_CASE_RE.match(src.slice(*_pos(t["pos"])))):
                    for tag in (g.get("tag") for g in t["goalsBefore"]):
                        if tag:
                            patterns.setdefault(tag.split(".")[-1], set()).update(n for n in arm[1].split() if n != "_")
            for node in root.walk():
                node.traps, node.names = table, names
                for g in node.goals_before + node.goals_after:
                    if g.get("tag"):
                        g["bound"] = sorted(patterns.get(g["tag"].split(".")[-1], ()))
            statement = _statement(src.slice(start, body or root.start))
        elif status == "verified":
            status = "term"
        if body and not tactics:
            statement = _statement(src.slice(start, body))

        theorems.append(Theorem(
            id=tid, name=name, decl_kind=kind.split(".")[-1], statement=statement,
            pieces=bool(tactics) and not whole,
            signature=(decl or {}).get("signature") or "", doc=((decl or {}).get("doc") or "").strip(),
            start=start, end=end, status=status, problems=problems, root=root, others=others,
        ))
        rests.append(said)
    # How each statement fared, also the definitions and instances, which are not on the page.
    statuses = {d["name"]: {"error": "error", "sorry": "incomplete"}[gap] for d in trace.get("decls", [])
                if (gap := (d.get("rests") or {}).get("gap"))}
    statuses |= {t.name: t.status for t in theorems if t.status in ("error", "incomplete") and not t.others}
    for thm, said in zip(theorems, rests):
        if thm.status in ("verified", "term"):
            thm.rests = _rests(said, statuses)

    return Document(
        file=trace.get("file", ""), lean_version=trace.get("lean", ""),
        environment=trace.get("environment", ""), source=src,
        theorems=theorems, consts=consts, messages=trace.get("messages", []),
    )
