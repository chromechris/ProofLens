"""Which proof principle each set of steps uses: a direct proof, a contradiction, an induction, cases, ...

No model is asked, and nothing is guessed from the words of a proof. The extractor reads from the proof
that Lean built by which rule each step proves its claim (`Classical.byContradiction`, `Nat.rec`,
`Or.casesOn`, ...), what the step assumes on the way, and which goals it leaves (see `rulesJson` in
`lean/Main.lean`). A principle is named only where that record settles it. Where it does not, the steps
get no heading; and a proof that is direct but for one term in it says so.

`Reading` follows the goals through a proof. The steps that prove one claim are a thread: a goal that a
step leaves is taken up in the thread of that step, and where a step leaves several, each begins a thread
of its own, with its role ("Case 2 of 3", "Base case"). A block is the steps under one heading."""
from __future__ import annotations

import re
from dataclasses import dataclass, field, replace

from . import openings
from .model import (AUTOMATION, PART_KIND, REWRITERS, Node, Theorem, _as_shown, _asks_for_object, _compare, _first_word, _in_conv,
                    _one_line, _shown, meant_in)

READERS = ("exact", "mathematician", "lean_learner", "undergraduate")
_FORMULAS = ("mathematician", "undergraduate")  # these read ordinary notation, the others Lean's

# Tactics whose rule is the author's own move. An automatic tactic builds its proofs from the same rules as
# its search goes, which says nothing about the argument; and of a tactic not listed here nothing is known.
_TOLD = set("""exact refine refine' apply apply' eapply fapply intro intros rintro constructor fconstructor use use! exists
existsi rcases obtain cases cases' induction induction' by_cases by_cases! by_contra by_contra! by_contradiction match
split split_ifs if contrapose contrapose! have replace show exfalso absurd contradiction nomatch nofun wlog wlog! ext ext1
funext interval_cases fin_cases exacts case case' next left right suffices rsuffices tfae_have tfae_finish nontriviality
fun_induction fun_cases""".split())
# Of these, the ones that are given a term. A rule is the author's there only if they wrote it in the term.
_TERMS = {"exact", "refine", "refine'", "apply", "apply'", "eapply", "fapply", "exacts", "show", "use", "use!", "exists", "existsi"}
# These take something apart. How the claim is then proved is told by the steps after or below them.
_SPLITTING = {"rcases", "obtain", "cases", "cases'", "induction", "induction'", "by_cases", "by_cases!", "match", "split", "split_ifs", "if",
              "fun_induction", "fun_cases"}
_HEADED_BY_BLOCK = re.compile(
    r"(?:exact|refine'?|apply|show)\s+(?:\(\s*|fun\s+(?:(?!=>|↦|\|).)*(?:=>|↦)\s*|show\s+(?:(?!\sfrom\s|\sby\b).)*(?:\sfrom\s+)?)*\s*by\b[\s;()·<>]*$")
# Tactics that restate the goal or what is known, or name things, and prove nothing towards the claim yet.
_SET_UP = set("""intro intros rintro classical unfold show change dsimp push_neg push push_cast norm_cast norm_num simp simp_rw
simp_all rw rewrite nth_rewrite nth_rw erw revert clear clear_value rename_i rename ext ext1 funext set let letI haveI
subst subst_vars swap rotate_left rotate_right pick_goal symm beta_reduce delta generalize simpa ring_nf field_simp zify
qify rify lift simp_arith nontriviality pull norm_cast0 reduce whnf simp_wf clean_wf clean enat_to_nat pnat_to_nat basify
ring1_nf abel_nf module_nf polynomial_nf ac_nf""".split())
_INTRODUCES = {"intro", "intros", "rintro"}
_SUFFICES = {"suffices", "rsuffices"}
# After these the claim still says the same, by definition.
_RESTATES = _INTRODUCES | set("""classical show change unfold dsimp beta_reduce set let letI haveI symm subst subst_vars clear rename_i
rename revert swap reduce whnf""".split())
# Of these a new fact follows from what is known. Any other step that changes the claim and adds a fact may have assumed it.
_DERIVES = _SPLITTING | set(REWRITERS) | set("""have replace let set letI haveI subst subst_vars simp simp_all simp_rw dsimp norm_num norm_cast
push_cast push_neg push lift zify qify rify field_simp ring_nf injection injections clear rename rename_i change unfold specialize""".split())
# Tactics that go on from the claim by a step the author chose, and are no search and no principle of their own.
_PLAIN = set("""rfl rfl' eq_refl assumption assumption' calc congr congr! congrm rcongr convert convert! convert_to gconvert grw grewrite
nth_grw nth_grewrite rw! rw_mod_cast exact_mod_cast apply_mod_cast assumption_mod_cast apply_fun apply_rules trans choose choose!
filter_upwards peel inhabit introv borelize algebraize conv conv_lhs conv_rhs and_intros specialize injection injections observe
all_goals any_goals on_goal focus first try repeat repeat' repeat1 iterate with_reducible with_reducible_and_instances
with_unfolding_all with_implicit unhygienic set_option open eta_expand eta_reduce eta_struct extract_lets lift_lets generalize_proofs
expose_names refine_lift substs subst_eqs unfold_let unfold_projs move_add move_mul slice_lhs slice_rhs transfer transitivity
split_ands subst_hom_lift decreasing_by apply_rw apply_rewrite apply_rfl apply_assumption algebraize_only refold_let ac_change
let_to_have clear_aux_decl clear_ rename_bvar swap_var skip done solve as_aux_lemma with_unfolding_none fail_if_success trace
show_term""".split())
# Automatic tactics besides those that the readings speak of. Many are made for one field and one kind of goal.
_SEARCHES = AUTOMATION | set("""cat_disch aesop_cat aesop_mat aesop_graph rfl_cat infer_instance cfc_tac cfc_cont_tac cfc_zero_tac
isBoundedDefault bddDefault volume_tac toFinite_tac to_encard_tac mem_tac frac_tac mfld_set_tac map_fun_tac ghost_fun_tac init_ring
monoidal monoidal_nf monoidal_simps monoidal_coherence bicategory bicategory_nf bicategory_coherence whisker_simps coherence
pure_coherence valid restrict_tac compactness closedness inclusion membership unit_interval arith_mult ghost_simp ghost_calc
pi_upper_bound pi_lower_bound uniqueDiffWithinAt_Ici_Iic_univ eval_det eval_charpoly eval_rank primality reduce_mod_char
subsingleton order mono rel itauto cc tauto_set solve_by_elim triv saturate impossible cbv decide_cbv decreasing_tactic
compute_degree monicity ring1 ring1_nf abel1 abel_nf add_group match_scalars module_nf algebra polynomial polynomial_nf ac_nf
grobner cutsat fin_omega bv_omega bv_normalize bv_check sz_positivity pnat_positivity simp_all_arith""".split())
_CALCULATIONS = set("""ring ring1 ring_nf ring1_nf abel abel1 abel_nf group add_group noncomm_ring field_simp field norm_num norm_num1
module module_nf match_scalars algebra polynomial polynomial_nf linear_combination simp_arith norm_cast push_cast""".split())
_SIMPLIFIERS = {"simp", "simpa", "simp_all", "dsimp"}

_THERE_IS = {"Exists", "ExistsUnique", "Nonempty", "Set.Nonempty", "Finset.Nonempty"}
_EXISTENCE = ("existence", "counterexample", "unique")  # the principles that give an object
_CLAIMS = {"Function.Injective": "injectivity", "Function.Surjective": "surjectivity"}  # claims that have a name
# Rules that say no more than "a claim that is not false is true": what follows is an argument by contradiction.
_NOT_FALSE = set("""lt_of_not_ge lt_of_not_le le_of_not_gt le_of_not_lt lt_of_not_ge' lt_of_not_le' Nat.lt_of_not_ge
Nat.lt_of_not_le Nat.le_of_not_gt Nat.le_of_not_lt Nat.gt_of_not_le Nat.ge_of_not_lt of_not_not Classical.of_not_not
Decidable.of_not_not""".split())
_NOT_FALSE_VIA = set("""not_le not_lt not_not Nat.not_le Nat.not_lt Classical.not_not Decidable.not_not lt_iff_not_ge lt_iff_not_le
le_iff_not_gt le_iff_not_lt""".split())
# From `P → Q` to `¬Q → ¬P`, or from `P ↔ Q` to `¬P ↔ ¬Q`, and the same where one side is a denial already.
_TURNS_ROUND = {"not_imp_not", "not_imp_comm", "imp_not_comm", "not_iff_not", "not_iff_comm", "iff_not_comm"}
# Lemmas that say so, and how many arguments they have then: with one more they conclude `¬P` from `¬Q`, which is direct.
_CONTRAPOSES = {"mt": 3, "Function.mt": 3, "Function.mtr": 3, "Not.imp_symm": 3, "Not.decidable_imp_symm": 4, "Decidable.not_imp_symm": 4}
# From each side to the other, and so equal.
_BOTH_SIDES = set("""le_antisymm le_antisymm' ge_antisymm LE.le.antisymm LE.le.antisymm' GE.ge.antisymm antisymm antisymm' Nat.le_antisymm
eq_of_le_of_ge eq_of_le_of_le subset_antisymm superset_antisymm Set.Subset.antisymm Set.eq_of_subset_of_subset Finset.Subset.antisymm
HasSubset.Subset.antisymm HasSubset.Subset.antisymm' Multiset.Subset.antisymm dvd_antisymm dvd_antisymm' Nat.dvd_antisymm
Dvd.dvd.antisymm Dvd.dvd.antisymm'""".split())
_RELATIONS = (("⊆", "inclusion"), ("∣", "divisibility"), ("≤", "inequality"))
_OTHER_SIDE_FIRST = re.compile(r"'$|^(?:ge|superset)_antisymm$")  # of these: for `a = b` they ask for `b ≤ a` first
# Two functions are equal if they have the same values, and two sets if they have the same elements. With a pair, or
# another thing made of parts, a lemma called so says no more than that its parts are equal.
_EXTENSIONALITY = re.compile(r"(?:^|\.)(?:funext|ext'?)$")
_OF_PARTS = re.compile(r"^(?:Subtype|Prod|Sigma|PSigma|Fin|Units|Complex|ULift|Quotient)\.")
# The arguments of the lemmas that put `∃! x, p x` together from the two things it says.
_BOTH_PARTS = {"ExistsUnique.intro": {"existence": ("h₁",), "uniqueness": ("h₂",)},
               "existsUnique_of_exists_of_unique": {"existence": ("hex",), "uniqueness": ("hunique",)}}
# By these Lean decides a statement about finitely many things: it goes through them.
_GOES_THROUGH = re.compile(r"(?:^|\.)(?:inst)?decidable(?:\w*(?:Forall|Ball|BAll|LoHi)\w*)$|decidableDforallFinset", re.I)
# Principles that a step uses by citing a lemma of Mathlib's: these lemmas are called so in their own descriptions there.
_LEAST = "the well-ordering principle"
_INDUCTION_BY_NAME = re.compile(r"(?!_private\.)(?:^|[._])induction(?:_(?:on|of|from)(?:_\w+)?)?'*$")
_CITED = (
    ("the pigeonhole principle", re.compile(
        r"(?:^|\.)(?:exists_ne_map_eq_of_\w+|exists_(?:lt|le)_(?:card|sum)_fiber_of_\w+|exists_(?:card|sum)_fiber_(?:lt|le)_of_\w+"
        r"|exists_infinite_fiber|infinite_pigeonhole\w*)$")),
    ("double counting", re.compile(
        r"(?:^|\.)(?:sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow|prod_prod_bipartiteAbove_eq_prod_prod_bipartiteBelow"
        r"|card_nsmul_l[et]_card_nsmul\w*'?|card_mul_(?:le|eq)_card_mul'?)$")),
    ("the inclusion–exclusion principle", re.compile(r"(?:^|\.)inclusion_exclusion_\w+$")),
    ("Zorn's lemma", re.compile(r"(?:^|\.)(?:zorn_\w+|exists_maximal_of_(?:nonempty_)?chains_bounded)$")),
    (_LEAST, re.compile(r"^Nat\.(?:find_spec|find_min'?|sInf_mem)$")),  # the last: see `_cited`
)
# What an induction by a principle of Mathlib's goes along, where "induction on `x`" alone would leave a mathematician
# asking. Each was read off the statement of the principle.
_ALONG = (
    ("one element is added at a time", re.compile(
        r"^(?:Finset\.(?:cons_)?induction(?:_on)?|Finset\.Nonempty\.cons_induction|Multiset\.induction(?:_on)?|Set\.Finite\.induction_on)$")),
    ("from the generators to everything they generate", re.compile(r"(?:^|\.)(?:closure|adjoin)_induction$")),
    ("from the generators to their linear combinations", re.compile(r"^Submodule\.span_induction$")),
    ("from pure tensors to their sums", re.compile(r"^TensorProduct\.induction(?:On|_on)$")),
    ("from monomials to their sums", re.compile(r"^(?:Mv)?Polynomial\.induction_on'$")),
    ("from constants, by adding and by multiplying with a variable", re.compile(r"^MvPolynomial\.induction_on$")),
    ("one nonzero value is added at a time", re.compile(r"^Finsupp\.induction$")),
    ("one element is adjoined at a time", re.compile(r"^IntermediateField\.induction_on_adjoin$")),
    ("one transposition at a time", re.compile(r"^Equiv\.Perm\.swap_induction_on$")),
    ("one binary digit at a time", re.compile(r"^Nat\.binaryRec$")),
    ("up and down from 0", re.compile(r"^Int\.induction_on$")),
    ("from a generating π-system to all measurable sets, by the π-λ theorem", re.compile(r"^MeasurableSpace\.induction_on_inter$")),
)
# An induction by its form only: what it says is that a set is compact. By the hypothesis of the principle, what each part shows.
_BY_COMPACTNESS = {"IsCompact.induction_on": {"he": "For the empty set", "hmono": "For smaller sets", "hunion": "For unions",
                                              "hnhds": "Near every point"}}
# What may stand in an object that a proof "constructs", besides variables of the statement and numbers: nothing
# that takes its value from a choice, such as `Exists.choose`, `Quotient.out` or `Function.surjInv`.
_EXPLICIT = set("""fun if then else ℕ ℤ ℚ ℝ ℂ Prop Type max min succ pred id abs natAbs toNat gcd lcm fst snd val sqrt exp log sin cos
pi π range univ image preimage filter Icc Ico Ioc Ioo Iic Iio Ici Ioi empty singleton insert X C mk symm comp const factorial
card length nil cons append inl inr true false not and or refl one zero add mul neg sub inv div pow smul""".split())


@dataclass
class Principle:
    key: str
    step: Node | None = None  # the step it is read from
    data: dict = field(default_factory=dict)


@dataclass(eq=False)
class Block:
    of: "Thread"
    principle: Principle | None = None
    before: bool = False  # direct steps, before those whose principle the thread is named after
    comes_to: str | None = None  # what these steps leave to be proved, where they change the claim itself
    steps: list[tuple[Node, dict, str]] = field(default_factory=list)  # (step, claim it took up, its weight)


@dataclass(eq=False)
class Thread:
    goal: dict | None
    origin: Node | None = None  # the step that left the goal, or in whose text it is proved
    outer: "Thread | None" = None  # for an argument within an argument about the same claim
    role: dict | None = None
    unclear: bool = False  # a step of it proves its claim in a way this file cannot name
    blocks: list[Block] = field(default_factory=list)

    def __post_init__(self):
        self.blocks.append(Block(self))


def _word(step: Node) -> str:
    """The name of a tactic, without the sign in `simp!` or `aesop?`, which changes only how it goes."""
    return _first_word(step.text).rstrip("!?")


def _searches(step: Node) -> bool:
    return _word(step) in _SEARCHES


def _is_false(goal: dict | None) -> bool:
    """Whether a goal is `False`, or says that something is in the empty set, which is as impossible."""
    return goal is not None and (goal.get("sign") == "False" or goal.get("sign") == "Membership.mem" and _claim(goal).endswith(" ∈ ∅"))


def _claim(goal: dict | None) -> str:
    return _one_line(goal["target"]) if goal else ""


def _conclusion(claim: str) -> str:
    """What a claim says once everything it speaks of is given: `∃ m, n < m` of `∀ n, 0 < n → ∃ m, n < m`."""
    return _opened(claim)[1]


def _opened(claim: str) -> tuple[list[str], str]:
    """The hypotheses of a claim, and its conclusion."""
    hypotheses = []
    while True:
        if re.match(r"[∀Π]\s", claim):  # and not `∀ᶠ x in l, ...`
            depth = 0
            for i, ch in enumerate(claim):
                depth += (ch in "([{⟨") - (ch in ")]}⟩")
                if depth == 0 and ch == ",":
                    break
            else:
                return hypotheses, claim
            claim = claim[i + 1:].strip()
        elif sides := _two_sides(claim, "→"):
            hypotheses.append(sides[0])
            claim = sides[1]
        else:
            return hypotheses, claim


def _two_sides(claim: str, sign: str = "↔") -> tuple[str, str] | None:
    """`P` and `Q` of the claim `P ↔ Q` or `P → Q`, `a` and `b` of `a = b`. None if another sign holds the claim together."""
    outside = {"↔": "", "→": "↔", "=": "↔→∧∨¬"}[sign]  # these bind less tightly
    depth, cut = 0, None
    for i, ch in enumerate(claim):
        depth += (ch in "([{⟨") - (ch in ")]}⟩")
        if depth:
            continue
        if ch in "∀∃" or claim.startswith("fun ", i) and claim[max(i - 1, 0)] in " f":
            break  # what follows is said of the variable
        if ch in outside or cut is not None and sign != "→" and claim.startswith(f" {sign} ", i - 1):
            return None
        if cut is None and i and claim.startswith(f" {sign} ", i - 1):
            cut = i
    return None if cut is None else (_bare(claim[:cut].strip()), _bare(claim[cut + 1:].strip()))


def _bare(text: str) -> str:
    """`(P x)` without its brackets, if they belong together."""
    if not (text.startswith("(") and text.endswith(")")):
        return text
    depth = 0
    for i, ch in enumerate(text):
        depth += (ch == "(") - (ch == ")")
        if depth == 0:
            return text[1:-1] if i == len(text) - 1 else text
    return text


def _taken_up(c: Node) -> list[dict]:
    """The goals that the steps written inside a step begin with: one for each of its cases."""
    begun, made = {}, set()
    for k in c.children:
        if k.goals_before and not k.no_change and not k.synthetic and k.lean_kind != PART_KIND:
            begun |= {g["id"]: g for g in k.focus()[0] if g["id"] not in made and g["id"] not in begun}
            made |= {g["id"] for g in k.goals_after}
    return list(begun.values())


def _fact_named(goal: dict, name: str | None) -> str | None:
    return next((_one_line(h["type"]) for h in goal["hyps"] if name and h.get("isProp") and h["name"] == name), None)


def _known_as(h: dict) -> str:
    return h.get("fvar") or h["name"]


def _new_facts(before: dict | None, after: dict) -> list[dict]:
    had = before["hyps"] if before else []
    return [h for h in _compare(had, after["hyps"])[0] if h.get("isProp") and h["name"] != "inst✝"]


def _as_fact(h: dict) -> str:
    return f"{_shown(h['name'])} : {_one_line(h['type'])}"


def _is_variable(term: str | None, goal: dict | None) -> bool:
    return bool(term) and goal is not None and any(_shown(h["name"]) == term for h in goal["hyps"])


class Reading:
    """The threads of one proof, and the block that each of its steps stands in."""

    def __init__(self, thm: Theorem):
        self.thm = thm
        self.block: dict[str, Block] = {}
        self.thread: dict[str, Thread] = {}  # by the goal
        self.splits: dict[str, tuple[Principle, dict]] = {}  # by the step: what its cases are told by
        self.given: dict[str, bool] = {}  # by the variable: whether the statement gives it, or it is one of any
        self.details: set[str] = set()  # rules of a rewrite, links of a chain, steps in a `conv`: how one step goes
        self.idle: set[str] = set()  # steps that leave every goal as it is, or only put them in another order
        self.apart: set[str] = set()  # steps whose assumption leads to a contradiction in the steps after them
        self.root = thm.root
        self.known = self.root is not None and any(n.rules is not None for n in self.root.walk())
        if not self.known:
            return
        opening = self.root.opening_goal()
        self.top = Thread(opening, role=_direction(self.thm.signature, opening, opening["hyps"]) if opening else None)
        self.block[self.root.id] = self.top.blocks[0]
        if opening:
            self.thread[opening["id"]] = self.top
            self.given = {_known_as(h): True for h in opening["hyps"]}
        self.taken = {g["id"] for n in self.root.walk() if n.goals_before and not n.no_change for g in n.focus()[0]}
        self._walk(self.root, self.top, [])
        self.recursion = next((n for n in self.root.walk() if n.own_use), None)

    # --- following the goals ------------------------------------------------------------------------

    def _walk(self, node: Node, within: Thread, lift: list[Node]) -> None:
        for c in node.children:
            took = [] if c.no_change or not c.goals_before else c.focus()[0]
            if c.lean_kind == PART_KIND or c.synthetic or not c.goals_before or (took and _in_conv(took[0])):
                # One rule of a rewrite, a link of a calculation, a step in a `conv` block: part of the step around it.
                self.block[c.id] = within.blocks[-1]
                self.details.add(c.id)
                for g in c.goals_before + c.goals_after:
                    self.thread.setdefault(g["id"], within)
                self._walk(c, within, [])
            elif c.no_change:
                self.idle.add(c.id)
                thread = self.thread.get(c.goals_before[0]["id"], within)
                self.block[c.id] = thread.blocks[-1]
                self._walk(c, thread, [])
            else:
                self._take(c, node, within, lift)

    def _take(self, c: Node, parent: Node, within: Thread, lift: list[Node]) -> None:
        moves = []  # (goals taken up, goals left) of each time Lean ran the step
        for before, after in c.runs or [(c.goals_before, c.goals_after)]:
            old, new = {g["id"] for g in before}, {g["id"] for g in after}
            took, left = [g for g in before if g["id"] not in new], [g for g in after if g["id"] not in old]
            if took:
                moves.append((took, left))
        starts, later = [], set()  # goals taken up that no earlier run of this step left
        for took, left in moves:
            starts += [g for g in took if g["id"] not in later and not any(g["id"] == s["id"] for s in starts)]
            later |= {g["id"] for g in left}
        for g in starts:
            if g["id"] not in self.thread:
                self.thread[g["id"]] = self._begin(g, parent, within)
        threads = list(dict.fromkeys(self.thread[g["id"]] for g in starts))
        if len(threads) > 1 and all(t.role and t.role["kind"] == "side" and t.origin is threads[0].origin and not t.blocks[-1].steps for t in threads):
            threads = [Thread(starts[0], origin=threads[0].origin, role={"kind": "sides"})]  # `all_goals ...` for what a rewrite asked for
            self.thread |= {g["id"]: threads[0] for g in starts}
        thread = threads[0] if len(threads) == 1 else self._common(threads)
        for took, left in moves:
            for g in left:
                self._note_variables(c, took[0], g)
        if c.lean_kind == _ENDS and thread.origin is parent:
            thread.role = {"kind": "ends"}
        inner = {g["id"] for k in c.children if k.lean_kind != PART_KIND and not k.synthetic and not k.no_change
                 for g in (k.focus()[0] if k.goals_before else [])}
        if c.kind == "case" or inner & {g["id"] for g in starts}:
            # A bullet, `t <;> s`, `all_goals t`, `(t; s)`: what is done is told by the steps in it.
            self.block[c.id] = thread.blocks[-1]
            self._walk(c, thread, [] if c.kind == "case" or c.is_subproof else lift + [c])
            was, now, inside = self.block[c.id], thread.blocks[-1], {n.id for n in c.walk()}
            if c.kind != "case" and now.principle and now.principle.step and now.principle.step.id in inside \
                    and not any(step.id in inside and weight != "set up" for step, _, weight in was.steps):
                self.block[c.id] = now  # an argument that has a name begins with this step
            for took, left in moves:
                for g in left:
                    self.thread.setdefault(g["id"], self.thread.get(took[0]["id"], thread))
            if c.kind != "case" and len(moves) == 1:
                self._count_together(c, thread, [self.thread[g["id"]] for g in moves[0][1]])
            return

        word = _first_word(c.text)
        begun = [t for t in threads if any(b.steps for b in t.blocks)]
        if word == "exacts" and len(threads) == len(starts) > 1 and len(begun) == 1:
            # One term for each goal: what was begun for one of them ends here, and the others are done in passing.
            for goal in starts:
                thread = self.thread[goal["id"]]
                for principle in self._principles(c, word, [goal], [([goal], [])]):
                    thread = self._name(thread, principle, c, goal, lift)
                thread.blocks[-1].steps.append((c, goal, "step"))
                if thread is begun[0] or thread.outer is begun[0]:
                    self.block[c.id] = thread.blocks[-1]
            self._walk(c, begun[0], [])
            return
        if _alike(starts[0]) and thread.role is None and all(weight == "set up" for b in thread.blocks for _, _, weight in b.steps):
            thread.role = {"kind": "uniqueness"}  # two objects of which the same is known are shown to be equal
        found = [] if c.kind != "step" else self._principles(c, word, starts, moves)
        if found and len(threads) > 1 and any(
                t.origin and t not in threads and any(t.origin is own.origin for own in threads) for t in self.thread.values()):
            found, thread.unclear = [], True  # `all_goals first | simp | cases h`: only some of the claims are proved so
        self.block[c.id] = thread.blocks[-1]
        weight = "set up" if not found and self._one_case(c, word) else self._weight(c, word, starts[0], moves)
        if found:
            for principle in found:
                thread = self._name(thread, principle, c, starts[0], lift)
            thread.blocks[-1].steps.append((c, starts[0], weight))
            self.splits[c.id] = (found[-1], self._rule(c, starts[0]))
        else:
            thread.blocks[-1].steps.append((c, starts[0], weight))
            thread.unclear |= c.kind == "step" and self._strange(c, word, starts[0])
        for took, left in moves:
            self._hand_on(c, word, thread if len(threads) == 1 or found else None, took, left, found)
        self._walk(c, thread, [])

    def _count_together(self, c: Node, thread: Thread, left: list[Thread]) -> None:
        """The cases that a combination of steps leaves are counted through, where one split follows on another.
        After `constructor <;> rcases h with h | h` they are cases of several claims, and so parts of the proof."""
        within = {n.id for n in c.walk()}
        if len({id(t) for t in left}) < len(left) or not left or not all(
                t.role and t.role["kind"] == "case" and t.origin and t.origin.id in within for t in left):
            return
        if any(t.role["of"] != len(left) for t in left):
            between = [self.thread[g["id"]] for n in c.walk() for g in n.goals_before if g["id"] in self.thread]
            kind = "part" if any(t.role and t.role["kind"] != "case" and t.origin and t.origin.id in within for t in between) else "case"
            for i, t in enumerate(left, 1):
                t.role = {"kind": kind, "at": i, "of": len(left)}
            now = thread.blocks[-1].principle
            if kind == "case" and now and now.key in ("cases", "exhaustion") and now.step and now.step.id in within:
                now.data["together"] = len(left)

    @staticmethod
    def _one_case(c: Node, word: str) -> bool:
        """`match h with | ⟨k, hk⟩ => ...`: something is taken apart, and the proof of the claim goes on inside."""
        return word in ("match", "if", "cases", "induction") and len(_taken_up(c)) == 1 and len(c.goals_after) < len(c.goals_before)

    def _up(self, thread: Thread) -> Thread | None:
        """The thread that this one is a part of."""
        if thread.outer:
            return thread.outer
        return self.block[thread.origin.id].of if thread.origin and thread.origin.id in self.block else None

    def _line_up(self, thread: Thread | None) -> list[Thread]:
        found = []
        while thread is not None and thread not in found:
            found.append(thread)
            thread = self._up(thread)
        return found

    def _common(self, threads: list[Thread]) -> Thread:
        lines = [self._line_up(t) for t in threads]
        return next((t for t in lines[0] if all(t in line for line in lines[1:])), self.top)

    def _begin(self, goal: dict, parent: Node, within: Thread) -> Thread:
        """A goal that no step before has left: one that the text of `parent` proves on the way, or a case of it."""
        if parent.goals_before and not parent.no_change:
            self._note_variables(parent, parent.focus()[0][0], goal)
        if _HEADED_BY_BLOCK.match(_one_line(parent.own_text())):
            return within  # `exact fun x hx => by ...`: the block goes on with the very claim
        if parent.id not in self.splits and self._one_case(parent, _first_word(parent.text)):
            return within
        thread = Thread(goal, origin=parent)
        if parent.id in self.splits:
            principle, rule = self.splits[parent.id]
            thread.role = self._role_by_name(principle, rule, goal, parent)
        elif parent is self.root and self.thm.pieces:
            thread.role = _direction(self.thm.signature, goal, goal["hyps"])
        elif _first_word(parent.text) in _SUFFICES and parent.goals_before and not parent.no_change:
            took = parent.focus()[0]
            if len(took) == 1 and _claim(took[0]) == _claim(goal):
                thread.role = {"kind": "enough"}
        return thread

    def _note_variables(self, c: Node, took: dict, left: dict) -> None:
        """Whether a variable that a step brings in stands for any object, or for one that was said to exist."""
        word, had = _first_word(c.text), {h["name"]: h for h in took["hyps"]}
        over = re.match(r"(?:induction|cases)'?\s+([^\s,]+)|match\s+(\S+)\s+with\b", c.text)
        over = had.get(next(filter(None, over.groups())), {"isProp": True}) if over and " using " not in c.text else None
        for h in left["hyps"]:
            if h.get("isProp") or _known_as(h) in self.given:
                continue
            before = had.get(h["name"])
            if before and before["type"] == h["type"]:
                self.given[_known_as(h)] = self.given.get(_known_as(before), False)  # the same, under another number
            elif word in _INTRODUCES or word in ("ext", "ext1", "funext"):
                self.given[_known_as(h)] = "⟨" not in c.text
            elif over is not None:
                self.given[_known_as(h)] = not over.get("isProp")
            elif word in ("set", "let") and h.get("value"):
                self.given[_known_as(h)] = self._explicit(h["value"], left)
            else:
                self.given[_known_as(h)] = False

    def _explicit(self, term: str, *goals: dict) -> bool:
        """Whether a term is put together from variables that are given, numbers, and what is in `_EXPLICIT`."""
        there = {_shown(h["name"]): h for g in goals for h in g["hyps"]}
        bound = {name for names in re.findall(r"(?:\bfun|λ)\s+([^=↦]*?)\s*(?:=>|↦)|\{\s*([^|{}]*?)\s*\|", term)
                 for name in re.findall(r"[^\W\d][\w'✝₀-₉]*", " ".join(names).split(" : ")[0])}
        for word in re.findall(r"[^\W\d][\w'✝₀-₉]*(?:\.[\w'✝₀-₉]+)*", term):
            first, *more = word.split(".")
            if first in there and first not in bound:
                if there[first].get("isProp") or not self.given.get(_known_as(there[first])):
                    return False
            elif first not in bound and not (first[0].isupper() and more or first in _EXPLICIT):
                return False
            if any(part not in _EXPLICIT and not part.isdigit() and not part[0].isupper() for part in more) or more and more[-1][0].isupper():
                return False
        return "⋯" not in term

    def _name(self, thread: Thread, principle: Principle, c: Node, goal: dict, lift: list[Node]) -> Thread:
        """Names what follows after `principle`: the thread, or an argument of its own inside it."""
        block = thread.blocks[-1]
        since = self._since(block, principle)
        first = block.principle is None and len(thread.blocks) == 1
        if principle.key == "vacuous":
            own = (thread.role or {}).get("holds")  # what makes the case is no assumption of the proof's own
            own = [own] if isinstance(own, str) else own if isinstance(own, list) else [own["fact"]] if own and "fact" in own else []
            principle.data["supposing"] = any(_supposes(step, own) for step in [step for b in thread.blocks for step, _, _ in b.steps] + [c])
        if first and not _leads(block.steps[:since], 0 if principle.key in _EXISTENCE else 1):
            block.principle = principle
            # The heading stands above steps that change the claim: what is denied is not the claim one reads there.
            principle.data["reduced"] = any(_first_word(step.text) not in _INTRODUCES for step, _, _ in block.steps)
            if principle.data.get("times"):  # the claim comes down to several others, and not to this one
                return thread
            if any(weight == "step" for _, _, weight in block.steps[:since]) and (
                    principle.key in ("contrapositive", "vacuous", "both sides", "iff", "induction")
                    or principle.key == "contradiction" and not principle.data.get("negation")):
                principle.data["of"] = _claim(block.steps[since][1] if since < len(block.steps) else goal)
            self._of_which(principle, block.steps, goal)
            return thread
        now = block.principle
        if now and now.key == principle.key and any(goal["id"] == g["id"] for g in now.data.get("left", ())):
            if now.key == "existence" and now.data.get("witness") and principle.data.get("witness"):
                # `use a` and then `use b`: one object after the other for `∃ x y, ...`.
                now.data["witness"] += principle.data["witness"]
                now.data["constructed"] &= principle.data["constructed"]
                now.data["left"] = principle.data["left"]
                return thread
            if now.key == "contradiction" and not now.data.get("negation") and principle.data.get("negation"):
                # `apply by_contradiction` and then `intro h`: the one assumption, made in two steps.
                now.data["assumes"] = principle.data.get("assumes") or now.data.get("assumes")
                return thread
        if first:
            block.before = True
            claims = [_claim(claim) for _, claim, _ in block.steps[:since + 1]] + ([] if since < len(block.steps) else [_claim(goal)])
            if any(weight == "step" and claims[i] != claims[i + 1] for i, (_, _, weight) in enumerate(block.steps[:since])):
                block.comes_to = "" if principle.data.get("times") or claims[-1] == claims[0] else claims[-1]
            new = Block(thread, principle)
            thread.blocks.append(new)
        else:
            thread = Thread(goal, outer=thread)
            new = thread.blocks[0]
            new.principle = principle
        new.steps, block.steps = block.steps[since:], block.steps[:since]
        self._of_which(principle, new.steps, goal)
        for node in [step for step, _, _ in new.steps] + [c]:
            for n in node.walk():
                if self.block.get(n.id) is block:
                    self.block[n.id] = new
        before = {step.id for step, _, weight in block.steps if weight != "set up"}
        for node in lift:  # `t <;> s` goes with the argument that is made in it, unless another one comes first there
            if self.block.get(node.id) is block and not before & {n.id for n in node.walk()}:
                self.block[node.id] = new
        return thread

    def _of_which(self, principle: Principle, steps: list[tuple[Node, dict, str]], goal: dict) -> None:
        """Where the object given is one for another statement than the one that the heading stands above, the heading says so."""
        if principle.key != "existence" or not self._asserts_existence(goal):
            return
        began = next((claim for step, claim, _ in steps if _first_word(step.text) not in _INTRODUCES), goal)
        one, other = (re.match(r"∃ \(?([^\s,:)]+)", _conclusion(_claim(g))) for g in (began, goal))
        there = self._asserts_existence(began)
        if not there or any(_first_word(step.text) in _SUFFICES for step, _, _ in steps) or one and other and one[1] != other[1]:
            principle.data |= {"of": _claim(goal), "another": there}

    @staticmethod
    def _since(block: Block, principle: Principle) -> int:
        """From which step of the block on the steps already serve the principle: with an existence proof
        those that lead to the object given, with assumptions that contradict each other all of them, or
        those from the first assumption on that the proof makes itself, and all of them too where the
        last step only puts together the two halves proved before."""
        named = next((i for i, (step, _, _) in enumerate(block.steps, 1) if block.principle and step is block.principle.step), 0)
        if principle.key == "tfae" or principle.key in ("iff", "both sides") and not principle.data.get("left"):
            return named
        at = len(block.steps)
        if principle.key == "vacuous":
            at = next((i for i, (step, _, _) in enumerate(block.steps) if _supposes(step)), at if _supposes(principle.step) else 0)
            while at > 0 and block.steps[at - 1][2] == "set up":
                at -= 1
        if principle.key in _EXISTENCE:
            while at > named and block.steps[at - 1][1].get("sign") in _THERE_IS:
                at -= 1
        return max(at, named)

    def _hand_on(self, c: Node, word: str, thread: Thread | None, took: list[dict], left: list[dict],
                 found: list[Principle]) -> None:
        """In which threads the goals that a step left are taken up."""
        thread = thread or self.thread[took[0]["id"]]
        if not left:
            return
        principle = found[-1] if found else None
        rule = self._rule(c, took[0]) if len(took) == 1 else {}
        roles = self._roles(principle, rule, took[0], left) if principle else {}
        if not principle and word in REWRITERS and (asked := {g["id"] for g in c.side_goals()}):
            roles = {g["id"]: {"kind": "side"} for g in left if g["id"] in asked}  # all that is left, where `rw` closed the goal itself
        if len(left) == 1 and left[0]["id"] not in roles:
            thread = self._now_false(c, thread, rule, took[0], left[0], found)
            self.thread[left[0]["id"]] = thread
            return
        goes_on = None
        if not principle:
            now = thread.blocks[-1].principle
            if rule.get("by") == "And.intro" and now and now.key == "unique" and any(took[0]["id"] == g["id"] for g in now.data["left"]):
                roles = self._roles(now, rule, took[0], left)  # `use a` for `∃! x, p x`, and then `constructor`
            elif word in REWRITERS:
                rest = [g for g in left if g["id"] not in roles]
                goes_on = rest[0] if rest else None
                roles |= {g["id"]: {"kind": "side"} for g in rest[1:]}
            elif word in _SUFFICES and _claim(left[-1]) != _claim(took[0]) and not _new_facts(took[0], left[-1]):
                goes_on, using = left[-1], left[:-1]  # what is enough comes last: it is what remains to be proved
                roles = {g["id"]: {"kind": "enough", **({"at": i, "of": len(using)} if len(using) > 1 else {})} for i, g in enumerate(using, 1)}
            else:
                same = [g for g in left if _claim(g) == _claim(took[0]) and _new_facts(took[0], g)]
                goes_on = same[0] if len(same) == 1 else None
                if goes_on:  # `have h : P`, with `P` to be proved first, or `have h := lemma ?_`, with what the lemma asks for
                    added = {_one_line(h["type"]) for h in _new_facts(took[0], goes_on)}
                    roles = {g["id"]: {"kind": "fact" if _claim(g) in added else "side"} for g in left if g is not goes_on}
        parts = [g["id"] for g in left if g["id"] in self.taken] or [g["id"] for g in left]
        for g in left:
            if g is goes_on:
                self.thread[g["id"]] = thread
                continue
            new = Thread(g, origin=c, role=roles.get(g["id"]) or (
                {"kind": "part", "at": parts.index(g["id"]) + 1, "of": len(parts), "claim": _CLAIMS.get(g.get("sign"))}
                if g["id"] in parts and len(parts) > 1 else None))
            self.thread[g["id"]] = self._now_false(c, new, rule, took[0], g, found)

    def _now_false(self, c: Node, thread: Thread, rule: dict, took: dict, left: dict, found: list[Principle]) -> Thread:
        """Where a step leaves `False` to be derived from something it newly assumes, the steps after it
        argue by contradiction, whatever the rule was by which the step used that."""
        if _is_false(took) or not self._impossible(left):
            return thread
        facts = _new_facts(took, left)
        if found:
            # `refine ⟨fun h => Set.disjoint_left.mpr fun x hx hx' => ?_, ...⟩`: `h` is given in this direction, the others are not.
            sides = _two_sides(_claim(took)) if found[-1].key == "iff" else None
            if not sides or (thread.role or {}).get("kind") not in ("forward", "backward"):
                return thread
            given, claim = sides if thread.role["kind"] == "forward" else sides[::-1]
            facts = [h for h in facts if _one_line(h["type"]) != given]
            if claim == "False" or len(facts) == len(_new_facts(took, left)):
                return thread
        if not facts:
            return thread
        self.apart.add(c.id)
        inner = Thread(left, outer=thread) if not (thread.goal is left) else thread
        inner.blocks[0].principle = Principle("contradiction", c, {"assumes": _assumptions(c, facts)})
        return inner

    def _impossible(self, goal: dict) -> bool:
        """Whether something impossible is to be derived: `False`, or `x ∈ ∅`. But if `s ∩ t = ∅` is known, `x ∈ ∅`
        says `x ∈ s ∩ t`, and a proof that rewrites it so proves something true."""
        if goal.get("sign") == "False" or not _is_false(goal):
            return goal.get("sign") == "False"
        for n in self.root.walk():
            if n.kind == "step" and not n.no_change and any(g["id"] == goal["id"] for g in n.goals_before) \
                    and all(g["id"] != goal["id"] for g in n.goals_after):
                left = n.focus()[1]
                if left and not any(map(_is_false, left)):
                    return False
                goal = next(filter(_is_false, left), goal)
        return True

    # --- what a step does ---------------------------------------------------------------------------

    @staticmethod
    def _rule(c: Node, goal: dict) -> dict:
        return next((r for r in c.rules or () if r.get("goal") == goal["id"]), {})

    def _weight(self, c: Node, word: str, goal: dict, moves: list) -> str:
        """"set up", "fact" (something new is proved on the way) or "step"."""
        if _HEADED_BY_BLOCK.match(_one_line(c.own_text())):
            return "set up"
        if any(len(made) != 1 for _, made in moves):  # where a step is run on several goals, each time by itself
            return "step"
        left = moves[0][1]
        if word in _SET_UP:
            return "set up"
        if word in ("obtain", "rcases", "cases", "cases'", "have", "replace"):
            source = re.search(r":=\s*(.+)$", c.text, re.S) if word in ("obtain", "have", "replace") \
                else re.match(r"(?:rcases|cases'?)\s+(?:[\w']+\s*:\s*)?(.+?)(?:\s+with\b.*)?$", c.text, re.S)
            if source and _is_variable(source[1].strip(), goal):
                return "set up"  # `obtain ⟨k, hk⟩ := h`: what is known already is taken apart
        return "fact" if _claim(left[0]) == _claim(goal) and _new_facts(goal, left[0]) else "step"

    def _strange(self, c: Node, word: str, goal: dict) -> bool:
        """Whether a step without a principle does something that a direct proof does not do, or may do so: of a
        tactic that no list here has, such as one that a project defines for itself, nothing is known."""
        rule = self._rule(c, goal)
        if word in _TOLD or _searches(c) or rule.get("inside"):
            return False
        if word and word not in _PLAIN | _SET_UP | _DERIVES:  # a pattern of an `intro` that is read as a step has no word
            return True
        premises = rule.get("premises") or []
        return bool(rule.get("refutes") or len(premises) > 1 or any(n for _, n in premises)
                    or rule.get("anything") and not _is_false(goal))

    def _principles(self, c: Node, word: str, starts: list[dict], moves: list) -> list[Principle]:
        """What the rule of a step says, in the order in which the principles are used."""
        found, everything = [], []
        for goal in starts:
            left = [g for took, made in moves if any(t["id"] == goal["id"] for t in took) for g in made]
            everything += left
            found.append(self._principles_for(c, word, goal, self._rule(c, goal), left))
            for principle in found[-1]:
                principle.data.setdefault("left", left)
        if any([(p.key, p.data.get("negation")) for p in each] != [(p.key, p.data.get("negation")) for p in found[0]] for each in found[1:]):
            return []  # the step does one thing to one goal and another to the next
        if len(starts) > 1:
            for i, principle in enumerate(found[0]):
                alike = {k for k in ("count", "kind", "sides", "negation", "premises", "by", "witness", "constructed")
                         if k in principle.data and all(each[i].data.get(k) == principle.data[k] for each in found)}
                principle.data = {k: v for k, v in principle.data.items() if k in alike} | {"times": len(starts), "left": everything}
        return found[0]

    def _principles_for(self, c: Node, word: str, goal: dict, rule: dict, left: list[dict]) -> list[Principle]:
        said = lambda key, **data: Principle(key, c, data)
        by, sign = rule.get("by", ""), goal.get("sign")
        if len(left) < 2 and (turned := _turned_round(c) if word in REWRITERS else _turned_by_simp(c, goal, left)):
            return [said("contrapositive", **_contraposed(goal, [turned]))]
        if _searches(c):
            # Of a search only this is certain: that it closes a goal because what is known there contradicts itself.
            told = rule.get("anything") and not rule.get("assumes") and not left and sign not in ("Not", "Ne") and not _is_false(goal)
            return [said("vacuous", found=word)] if told else []
        if word in ("ext", "ext1") and "|" in c.text and len(left) > 1:
            return [said("cases", count=len(left))]  # `ext (i | i)`
        if word not in _TOLD or not rule or rule.get("inside") or word in {"have", "replace"} | _SUFFICES:
            return []  # `inside`: the rule is one that a `by` block written in the step uses, which is read for itself
        if word in _TERMS and not self._written(by, c):
            return []
        if word.startswith("wlog"):
            holds = (rule.get("cases") or [None])[0]
            return [said("wlog", assumes=holds)] if left else []
        if word in ("interval_cases", "fin_cases"):
            on = re.match(r"\w+\s+([^\s,]+)", c.text)
            about = next((h for h in goal["hyps"] if on and _shown(h["name"]) == on[1]), None)
            if about and about.get("isProp"):  # `fin_cases h` for `h : x ∈ {1, 2, 3}`
                member = re.match(r"([\w'₀-₉]+) ∈ ", _one_line(about["type"]))
                value = member[1] if member else None
            else:
                value = on[1] if about else None
            return [said("exhaustion", on=value, count=len(left))] if len(left) > 1 else []
        if word.startswith("contrapose"):
            return [said("contrapositive", **_contraposed(goal, left))] if "contrapos" in by.lower() or not by else []

        out: list[Principle] = []
        premises = rule.get("premises") or []
        hypotheses = sum(n for _, n in premises)
        now_false = _is_false(goal)
        if rule.get("negated") and not now_false:
            out.append(said("contradiction", negation=True, assumes=self._what_is_denied(c, word, goal, rule, left)))
            now_false = True
        if hypotheses:
            out.append(self._induction(c, goal, rule))
        elif left and not rule.get("cases") and _INDUCTION_BY_NAME.search(by):
            out.append(said("induction", kind="principle", by=by, named=True))  # it is about one kind of claim, or about more than `P n`
        elif rule.get("refutes"):
            if not now_false and self._denied(goal, rule, left):
                out.append(said("contradiction", assumes=_assumed(goal, rule, left)))
        elif len(premises) > 1:
            if len(left) != 1:  # with one left, the others were settled in passing
                stated = [s and _one_line(s) for s in rule.get("cases") or []]
                # `cases h : f n`: what `h` says in each case is what the case is.
                named = re.match(r"(?:r?cases'?|obtain|match|induction'?)\s+([^\W\d][\w'₀-₉]*)\s*:\s", c.text)
                if named:
                    stated = [_fact_named(g, named[1]) for g in left or _taken_up(c)]
                if word == "fun_cases":
                    stated = []  # what the function is in each case, and not what the case is
                out.append(said("cases", count=len(left) or len(premises), stated=stated, named=named and named[1],
                                follows=_defined(by) if word == "fun_cases" else None))
        elif rule.get("anything"):
            if not now_false:
                out.append(said("vacuous"))
        elif word in _SPLITTING:
            pass
        elif by == "Iff.intro":
            out.append(said("iff"))
        elif by in _BOTH_PARTS:
            out.append(said("unique"))
        elif by in ("Exists.intro", "Nonempty.intro") and rule.get("object") is not False and self._asserts_existence(goal):
            witness = [w and "__" not in w and not w.startswith("let ") and _one_line(w) or None for w in rule.get("witness") or []
                       if not (w or "").startswith("inferInstance")]  # what Lean finds itself is no object that the proof gives
            key = "unique" if sign == "ExistsUnique" or "∃!" in _conclusion(_claim(goal))[:2] else \
                "counterexample" if self._began_as(goal, "¬∀") else "existence"
            out.append(said(key, witness=witness, constructed=self._constructed(witness, goal, left)))
        elif by in _CONTRAPOSES and rule.get("given") == _CONTRAPOSES[by] or by in ("Iff.mp", "Iff.mpr") and rule.get("given", 0) < 5 \
                and (rule.get("via") or "").rpartition(".")[2] in _TURNS_ROUND:
            out.append(said("contrapositive", **_contraposed(goal, left)))
        elif (by in _NOT_FALSE or by in ("Iff.mp", "Iff.mpr") and rule.get("via") in _NOT_FALSE_VIA) \
                and rule.get("refuting", {}).get("others") == 0 and not now_false and self._denied(goal, rule, left):
            out.append(said("contradiction", assumes=_assumed(goal, rule, left)))
        elif by in _BOTH_SIDES:
            out.append(said("both sides", sides=_sides(goal, left, by)))
        elif by == "And.intro" and len(left) == 2 and (named := self._made_both(goal)):
            out.append(said("both sides", sides=_sides(goal, left, named)))
        elif word == "tfae_finish":
            out.append(said("tfae"))
        if not out and not now_false and len(left) == 1 and self._impossible(left[0]) and (facts := _new_facts(goal, left[0])):
            # `refine Set.disjoint_left.mpr fun x hx hx' => ?_`: whatever the rule, `False` is to be derived from what is new.
            out.append(said("contradiction", assumes=_assumptions(c, facts)))
        return out

    def _made_both(self, goal: dict) -> str | None:
        """The lemma by which the step before made `a ≤ b ∧ b ≤ a` of the claim `a = b`, if it did."""
        thread = self.thread.get(goal["id"])
        steps = thread.blocks[-1].steps if thread else []
        if not steps or steps[-1][1].get("sign") != "Eq":
            return None
        named = [lemma for n in steps[-1][0].walk() for lemma in n.lemmas] + re.findall(r"[\w.']+", steps[-1][0].text)  # `simp` keeps no names
        return next((lemma for lemma in named if lemma.endswith("antisymm_iff")), None)

    def _denied(self, goal: dict, rule: dict, left: list[dict]) -> bool:
        """Whether it is assumed that the claim is false: in the term, by the step, or by the next one on what it
        leaves. If not, that the claim is not false is a known fact, and nothing is led to a contradiction."""
        if len(left) != 1:
            return not left and "refuting" in rule
        if _new_facts(goal, left[0]):
            return True
        after = (rule for n in self.root.walk() if (rule := self._rule(n, left[0])))
        return bool(next(after, {}).get("negated"))

    @staticmethod
    def _written(by: str, c: Node) -> bool:
        """Whether the author wrote the rule by which a term proves its claim, and did not leave it to a tactic."""
        text, last = c.own_text(), by.rpartition(".")[2]
        if last in ("dite", "ite"):
            return bool(re.search(r"\bif\b", text))
        if "⟨" in text and last == "intro" or _first_word(text) in ("use", "use!", "exists", "existsi"):
            return True
        if re.match(r"match_\d+$", last) or last in ("casesOn", "rec", "noConfusion", "noConfusionType"):
            return bool(re.search(r"\bmatch\b|\|.*(?:=>|↦)|\bnomatch\b|\bnofun\b|\.(?:casesOn|rec|recOn|elim|noConfusion)\b|\bif\b", text, re.S)) \
                or bool(re.search(rf"\b{re.escape(by.partition('.')[0])}\.{last}\b", text))
        return not by or bool(re.search(rf"(?<![\w'])(?:{re.escape(last)})(?![\w'])", text))

    def _began_as(self, goal: dict, start: str) -> bool:
        """Whether the claim that a goal goes back to, with nothing but restatements since, begins so."""
        thread = self.thread.get(goal["id"])
        return bool(thread and thread.goal and _claim(thread.goal).startswith(start) and thread.blocks[-1].principle is None
                    and all(weight == "set up" for _, _, weight in thread.blocks[-1].steps))

    @staticmethod
    def _asserts_existence(goal: dict) -> bool:
        """`Even n` and `a ∣ b` are proved by giving something too, and are not called existence statements."""
        return goal.get("sign") in _THERE_IS or goal.get("sign") in ("∀", "→") and _conclusion(_claim(goal)).startswith("∃") \
            or bool(re.search(r" ∈ \{[^{}|]* \| ∃[^{}]*\}$", _claim(goal)))

    def _constructed(self, witness: list[str | None], goal: dict, left: list[dict]) -> bool:
        """Whether the object given is put together from what the statement is about, and not taken from
        something else that is known to exist."""
        return bool(witness) and all(w and self._explicit(w, goal, *left) for w in witness)

    @staticmethod
    def _what_is_denied(c: Node, word: str, goal: dict, rule: dict, left: list[dict]) -> str | None:
        """What a claim denies, for a step that assumes it: `a = b` for the claim `a ≠ b`."""
        assumed = rule.get("assumes") or []
        facts = _new_facts(goal, left[0]) if len(left) == 1 else []
        if goal.get("sign") in ("Not", "Ne") or goal.get("sign") not in ("∀", "→"):
            whole = assumed[0] if assumed else None
        else:  # `∀ x ∈ s, x ∉ t`: the last thing assumed, if the step names whole statements and no parts of them
            whole = assumed[-1] if assumed and (word in ("intro", "intros") and "⟨" not in c.text or len(assumed) == 1) else None
        if whole is None:
            return None
        whole = _one_line(whole)
        named = next((h for h in facts if _one_line(h["type"]) == whole), None)
        return _as_fact(named) if named else whole

    def _induction(self, c: Node, goal: dict, rule: dict) -> Principle:
        by, on = rule["by"], rule.get("on") or []
        over = [o for o in on if not o.get("isProof")]
        proofs = [o for o in on if o.get("isProof")]
        data = {"by": by, "unused": rule.get("usesHypothesis") is False, "premises": dict(rule.get("premises") or []),
                "on": over[-1]["term"] if over else None}
        together = re.match(r"induction\s+([\w'✝₀-₉]+(?:\s*,\s*[\w'✝₀-₉]+)+)\s+using\b", _one_line(c.text))
        if together and set(names := re.split(r"\s*,\s*", together[1])) <= {_shown(o["term"]) for o in over}:
            data["along"] = names[:-1]  # `induction x, y using ...`
        if data["on"] and "✝" in data["on"]:  # `induction (⊤ : Subgroup G) using ...`: a name of Lean's for the thing written there
            there = re.match(r"induction'?\s+(.+?)\s+(?:using|with|generalizing)\b", _one_line(c.text))
            data |= {"on": None, "written": there and there[1]}
        if by in _BY_COMPACTNESS:
            return Principle("compactness", c, data)
        kind, last = over[-1]["type"] if over else "", by.rpartition(".")[2]
        natural = kind in ("ℕ", "Nat")  # without Mathlib the type is written out
        if last in ("rec", "recOn", "brecOn") and proofs and on[-1].get("isProof"):
            data |= {"kind": "rule", "on": proofs[-1]["type"], "fact": proofs[-1]["term"]}
        elif rule.get("guarded"):
            data["kind"] = "strong" if natural else "transfinite" if re.match(r"Ordinal(?:\.\{[^}]*\})?$", kind) else "well-founded"
        elif by in ("Nat.rec", "Nat.recAux", "Nat.recOn", "Nat.recAuxOn") and (natural or not kind):
            data["kind"] = "plain"
        elif _defined(by):
            data |= {"kind": "functional", "follows": _defined(by)}
        elif by == "Nat.le_induction" and proofs:
            start = re.fullmatch(r"(.+) ≤ (.+)", _one_line(proofs[-1]["type"] or ""))
            data |= {"kind": "plain", "start": start[1] if start else None}
        elif last in ("rec", "recOn", "brecOn"):
            data["kind"] = "structural"
        else:
            data["kind"] = "principle"
        return Principle("induction", c, data)

    # --- the roles of the goals a step leaves -------------------------------------------------------

    def _roles(self, principle: Principle, rule: dict, took: dict, left: list[dict]) -> dict[str, dict]:
        """By the goal: what it is in the principle. Nothing for a goal that Lean's record does not place."""
        key, roles = principle.key, {}
        place = {gid: name for name, ids in rule.get("open") or [] for gid in ids}
        if key == "induction":
            for g in left:
                if role := self._premise(principle, place.get(g["id"], "")):
                    roles[g["id"]] = role
        elif key == "compactness":
            parts = _BY_COMPACTNESS[rule["by"]]
            roles = {g["id"]: {"kind": "named", "name": parts[place[g["id"]]]} for g in left if place.get(g["id"]) in parts}
        elif key == "cases" and len(left) > 1:
            stated = principle.data.get("stated") or []
            if len(stated) != len(left) or None in stated:
                stated = _told_apart(rule, took, left) or (stated if len(stated) == len(left) else [None] * len(left))
            for i, g in enumerate(left, 1):
                roles[g["id"]] = {"kind": "case", "at": i, "of": len(left), "holds": _said_before(stated[i - 1], rule, took, g)}
        elif key == "exhaustion":
            roles = {g["id"]: {"kind": "case", "at": i, "of": len(left)} for i, g in enumerate(left, 1)}
        elif key == "iff":
            for name, kind in (("mp", "forward"), ("mpr", "backward")):
                mine = [g for g in left if place.get(g["id"]) == name]
                for i, g in enumerate(mine, 1):
                    roles[g["id"]] = {"kind": kind, **({"at": i, "of": len(mine)} if len(mine) > 1 else {})}
        elif key == "unique":
            for name, kind in (("existence", "existence"), ("uniqueness", "uniqueness")):
                mine = [g for g in left if place.get(g["id"]) in _BOTH_PARTS.get(rule.get("by"), {"existence": ("left",), "uniqueness": ("right",)})[name]]
                for i, g in enumerate(mine, 1):
                    roles[g["id"]] = {"kind": kind, **({"at": i, "of": len(mine)} if len(mine) > 1 else {})}
        elif key == "wlog" and len(left) == 2:
            holds = [g for g in left if any(_one_line(h["type"]) == _one_line(principle.data.get("assumes") or "")
                                            for h in _new_facts(took, g))]
            if len(holds) == 1:
                roles = {g["id"]: {"kind": "assumed" if g is holds[0] else "reduced"} for g in left}
        elif key == "both sides" and len(left) == 2:
            roles = {g["id"]: {"kind": "side of both", "at": i, "of": 2, "sides": principle.data["sides"]}
                     for i, g in enumerate(left, 1)}
        return roles

    @staticmethod
    def _premise(principle: Principle, name: str) -> dict | None:
        premises = principle.data.get("premises") or {}
        if name not in premises:
            if len(premises) != 1:
                return None
            (name,) = premises
        step = bool(premises[name])
        alike = [n for n, count in premises.items() if bool(count) == step]
        return {"kind": "step" if step else "base", **({"name": name, "at": alike.index(name) + 1, "of": len(alike)} if len(alike) > 1 else {})}

    def _role_by_name(self, principle: Principle, rule: dict, goal: dict, parent: Node) -> dict | None:
        """The role of a case written out below its tactic: `| succ k ih => ...` below `induction n with`."""
        names = [name for name, _ in rule.get("premises") or []]
        tag = (goal.get("tag") or "").split(".")[-1]
        in_term, took = _first_word(parent.text) in _TERMS, parent.focus()[0][0]
        if principle.key == "induction":
            if in_term:  # a block proves one of the cases if it proves the claim for some value, with as many induction hypotheses
                claim, on, (assumed, shown) = _claim(took), principle.data.get("on"), _opened(_claim(goal))
                assumed += [_one_line(h["type"]) for h in _new_facts(took, goal)]
                count = sum(_is_instance(_conclusion(fact), claim, on) for fact in assumed)
                fits = [name for name, n in (principle.data.get("premises") or {}).items() if n == count]
                return self._premise(principle, fits[0]) if len(fits) == 1 and _is_instance(shown, claim, on) else None
            return self._premise(principle, tag)
        if principle.key == "iff":
            return _direction(_claim(took), goal, _new_facts(took, goal))
        if principle.key == "both sides" and in_term and (sides := _two_sides(_claim(took), "=")):
            for at, (a, b) in enumerate((sides[::-1], sides) if _OTHER_SIDE_FIRST.search(rule["by"]) else (sides, sides[::-1]), 1):
                for sign, name in _RELATIONS:
                    if _claim(goal) == f"{a} {sign} {b}":
                        return {"kind": "side of both", "at": at, "of": 2, "sides": name}
        if principle.key == "unique" and in_term and (body := re.match(r"∃! ([^\s,]+), (.+)$", _claim(took))):
            shown, given = _opened(_claim(goal))[1], (principle.data.get("witness") or [None])[0]
            if _is_instance(shown, body[2], body[1]) or shown.startswith(f"(fun {body[1]} => {body[2]}) "):
                return {"kind": "existence"}
            one, other = _two_sides(shown, "=") or ("", "")
            if other and other == given and not _is_variable(one, took):
                return {"kind": "uniqueness"}
        if principle.key != "cases" or len(names) < 2:
            return None
        stated = principle.data.get("stated") or []
        if in_term:
            # A block in a term proves one of the cases if it proves the very claim, and what holds in that case is new to it.
            new = {_one_line(h["type"]) for h in _new_facts(took, goal)}
            fits = [i for i, holds in enumerate(stated) if holds in new]
            if len(fits) != 1 or _claim(goal) != _claim(took):
                return None
            at = fits[0]
        elif tag in names and len(set(names)) == len(names):
            at = names.index(tag)
        else:
            # `match` and `if` have no labels: their cases are the goals that come one after another below them.
            cases = [g["id"] for g in _taken_up(parent)]
            if _first_word(parent.text) not in ("match", "if") or len(cases) != len(names) or goal["id"] not in cases:
                return None
            at = cases.index(goal["id"])
        return {"kind": "case", "at": at + 1, "of": len(names), "holds": _fact_named(goal, principle.data["named"])
                if principle.data.get("named") else _said_before(stated[at], rule, took, goal) if len(stated) == len(names) else None}

    # --- the headings -------------------------------------------------------------------------------

    def headings(self, part: Node, lines: list[dict]) -> list[dict]:
        """The headings of a part of the proof, each to stand above the line of the Exact reading it names."""
        if not self.known or not lines:
            return []
        nodes = self.thm.nodes()
        # What the details of a step are a step of is said where the step itself stands.
        at = [self.block.get(line["steps"][0]) if line["steps"] and line["steps"][0] not in self.details | self.idle | {part.id} else None
              for line in lines]
        shown = [i for i, block in enumerate(at) if block is not None]
        # Each tactic block in a definition, or in a proof that is a term, proves something of its own.
        pieces = part is self.root and self.thm.pieces
        mixed = pieces and any(not nodes[lines[i]["steps"][0]].is_subproof for i in shown)
        for i in shown:
            # A step that is run on all the cases of a split inside an earlier step, `rcases h <;> rcases k`: what it
            # goes on with is that step, and the split has its heading where it is set out.
            split = at[i].principle.step if at[i].principle and at[i].principle.key in _DIVIDES else None
            holds = [j for j, line in enumerate(lines) if split and line["steps"] and split.id.startswith(line["steps"][0] + ".")]
            if holds and all(line["steps"][:1] != [split.id] for line in lines):
                closest = max(holds, key=lambda j: len(lines[j]["steps"][0]))
                at[i] = at[closest] if closest < i and at[closest] else at[i]
        out: list[dict] = []
        # A chain of (in)equalities that is a part of its own: one heading for the chain, and then what its links need.
        links = [i for i, line in enumerate(lines) if line["lean"] and line["steps"] and nodes[line["steps"][0]] in part.children
                 and nodes[line["steps"][0]].synthetic]
        chain = len(links) > 1 or not shown and _links(part) > 1
        if chain and (first := next((i for i, line in enumerate(lines) if line["lean"]), None)) is not None:
            inside = _inside([n for n in part.walk() if self.block.get(n.id) is self.block.get(part.id)])
            out.append(self._heading(first, 0, None, Principle("direct", part, {"chain": _links(part), "inside": inside})))
        if not shown:
            return out
        passed: list[tuple[int, Thread, dict]] = []  # headings that are needed only if one beside them is shown
        length: dict[int, int] = {}  # by the thread: how many lines of this part are steps of it, or for what they leave
        for i in shown:
            for thread in self._line_up(at[i].of) if lines[i]["lean"] else ():
                length[id(thread)] = length.get(id(thread), 0) + 1
        told: list[Block] = []
        current: Block | None = None
        if part is self.root and self.recursion is not None:
            out.append(self._heading(shown[0], 0, None, Principle("recursion", self.recursion)))
        if part is not self.root and part.id in self.splits and self.splits[part.id][0].key in _DIVIDES \
                and at[shown[0]] is not self.block[part.id]:
            # The cases of a step that is set out as a part of its own: it says first what they are cases of.
            block = self.block[part.id]
            out.append(self._heading(shown[0], 0, None, _in_its_part(self.splits[part.id][0], part)))
            told.append(block)
        for i in shown:
            block, node = at[i], nodes[lines[i]["steps"][0]]
            thread = block.of
            piece = pieces and thread.origin is self.root
            whole = mixed and piece and node.is_subproof  # the line stands for a tactic block whose steps are set out below
            if whole:
                block = thread.blocks[-1]
            if block is current:
                continue
            elsewhere = node.is_subproof and node.kind == "case" and not whole  # its steps are set out as a part of their own
            again = block in told
            below = chain or i != shown[0] and lines[i]["depth"] > lines[max(shown[0], i - 1)]["depth"]
            weak = thread.role is None or thread.role["kind"] in _WEAK
            alone = length.get(id(thread), 0) < 2 and (chain or i != shown[0]) \
                and not (thread.role and thread.goal and _asks_for_object(thread.goal)) and not piece
            if again and (lines[i]["depth"] < lines[i - 1]["depth"]):
                current = block  # back from the steps inside a step
                continue
            role = thread.role
            name = None if elsewhere else _in_its_part(self._principle(block), part)
            if name and name.data.get("together") and _set_out_in(name.step, lines[i:]) != name.step.id:
                name = replace(name, data={**name.data, "count": name.data["together"], "in all": True})
            if whole and name and not name.data.get("times") and block.steps and (of := _claim(block.steps[0][1])) != _claim(thread.goal):
                name = replace(name, data={"of": of, **name.data})
            level = sum(1 for t in self._line_up(thread)[1:] if any(b.of is t for b in told))
            level += bool(self.recursion is not None and part is self.root) + chain
            last = max((j for j, b in enumerate(told) if b.of is thread), default=None)
            first = last is None or not weak and any(thread not in self._line_up(b.of) for b in told[last + 1:])
            again |= self._began_before(block, part)
            heading = self._heading(i, level, role if first else None, name, thread, again, self._cited(block))
            if weak and name is None or weak and alone and block.principle is None and not again \
                    and (below or not out or not self._beside(thread, [b.of for b in told])):
                if role and role["kind"] == "part" and heading and not any(t is thread for _, t, _ in passed):
                    passed.append((len(out), thread, heading))
                continue
            current = block
            if heading:
                out.append(heading)
                told.append(block)
        for place, thread, heading in reversed(passed):
            if self._beside(thread, [b.of for b in told]):
                out.insert(place, heading)
        if pieces:
            # A direction said above one block of a term reads as if it held for the blocks after it too. Where one
            # of those has no heading, it is said only where the steps of the block are set out.
            above, begins = {h["line"] for h in out}, {}
            for i in shown:
                if at[i].of.origin is self.root:
                    begins.setdefault(id(at[i].of), i)
            bare = max((i for i in begins.values() if i not in above), default=-1)
            out = [h for h in out if h["line"] > bare or h["key"] not in ("forward", "backward")]
        return out

    @staticmethod
    def _began_before(block: Block, part: Node) -> bool:
        """Whether a part of the proof only goes on with a block: the step that the block is named after, or
        without one its first step, comes before the part."""
        named = block.principle.step if block.principle else block.steps[0][0] if block.steps else None
        return named is not None and _order(named) < _order(part)

    @staticmethod
    def _beside(thread: Thread, others: list[Thread]) -> bool:
        """Whether one of the others is about another goal that the same step left."""
        return thread.origin is not None and any(t.origin is thread.origin and t is not thread for t in others)

    def _principle(self, block: Block) -> Principle | None:
        """The principle a block is named after: the one a step of it uses, or else a direct proof."""
        trivial = [_one_line(step.text) for step, _, _ in block.steps if _first_word(step.text) == "nontriviality"]
        trivial = re.sub(r"^nontriviality\s*|\s+using\b.*", "", trivial[0]) or True if trivial else False  # settled for a ring with one element
        extensional = self._extensional(block)
        if block.principle:
            named = block.principle.step
            block.principle.data |= {"trivial": trivial, "after extensionality": bool(
                extensional and named and _order(extensional[0]) <= _order(named))}
            return block.principle
        thread = block.of
        if thread.unclear or not block.steps:
            return None
        goal = block.steps[0][1]
        if _asks_for_object(goal):
            return Principle("construction")
        nodes = [n for step, _, _ in block.steps for n in step.walk() if self.block.get(n.id) is block]
        real = [(step, claim) for step, claim, weight in block.steps if weight != "set up"]
        data: dict = {"inside": [(kind, n) for kind, n in _inside(nodes) if kind != "contradiction" or n.id not in self.apart],
                      "before": block.before, "comes to": block.comes_to, "trivial": trivial,
                      "gives": next((w for step, claim, _ in block.steps if (w := self._gives(step, claim))), None)}
        if extensional:
            data["extensional"] = True if extensional[2] else _claim(extensional[1])
        if len(real) == 1 and not block.before:
            step, claim = real[0]
            word = _word(step)
            chosen = word == "simpa" and re.search(r"\busing\b", step.text) or word in _PLAIN or word == "simp_rw"
            if _searches(step) and not chosen and not {g["id"] for g in step.goals_after} - {g["id"] for g in step.goals_before}:
                if word == "decide" and _claim(claim).startswith("∀") and any(_GOES_THROUGH.search(u) for u in step.used):
                    return Principle("exhaustion", step, {"decided": True, "trivial": trivial})
                kind = "calculation" if word in _CALCULATIONS else "simplification" if word in _SIMPLIFIERS else \
                    "computation" if word in ("decide", "native_decide", "cbv", "decide_cbv") else "automatic"
                others = [other for other, _, _ in block.steps if other is not step]
                # Of a rule with a proof inside it, `rw [mul_comm_of (by simp)]`, the record keeps no name.
                rewritten = any(_first_word(o.text) in REWRITERS | {"simp_rw"} and any(
                    n.lemmas or n.children and n.children[0].lean_kind != PART_KIND for n in o.walk()) for o in others)
                if not extensional and (kind == "calculation" or not rewritten and (
                        kind != "automatic" or not any(o.lemmas for o in others))):
                    # `simp; lia`: the search finds a proof of what the steps before it leave.
                    after = any(_order(o) < _order(step) and _first_word(o.text) not in ("intro", "intros", "classical")
                                and all(n is not step for n in o.walk()) for o in others)
                    return Principle(kind, step, {"tactic": _first_word(step.text), "rewritten": rewritten, "trivial": trivial, "after": after})
                data |= {"rest": _first_word(step.text), "rewritten": rewritten}
        if real:
            data |= {"chain": _links(real[-1][0]), "chain after": len(real) > 1 or block.before}
        if real and not block.before and real[-1][1].get("sign") in _THERE_IS and not _searches(real[-1][0]) \
                and self._rule(*real[-1][:2]).get("object") is not False:
            return Principle("existence", real[-1][0], data | {"known": True})
        if _is_false(goal):
            return Principle("to false", None, data)
        return Principle("direct", None, data)

    def _extensional(self, block: Block) -> tuple[Node, dict, bool] | None:
        """The step of a block that shows an equality by extensionality, the equality, and whether that is the
        claim of the block itself, and not something that this was first made of."""
        itself = True
        for i, (step, goal, _) in enumerate(block.steps):
            word, by = _first_word(step.text), self._rule(step, goal).get("by", "")
            if word in ("ext", "ext1", "funext") or word in _TERMS and _EXTENSIONALITY.search(by) and not _OF_PARTS.match(by) \
                    and self._written(by, step):
                return step, goal, itself
            after = _claim(block.steps[i + 1][1]) if i + 1 < len(block.steps) else None
            itself &= word in _RESTATES or after == _claim(goal)
        return None

    def _gives(self, step: Node, goal: dict) -> list[str] | None:
        """What a step gives for a claim that says "there is" only by its definition: `f` for `IsAlgebraic K x`."""
        rule = self._rule(step, goal)
        if step.kind != "step" or _first_word(step.text) not in _TOLD or rule.get("by") not in ("Exists.intro", "Nonempty.intro") \
                or rule.get("object") is False or rule.get("inside") or self._asserts_existence(goal):
            return None
        given = rule.get("witness") or []
        return [_one_line(w) for w in given] if given and all(w and "__" not in w and not w.startswith("let ") for w in given) else None

    def _cited(self, block: Block) -> list[str]:
        used = {u for step, _, _ in block.steps for n in step.walk() if self.block.get(n.id) is block for u in n.used}
        found = [name for name, lemmas in _CITED if any(lemmas.search(u) for u in used)]
        least = {"Nat.find" if u.startswith("Nat.find") else "sInf" for u in used if _CITED[-1][1].search(u)}
        return [name for name in found if name != _LEAST or any(map(self._takes, least))]

    def _takes(self, least: str) -> bool:
        """Whether the proof itself takes the least number that has a property. Where the theorem is about such a
        number, or a step unfolds a definition by one, nothing is said there but what that number is."""
        named = re.compile(rf"\b{re.escape(least)}\b(?![.'])")
        if re.search(rf"\b{re.escape(least.rpartition('.')[2])}\b", self.thm.statement):
            return False
        there = lambda goals: any(named.search(text or "") for g in goals
                                  for text in (g["target"], *(t for h in g["hyps"] for t in (h["type"], h.get("value")))))
        for n in self.root.walk():
            written = bool(named.search(n.own_text()))
            if (written or there(n.goals_after)) and not there(n.goals_before):
                return written
        return False

    def _heading(self, line: int, level: int, role: dict | None, principle: Principle | None, thread: Thread | None = None,
                 again: bool = False, cited: list[str] | None = None) -> dict | None:
        # The goals in which the names stand that the heading may use, also those a case brings in.
        steps = [step for step in (principle.step if principle else None, thread.origin if thread else None) if step is not None]
        goals = [g for step in steps for n in [step, *step.children] for g in n.goals_before + n.goals_after]
        goals += [thread.goal] if thread and thread.goal else []
        texts = {}
        for reader in READERS:
            say = _sayer(goals, reader, self.root.traps)
            put = _role(role, say, reader not in _FORMULAS) if role else ""
            name, detail = _words(principle, reader, say, role) if principle else ("", "")
            if name and principle.data.get("after extensionality"):
                detail = "after extensionality" + (f": {detail}" if detail else "")
            if name and principle.data.get("trivial"):
                settled = f"settled by {'an automatic tactic' if reader in _FORMULAS else '`nontriviality`'}"
                of = principle.data["trivial"]
                small = f"the case that {say(of)} has at most one element" if isinstance(of, str) and say(of) else "the trivial case, with at most one element,"
                detail += f", except in {small.rstrip(',')}, which is {settled}" if principle.key == "vacuous" else \
                    f"{'; ' if detail else ''}{small} is {settled}"
            if name and cited:
                detail += f"{'; ' if detail else ''}it uses {_list(cited)}"
            if role and role["kind"] in ("existence", "uniqueness") and name:
                how = {"Direct proof": "direct", "Automatic proof": "automatic", "Existence proof": " ",
                       "Existence proof, by construction": "by construction"}.get(name) \
                    or (name.removeprefix("Proof ") if name.startswith("Proof ") else "")
                put, name = (f"{put}, {how}".removesuffix(",  "), "") if how else (put, name)
            head = " · ".join(filter(None, [put, name]))
            if again and head:
                head, detail = f"{head}, continued", ""
            head, detail = _noted_once(head, detail)
            texts[reader] = {"name": head, "detail": detail}
        if not texts["exact"]["name"]:
            return None
        return {"line": line, "level": level, "key": principle.key if principle else role["kind"], "text": texts,
                "about": _about(principle, role)}


def _noted_once(*texts: str) -> list[str]:
    """A note on the notation (`openings.as_meant`) stands once in a heading, however many formulas it is about."""
    seen: set[str] = set()
    return [openings.MEANT.sub(lambda m: "" if m[0] in seen or seen.add(m[0]) else m[0], text) for text in texts]


_LONGEST = 120  # of a formula in a heading, as Lean writes it
_WEAK = ("part", "side", "sides", "fact", "enough")
_DIVIDES = ("cases", "induction", "compactness", "exhaustion", "iff", "unique", "both sides", "wlog")  # each of the parts has a role
_ENDS = "Lean.Parser.Termination.decreasingBy"


def reading(thm: Theorem) -> Reading | None:
    """The principles of a proof that Lean accepted. None for any other, and where Lean's record does not hold them."""
    if thm.root is None or thm.status != "verified":
        return None
    found = Reading(thm)
    return found if found.known else None


def roles(thm: Theorem) -> dict[str, str]:
    """In what sense the claims of its parts are proved there, by the id of the part: "case" (one of several), "base", "step",
    "assumed", "reduced" or "enough" (it is shown why another claim is enough). Not there: outright, or not known."""
    found: dict[str, str] = {}
    try:
        followed = reading(thm)
        for part in thm.subproofs() if followed else ():
            goal = part.opening_goal() if part is not thm.root else None
            thread = followed.thread.get(goal["id"]) if goal else None
            while thread is not None and thread.role is None:
                thread = thread.outer  # an argument within an argument about the same claim
            kind = thread.role["kind"] if thread else ""
            if kind in ("case", "base", "step", "assumed") or kind in ("reduced", "enough") and _claim(goal) == _claim(thread.goal):
                found[part.id] = kind
    except Exception:  # (as with the headings: a proof is never lost over them)
        pass
    return found


def headings(thm: Theorem):
    """For the page and the exports: a function that gives the headings of a part of the proof, for the lines
    of its Exact reading. A proof is never lost over them: where this file cannot cope with one, it has none."""
    def tried(work, *given):
        try:
            return work(*given)
        except Exception:
            return None

    found = tried(reading, thm)
    return lambda part, lines: (tried(found.headings, part, lines) if found else None) or []


def place(headings: list[dict], items: list[dict]) -> dict[int, list[dict]]:
    """Above which sentence of a model's reading each heading stands: the first that restates the line the
    heading belongs to, or a later one. By the number of the sentence."""
    placed: dict[int, list[dict]] = {}
    for heading in headings:
        at = next((i for i, item in enumerate(items) if any(line >= heading["line"] for line in item.get("lines") or ())), None)
        if at is not None:
            placed.setdefault(at, []).append(heading)
    return placed


def _supposes(step: Node, known: list[str] = ()) -> bool:
    """Whether a step assumes something on the way: `intro h`, `fun h => ...`. Taking apart what is known is
    nothing of the kind, and neither is assuming `known`."""
    if _first_word(step.text) in _DERIVES:
        return False
    assumed = {_one_line(a) for rule in step.rules or () for a in rule.get("assumes") or ()}
    for before, after in step.runs or [(step.goals_before, step.goals_after)]:
        had = {g["id"] for g in before}
        for took in before:
            for left in after:
                if left["id"] not in had and _claim(left) != _claim(took):
                    assumed |= {_one_line(h["type"]) for h in _new_facts(took, left)}
    return bool(assumed - {_one_line(fact) for fact in known})


def _direction(claim: str, goal: dict, facts: list[dict]) -> dict | None:
    """Which half of `P ↔ Q` a block proves that stands in a term: the first where `P` is given to it, and it is to
    prove `Q`. None for a block that proves something else on the way."""
    claim, depth = _one_line(claim), 0
    for i, ch in enumerate(claim):  # `P ↔ Q` of `name {α : Type} (h : R) : P ↔ Q`
        depth += (ch in "([{⦃⟨") - (ch in ")]}⦄⟩")
        if depth == 0 and claim.startswith(" : ", i):
            claim = claim[i + 3:]
            break
    bare = lambda text: re.sub(r"(?<![\w.])(?:[A-Z]\w*\.)+(?=[^\W\d])", "", _one_line(text))  # Lean leaves out a namespace that is open
    sides = _two_sides(_conclusion(bare(claim)))
    given, shown = {bare(h["type"]) for h in facts if h.get("isProp")}, bare(goal["target"])
    for (one, other), kind in ((sides, "forward"), (sides[::-1], "backward")) if sides else ():
        if _two_sides(shown, "→") == (one, other) or one in given and other not in given and (
                shown in (other, _conclusion(other)) or shown == "False" and any(_opposite(fact, other) for fact in given)):
            return {"kind": kind}
    return None


def _is_instance(said: str, claim: str, on: str | None) -> bool:
    """Whether a statement is the claim `P n` for some value of the variable `n`."""
    plain = lambda text: re.sub(r"✝[⁰¹²³⁴⁵⁶⁷⁸⁹]*", "", _one_line(text)).replace(" !", "!")  # `n !`, but `(k + 1)!`
    first, *others = plain(re.sub(rf"(?<![\w'.✝]){re.escape(on)}(?![\w'✝])", "\0", claim) if on else claim).split("\0")
    if not others:
        return plain(said) == first
    value = [r"\(?(?P<value>.+?)\)?", *[r"\(?(?P=value)\)?"] * (len(others) - 1)]
    return re.fullmatch(re.escape(first) + "".join(v + re.escape(part) for v, part in zip(value, others)), plain(said)) is not None


def _in_its_part(principle: Principle | None, part: Node) -> Principle | None:
    """The principle as it is told in a part that proves just the claim that the whole claim came down to."""
    if principle and principle.data.get("of") and principle.data["of"] == _claim(part.opening_goal()):
        return replace(principle, data={**principle.data, "of": None})
    return principle


def _said_before(holds, rule: dict, took: dict, goal: dict):
    """What makes a case of a variable, `n ≥ 1`, where its name has another meaning in the case itself: there the number is `n + 1`."""
    fact = re.match(r"(\S+) ([≥≠]) (.+)$", holds) if isinstance(holds, str) and holds in (rule.get("cases") or []) else None
    if not fact or not any(on["term"] == fact[1] and not on["isProof"] for on in rule.get("on") or []):
        return holds
    old, new = (next((_known_as(h) for h in g["hyps"] if _shown(h["name"]) == fact[1]), None) for g in (took, goal))
    if not old or not new or old == new:
        return holds
    return {"fact": holds, "name": fact[1], "now": f"{fact[1]} + {fact[3]}" if fact[2] == "≥" else None}


def _set_out_in(step: Node, lines: list[dict]) -> str | None:
    """The step in whose line a step is told: itself, or the combination that it is a part of."""
    return next((line["steps"][0] for line in lines if line["steps"] and (step.id + ".").startswith(line["steps"][0] + ".")), None)


def _defined(rule: str) -> str | None:
    """The function whose recursive definition an induction or a distinction of cases follows: `f` of `f.induct`."""
    function, _, last = rule.rpartition(".")
    return function.rpartition(".")[2] if function and re.fullmatch(r"(?:fun_cases|induct|mutual_induct)(?:_unfolding)?", last) else None


def _alike(goal: dict) -> bool:
    """Whether the same is known of the two things that a claim says are equal. Of a name given to a value,
    `set a := f x`, that value is known besides."""
    return bool(goal.get("same")) and not any(h.get("value") for h in goal["hyps"] if h["name"] in goal["same"])


def _links(step: Node) -> int:
    return sum(1 for link in step.children if link.synthetic and ":=" in link.text)


def _order(node: Node) -> list[int]:
    """The place of a step in the proof: its number, `t2.3.1`."""
    return [int(n) for n in node.id[1:].split(".")]


def _leads(steps: list[tuple[Node, dict, str]], passing: int) -> bool:
    """Whether steps before a principle are an argument of their own: a fact proved, or more than `passing` steps."""
    weights = [weight for _, _, weight in steps]
    return "fact" in weights or weights.count("step") > passing


def _assumptions(c: Node, facts: list[dict]) -> list[str] | None:
    """The facts that a step brings in, if they are what it assumes, and few enough to be told."""
    if not facts or len(facts) > 1 and (len(facts) > 3 or _first_word(c.text) not in _TERMS or re.search(r"\b(?:have|let|match|obtain|suffices)\b", c.text)):
        return None
    return [_as_fact(h) for h in facts]


def _contraposed(goal: dict, left: list[dict]) -> dict:
    data = {"both ways": goal.get("sign") == "Iff"}
    if len(left) != 1:
        return data
    facts = _new_facts(goal, left[0])
    return data | {"assumes": _as_fact(facts[0]) if len(facts) == 1 else None, "shows": _claim(left[0]), "whole": not facts}


def _turned_round(step: Node) -> dict | None:
    """The goal `¬Q → ¬P` that a rewrite makes of `P → Q`, if one of its rules is `← not_imp_not` or the like."""
    for rule in [k for k in step.children if k.rule_of_rewrite] or [step]:
        text = _one_line(rule.text)
        written = re.search(r"\[(.*)\]", text) if rule is step else None
        name = re.match(r"(?:←\s*)?@?([\w.]+)", (written[1] if written else text).strip())
        if not name or name[1].rpartition(".")[2] not in _TURNS_ROUND or len(rule.goals_before) != 1 or len(rule.goals_after) != 1:
            continue
        for sign in "→↔":
            before, after = (_two_sides(_claim(goals[0]), sign) for goals in (rule.goals_before, rule.goals_after))
            if before and after and (_opposite(after[0], before[1]) and _opposite(after[1], before[0])
                                     or sign == "↔" and _opposite(after[0], before[0]) and _opposite(after[1], before[1])):
                return rule.goals_after[0]
    return None


def _turned_by_simp(step: Node, goal: dict, left: list[dict]) -> dict | None:
    """The goal `¬Q → ¬P` that `simp only [..., not_imp_not]` makes of `P → Q`. Other lemmas may have changed both on the
    way, so what each side is most like has to tell whether it is this implication that was turned round."""
    lemmas = re.search(r"\[(.*)\]", _one_line(step.own_text()))
    if _word(step) not in _SIMPLIFIERS | {"simp_rw"} or not lemmas or len(left) != 1 or not any(
            re.sub(r"^(?:←\s*)?@?", "", lemma.strip()).rpartition(".")[2] in _TURNS_ROUND for lemma in lemmas[1].split(",")):
        return None
    (before, q), (after, p) = _opened(_claim(goal)), _opened(_claim(left[0]))
    if not before or not after or len(before) != len(after):
        return None
    words = lambda text: set(re.findall(r"[\w'✝.]+|[^\s\w]", text))
    near = lambda one, other: len(words(one) & words(other)) / len(words(one) | words(other))
    straight, turned = near(before[-1], after[-1]) + near(q, p), near(before[-1], p) + near(q, after[-1])
    return left[0] if turned > straight else None


def _opposite(p: str, q: str) -> bool:
    """Whether one of two statements denies the other, as Lean prints it."""
    return any(a != b and a in (f"¬{b}", f"¬({b})", b.replace(" = ", " ≠ ", 1), b.replace(" ∈ ", " ∉ ", 1)) for a, b in ((p, q), (q, p)))


def _assumed(goal: dict, rule: dict, left: list[dict]) -> str | None:
    facts = _new_facts(goal, left[0]) if len(left) == 1 else []
    if len(facts) == 1:
        return _as_fact(facts[0])
    assumed = (rule.get("refuting") or {}).get("assumes")
    return _one_line(assumed) if assumed and not facts else None


def _told_apart(rule: dict, took: dict, left: list[dict]) -> list | None:
    """What each of the cases is, where the rule itself does not say it: the facts that only this case has, after a
    split of a split; or which numbers it is about. In words, `{"words": ...}`, where a number has no name."""
    by, on = rule.get("by", ""), (rule.get("on") or [{}])[-1]
    if by.startswith("Or.") or by in ("dite", "ite"):
        facts = [[_one_line(h["type"]) for h in _new_facts(took, g)] for g in left]
        things = [{h["name"] for h in g["hyps"] if not h.get("isProp")} for g in left]
        told = [[fact for fact in each if not all(fact in other for other in facts)] for each in facts]
        return told if all(0 < len(each) < 3 for each in told) and all(t == things[0] for t in things) else None
    name = on.get("term") if _is_variable(on.get("term"), took) else None
    was, tags = (took.get("tag") or "").split("."), [(g.get("tag") or "").split(".") for g in left]
    tags = [tag[len(was):] if tag[:len(was)] == was else tag for tag in tags]
    if on.get("type") in ("ℕ", "Nat") and by.startswith("Nat.") and tags == [["succ"] * i + ["zero"] for i in range(len(left) - 1)] + [["succ"] * (len(left) - 1)]:
        says = [(f"= {i}", f"{i}") for i in range(len(left) - 1)] + [(f"≥ {len(left) - 1}", f"at least {len(left) - 1}")]
    elif on.get("type") in ("ℤ", "Int") and by.startswith("Int.") and tags == [["ofNat"], ["negSucc"]]:
        says = [("≥ 0", "at least 0"), ("< 0", "negative")]
    else:
        return None
    return [f"{name} {sign}" if name else {"words": f"the number is {words}"} for sign, words in says]


def _sides(goal: dict, left: list[dict], by: str) -> str:
    """Which relation a claim `a = b` is proved in both ways: a goal that is left says it, or the name of the rule."""
    a, b = _two_sides(_claim(goal), "=") or ("", "")
    for g in left if a else ():
        claim = _claim(g)
        for sign, name in _RELATIONS:
            if claim in (f"{a} {sign} {b}", f"{b} {sign} {a}"):
                return name
        for one, other in ((a, b), (b, a)):  # `fun x hx => ?_` for `a ⊆ b`
            if claim.endswith(f" ∈ {one}") and any(_one_line(h["type"]) == claim.removesuffix(one) + other for h in _new_facts(goal, g)):
                return "inclusion"
    return "inclusion" if re.search("ubset|uperset", by) else "divisibility" if "dvd" in by else \
        "inequality" if by.removeprefix("Nat.") in ("le_antisymm", "le_antisymm'", "ge_antisymm", "eq_of_le_of_ge", "le_antisymm_iff") else ""


def _inside(nodes: list[Node]) -> list[tuple[str, Node]]:
    """What the terms written in direct steps do that is not direct."""
    found = []
    for n in nodes:
        kinds = set()
        for each in n.indirect:
            premises = each.get("premises") or []
            if "assumes" in each:  # that it arrives at a contradiction is said of `fun h => ...`, and not of the rule it is given to
                kinds.add("contradiction")
            elif any(count for _, count in premises):
                kinds.add("induction")
            elif len(premises) > 1:
                kinds.add("cases")
        found += [(kind, n) for kind in ("induction", "contradiction", "cases") if kind in kinds]
    return found


# --- the words --------------------------------------------------------------------------------------

def _sayer(goals: list[dict], reader: str, traps: dict[str, set[str]] = {}):
    """How a formula of Lean's is written for a reader: as it is, or in ordinary notation; None where that is
    not known, and for one that is too long to stand in a heading. `traps`: what the formulas of the proof do not
    show by themselves (see `model._trap_table`)."""
    if reader not in _FORMULAS:
        return lambda code: f"`{_one_line(code)}`" if code and len(_one_line(code)) <= _LONGEST else None
    facts, things, kinds, over = set(), set(), set(), {}
    for g in goals:
        for h in g["hyps"]:
            entry = f"{_shown(h['name'])} : {_one_line(h['type'])}"
            if h.get("isProp"):
                facts.add(entry)
            else:
                things.add(_shown(h["name"]))
                kinds.add(entry)
        for holder in (g, *g["hyps"]):
            for trap in holder.get("traps") or ():
                if trap.startswith("over\t"):
                    _, name, kind = trap.split("\t")
                    over.setdefault(name, set()).add(_one_line(kind))
    over = {name: next(iter(found)) for name, found in over.items() if len(found) == 1 and not re.search(r"_\d+$|✝", name)}
    names = things | {f.partition(" : ")[0] for f in facts}
    elsewhere = {trap for g in goals for holder in (g, *g["hyps"]) for trap in holder.get("traps") or () if trap.startswith("hidden\t")}

    def say(code: str | None) -> str | None:
        if not code or "✝" in code or "⋯" in code or len(_one_line(code)) > _LONGEST:
            return None
        code = _one_line(code)
        said = openings._Speaker(facts, names, things, kinds, over).short(code)
        if "`" in said or "\\cdots" in said:
            return None
        if code not in traps:  # a part of a formula: whether `d = 1` in it is about numbers is not on record
            return None if any(_as_shown(trap, f"`{code}`") for trap in elsewhere) else said
        return openings.as_meant(said, code, (facts, names, things, kinds, over), *meant_in(code, traps)) or None

    return say


def _list(things: list[str], last: str = "and") -> str:
    return things[0] if len(things) == 1 else f"{things[0]} {last} {things[1]}" if len(things) == 2 else \
        ", ".join(things[:-1]) + f", {last} {things[-1]}"


def _role(role: dict, say, lean: bool) -> str:
    kind = role["kind"]
    counted = f" {role['at']} of {role['of']}" if role.get("at") else ""
    if kind == "case":
        holds = role.get("holds")
        if isinstance(holds, dict) and "fact" in holds:
            fact, name, now = say(holds["fact"]), say(holds["name"]), say(holds["now"])
            told = [fact and (f"{fact}, now written {now}" if now else f"{fact} for the old {name}" if name else fact)]
        else:
            told = [say(fact) for fact in holds] if isinstance(holds, list) else [holds["words"] if isinstance(holds, dict) else say(holds)]
        return f"Case{counted}" + (f": {_list(told)}" if None not in told else "")
    if kind == "side of both":
        sides = role.get("sides")
        return f"{['First', 'Second'][role['at'] - 1]} {sides}" if sides else f"Part{counted}"
    if kind == "named":
        return role["name"]
    if kind in ("base", "step"):
        return ("Inductive step" if kind == "step" else "Base case") + (f" `{role['name']}`" if lean and role.get("name") else counted)
    return {"forward": "Forward direction", "backward": "Backward direction", "existence": "Existence proof",
            "uniqueness": "Uniqueness proof", "assumed": "The case assumed", "reduced": "Why that case is enough",
            "part": f"Part{counted}" + (f", {role['claim']}" if role.get("claim") else ""), "side": "Side condition", "sides": "Side conditions",
            "fact": "Proof of the fact stated",
            "enough": "Why that is enough", "ends": "Why the recursion comes to an end"}[kind] + (
                f", part{counted}" if counted and kind in ("forward", "backward", "enough") else "")


_INDUCTIONS = {"plain": "Proof by induction", "strong": "Proof by strong induction", "structural": "Proof by structural induction",
               "well-founded": "Proof by well-founded induction", "transfinite": "Proof by transfinite induction",
               "rule": "Proof by rule induction", "principle": "Proof by induction", "functional": "Proof by induction"}


def _words(principle: Principle, reader: str, say, role: dict | None) -> tuple[str, str]:
    """(the name of a principle, what more is known of its use here), for one reader."""
    key, data = principle.key, principle.data
    lean = reader not in _FORMULAS
    each_time = " each time" if data.get("times") else ""  # one step, run on several goals
    of = say(data["of"]) if data.get("of") and len(data["of"]) <= (80 if key != "contradiction" else 50) else None
    comes = f"the claim comes down to {of}" if of else ""
    if key == "contradiction":
        each = [say(a) for a in ([data["assumes"]] if isinstance(data.get("assumes"), str) else data.get("assumes") or [])]
        assumed = _list(each) if each and None not in each else None
        if data.get("times"):  # one step, run on several goals
            detail = f"the claim comes down to {data['times']} denials: assume each time what is denied, and derive a contradiction" \
                if data.get("negation") else f"for each of {data['times']} claims: assume that it is false, and derive a contradiction"
        elif data.get("negation"):
            denies = "comes down to denying" if data.get("reduced") else "denies"
            detail = f"the claim {denies} {assumed}: assume it, and derive a contradiction" if assumed else \
                "the claim comes down to a denial: assume what is denied, and derive a contradiction" if data.get("reduced") else \
                "assume what the claim denies, and derive a contradiction"
        else:
            detail = f"assume {assumed}, and derive a contradiction" if assumed else \
                f"assume that {'this' if comes else 'the claim'} is false, and derive a contradiction"
            detail = f"{comes}: {detail}" if comes else detail
        return "Proof by contradiction", detail
    if key == "contrapositive":
        shows, assumed = say(data.get("shows")), say(data.get("assumes"))
        detail = f"prove {shows} instead" if data.get("whole") and shows else \
            f"assume {assumed}, and prove {shows}" if shows and assumed else ""
        if data.get("times"):
            detail = f"for each of {data['times']} claims"
        elif detail and (of := say(data.get("of"))):
            detail = f"the claim comes down to {of}: {detail}"
        return "Proof by contrapositive", detail
    if key == "induction":
        name, detail = _induction_words(data, lean, say)
        return name, "; ".join(filter(None, [comes, detail]))
    if key == "compactness":
        return "Proof by compactness", f"by the principle `{data['by']}`" if lean else "from a neighbourhood of every point to the whole set"
    if key == "recursion":
        return "Proof by induction", "written as a recursion: the proof uses the theorem itself for other values"
    if key == "cases":
        stated = [say(s) for s in data.get("stated") or []]
        if len(stated) == data.get("count") and len(stated) <= 4 and None not in stated:
            return "Proof by cases", ", or ".join(stated)
        follows = f", those in the definition of `{data['follows']}`" if lean and data.get("follows") else ""
        return "Proof by cases", f"{data['count']} cases{each_time}{follows}" if data.get("count") else ""
    if key == "exhaustion":
        if data.get("decided"):
            return "Proof by exhaustion", "`decide` goes through every value" if lean else "every value is checked by computation"
        if data.get("in all"):  # `fin_cases a <;> fin_cases b`
            return "Proof by exhaustion", f"{data['count']} cases in all, each checked"
        on = say(data.get("on"))
        return "Proof by exhaustion", f"{data['count']} possible values{f' of {on}' if on else ''}{each_time}, each checked"
    if key in _EXISTENCE:
        witness = [say(w) for w in data.get("witness") or []]
        given = "" if not witness or None in witness else \
            f"the example is {witness[0]}" if key == "counterexample" and len(witness) == 1 else \
            f"the witness is {witness[0]}" if len(witness) == 1 else f"the witnesses are {_list(witness)}"
        if key == "unique":
            return "Existence and uniqueness proof", given
        if key == "counterexample":
            return "Proof by counterexample", given
        if data.get("known"):
            return "Existence proof", "from what is already known"
        if data.get("of"):
            of = say(data["of"]) if len(data["of"]) <= 80 else None
            given = f"the claim comes down to {of or ('another' if data.get('another') else 'a') + ' statement of existence'}" + (f": {given}" if given else "")
        return "Existence proof" + (", by construction" if data.get("constructed") else ""), given
    if key == "iff":
        return "Proof in two directions", comes
    if key == "wlog":
        assumed = say(data.get("assumes"))
        return "Proof without loss of generality", f"assume {assumed}" if assumed else ""
    if key == "vacuous":
        case = role is not None and role["kind"] in ("case", "base", "step") and not data.get("supposing")
        of = say(data.get("of"))
        return "This case cannot arise" if case else "Vacuous proof", \
            (f"the claim comes down to {of}, and what is assumed there contradicts itself" if of else "what is assumed contradicts itself") + (
                f", as {'`' + data['found'] + '`' if lean else 'an automatic tactic'} finds" if data.get("found") else "")
    if key == "both sides":
        sides = data.get("sides")
        return {"inclusion": "Proof by double inclusion", "inequality": "Proof by two inequalities",
                "divisibility": "Proof by divisibility both ways"}.get(sides, "Proof by antisymmetry"), comes
    if key == "tfae":
        return "Equivalence proof", "by implications that lead from each statement to every other"
    if key == "construction":
        return "Construction", "an object is to be given here, not a proof"
    if key in ("calculation", "simplification", "computation", "automatic"):
        by = f"`{data['tactic']}`" if lean else ""
        return {"calculation": ("Proof by calculation", ("by rewriting, and " if data.get("rewritten") else "by ") + by if by else
                                f"done by {'rewriting, and by ' if data.get('rewritten') else ''}an automatic tactic"),
                "simplification": ("Proof by simplification", f"by {by}" if by else "done by an automatic tactic"),
                "computation": ("Proof by computation", f"by {by}" if by else ""),
                "automatic": ("Automatic proof", (f"{by} proves what the other steps leave; Lean records no intermediate steps for it" if by else
                                                  "an automatic tactic proves what the other steps leave; no intermediate steps are recorded for it")
                              if data.get("after") else f"found by {by}; Lean records no intermediate steps" if by else
                              "found by an automatic tactic; no intermediate steps are recorded")}[key]
    if key == "to false":
        return "Derivation of a contradiction", "; ".join(filter(None, [_chain(data), _not_direct(data, lean)]))
    reduces, equal = data.get("comes to") is not None, data.get("extensional")
    to, equality = (None if not claim or claim is True or "✝" in claim else say(claim) for claim in (data.get("comes to"), equal))
    name = "Direct proof" + (", by reduction" if reduces else ", in preparation" if data.get("before") else
                             ", by extensionality" if equal is True else "")
    given = [say(w) for w in data.get("gives") or []]
    to = to if reduces else None
    if equal and equal is not True:
        detail = [f"it comes down to {equality or 'an equality'}, " + (f"and by extensionality to {to}" if to else "which is shown by extensionality")]
    else:
        detail = ["by extensionality" if equal and "extensionality" not in name else "", f"it comes down to {to}" if to else ""]
    if given and None not in given:
        detail.append(f"with the witness{'es' if len(given) > 1 else ''} {_list(given)}")
    detail.append(_chain(data))
    if data.get("rest"):
        detail.append(f"{'by rewriting; ' if data.get('rewritten') else ''}{'`' + data['rest'] + '`' if lean else 'an automatic tactic'} settles what is left")
    return name, "; ".join(filter(None, [*detail, _not_direct(data, lean)]))


def _chain(data: dict) -> str:
    links = data.get("chain") or 0
    return "" if links < 2 else f"it ends in a chain of {links} steps" if data.get("chain after") else f"by a chain of {links} steps"


def _not_direct(data: dict, lean: bool) -> str:
    """What is not direct in the terms of a direct proof."""
    found = data.get("inside") or []
    kinds = list(dict.fromkeys(kind for kind, _ in found))
    if not kinds:
        return ""
    steps = {id(n) for _, n in found}
    by = _list([{"contradiction": "contradiction", "cases": "cases", "induction": "induction"}[k] for k in kinds])
    return f"{'one step argues' if len(steps) == 1 else f'{len(steps)} steps argue'} by {by} inside {'its term' if len(steps) == 1 else 'their terms'}" \
        if lean else f"{'one step contains' if len(steps) == 1 else f'{len(steps)} steps contain'} a short argument by {by}"


def _induction_words(data: dict, lean: bool, say) -> tuple[str, str]:
    kind, on = data.get("kind", "principle"), say(data.get("on"))
    name = _INDUCTIONS[kind]
    detail = []
    if kind == "rule":
        detail.append(f"over the ways in which {on} can hold" if on else "over the ways in which a known fact can hold")
    elif on or lean and data.get("written"):
        name += f" on {_list([*map(str, map(say, data.get('along') or [])), on or say(data['written'])])}"
    if start := say(data.get("start")):
        detail.append(f"from {start} on")
    if kind == "functional":
        detail.append(f"along the recursive definition of `{data['follows']}`" if lean else "along the recursive definition of a function")
    if kind == "principle" and lean and data.get("by"):
        detail.append(f"by the principle `{data['by']}`")
    elif kind == "principle" and (along := next((said for said, names in _ALONG if names.search(data.get("by") or "")), None)):
        detail.append(along)
    if data.get("times"):
        detail.append(f"for each of {data['times']} claims")
    if data.get("unused"):
        detail.append("the induction hypothesis is never used, so this is in fact a proof by cases")
    return name, "; ".join(detail)


_ABOUT = {
    "direct": "A direct proof starts from what is given and reasons step by step to the claim.",
    "to false": "What has been assumed is to be led to something impossible.",
    "contradiction": "To prove a claim by contradiction, assume that it is false, and derive something impossible.",
    "contrapositive": "“If P, then Q” says the same as “if Q is false, then P is false”. The second is proved here.",
    "cases": "The proof distinguishes cases that together cover every possibility, and proves the claim in each.",
    "exhaustion": "There are only finitely many possibilities, and each of them is checked.",
    "compactness": "A property that the empty set has, and that passes to smaller sets and to the union of two sets, holds for a "
                   "whole compact set as soon as every point of the set has a neighbourhood with that property.",
    "existence": "To prove that something exists, it is enough to give one such thing and to check it.",
    "unique": "Two things are proved: that there is such an object, and that there is no other.",
    "counterexample": "To refute a statement about all things, one thing for which it fails is enough.",
    "iff": "“P if and only if Q” says two things: if P then Q, and if Q then P. Each is proved by itself.",
    "wlog": "It is enough to prove the claim under an additional assumption, because every other case can be reduced to that one.",
    "vacuous": "What is assumed here contradicts itself. So the situation never occurs, and nothing remains to be proved.",
    "tfae": "Several statements are equivalent if implications lead from each of them to every other.",
    "construction": "The goal asks for an object, such as a function, and not for the proof of a statement.",
    "calculation": "The claim is an identity or an inequality that comes down to a calculation.",
    "simplification": "The claim is rewritten with known facts until nothing is left to prove.",
    "computation": "Lean evaluates the claim and finds it true.",
    "automatic": "A search by an automatic tactic found the proof. How it goes is not recorded.",
    "recursion": "The claim is proved for a value from the same claim for smaller values, which is what an induction is.",
}
_ABOUT_INDUCTION = {
    "plain": "First the claim is proved for the smallest value, the base case. Then it is proved that if it holds for one value, "
             "it holds for the next, the inductive step. So it holds for all.",
    "strong": "To prove the claim for a number, it may be assumed for every smaller number.",
    "well-founded": "To prove the claim for a thing, it may be assumed for all that come before it, in an order that has no endless descent.",
    "transfinite": "To prove the claim for an ordinal number, it may be assumed for all smaller ones.",
    "structural": "The claim is proved for the simplest objects of this kind, and then shown to pass from smaller objects to the ones built from them.",
    "rule": "The known fact can hold only by certain rules. The claim is proved for each rule, and may be assumed for the facts the rule starts from.",
    "principle": "The claim is proved for the simplest case, and then shown to pass from one case to the next.",
    "functional": "A function that is defined by recursion has an induction of its own: there is one case for each clause of its "
                  "definition, and in each the claim may be assumed for the values that the clause goes back to.",
}
_ABOUT_SIDES = {
    "inclusion": "Two sets are equal if each is contained in the other.", "inequality": "Two things are equal if each is at most the other.",
    "divisibility": "As with natural numbers, two things are equal here if each divides the other.", "": "Two things are equal if each is at most the other, or, with sets, if each is contained in the other.",
}


def _about(principle: Principle | None, role: dict | None) -> str:
    """The principle in one sentence, for a reader who does not know its name."""
    if principle is None:
        return ""
    if principle.key == "induction" and principle.data.get("named"):
        return "The theorem used here has an induction built into it: to prove the claim for one case, it may be assumed for the cases before it."
    if principle.key == "induction":
        return _ABOUT_INDUCTION[principle.data.get("kind", "principle")]
    if principle.key == "both sides":
        return _ABOUT_SIDES[principle.data.get("sides") or ""]
    if principle.key == "contradiction" and principle.data.get("negation"):
        return "The claim says that something is not so. To prove it, assume that it is so, and derive something impossible. " \
               "(Logicians call this the proof of a negation, and keep “by contradiction” for the assumption that a claim is false.)"
    if principle.key == "contrapositive" and principle.data.get("both ways"):
        return "“P if and only if Q” says the same as “P is false if and only if Q is false”. The second is proved here."
    if principle.key == "automatic" and principle.data.get("after"):
        return "The other steps prepare the claim. A search by an automatic tactic then finds the rest, and how that goes is not recorded."
    if principle.key == "direct" and principle.data.get("comes to") is not None:
        return "The claim is replaced by another one from which it follows. That one is what remains to be proved."
    if principle.key == "direct" and principle.data.get("extensional") is True:
        return "Two objects are equal if they agree in what determines them: functions in their values, sets in their elements, " \
               "polynomials in their coefficients."
    return _ABOUT.get(principle.key, "")
