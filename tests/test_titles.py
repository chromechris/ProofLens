"""The titles above the parts of a proof. A model wrote them until version 1.8.0, and nothing looked at them: "Existence of an idempotent
in a compact semigroup" stood above a part that shows an intersection not to be empty, and "a property of the absolute value function" above
one about a function that Lean's library calls `abs`. Fixed code writes them now, from the claim that Lean records for the part."""
import re

import pytest

from handmade import _document, goal
from prooflens import linebreaks
from prooflens.explain import _names_here, _title, brought_up_to_date, sheet
from prooflens.model import meant_in
from prooflens.openings import IN_FULL, MEANT, TITLE, sentence, title
from test_steps import recorded

KINDS = {"Proof of an equation", "Proof of an inequality", "Proof of an equivalence", "Proof of an implication", "Proof of an inclusion",
         "Proof of an existence statement", "Part of the proof", "Details of one step", "Why the new claim is enough", "The other direction",
         "Why the case assumed is enough",
         "Derivation of a contradiction", "Rewriting a part of the claim", "Rewriting a part of a known fact", "Rewriting an expression",
         "Steps that finish 8 goals at once"}
GAP = r"\[\\ldots\]|\[…\]"


def shortened(title, claim):
    """Whether the title says the claim word for word, but for what it marks as left out."""
    said = title.removeprefix("Proof that ")
    return title != said and bool(re.search(".+?".join(map(re.escape, re.split(GAP, said))), claim))


def parts(name):
    doc = recorded(name)
    for thm in doc.theorems:
        for part in thm.subproofs() if thm.root is not None else ():
            yield thm, part, sheet(thm, part, doc.consts)


def titles(name, theorem):
    return {part.id.partition(".")[2]: _title(thm, part, {}, sh) for thm, part, sh in parts(name) if thm.name == theorem}


@pytest.mark.parametrize("name", ["Patterns", "Names", "Principles", "Kinds", "Rests", "MathlibBasics", "Imo1964Q1"])
def test_a_title_states_the_very_claim_that_the_sentence_below_it_states(name):
    checked = 0
    for thm, part, sh in parts(name):
        said = _title(thm, part, {}, sh)
        assert "`" not in said and (said == "") == (part is thm.root)  # above the whole proof the page has "Proof"
        assert not re.search(r"\b(?:inl|inr|mp|mpr|succ|zero|refine)\b", said)  # Lean's labels mean nothing to a reader
        said = re.sub(r"^(\w+), in (?:this case|the (?:base case|inductive step|case assumed)),", r"\1", said)
        if not said or said in KINDS or said.startswith("Construction of "):
            continue
        below = [sentence(sh.shown[i], "mathematician", sh.stated, sh.around, sh.things, sh.kinds, sh.over, _names_here(sh, i + 1))
                 for i, line in enumerate(sh.lines) if not line["lean"]]
        said = MEANT.sub("", said)  # a word on what the formula does not show
        assert any(shortened(said, b) for b in below) or part.synthetic, (thm.name, part.id, said)
        assert linebreaks.width(said) <= IN_FULL + len("Proof that "), said
        checked += 1
    assert checked or name in ("Kinds", "Rests")


def test_what_a_part_proves_is_said_for_every_way_a_part_comes_about():
    assert titles("Principles", "Principles.iff_at_the_end")["1"] == "Proof that $q \\to p$"  # have h3 : q → p := by ...
    assert titles("Principles", "Principles.suffices_first")["1"] == "Why the new claim is enough"
    assert titles("Principles", "Principles.links_with_steps")["1.3"] == "Proof that $2 \\cdot b \\le 2 \\cdot c$"  # a link of a calculation
    assert titles("Principles", "Principles.two_denials")["1"] == "Details of one step"


def test_a_claim_that_is_shown_for_one_case_only_is_not_announced_as_if_it_were_shown_outright():
    # Every case of `rcases h with h | h` proves the claim that the whole proof has. (218 parts of the recorded proofs.)
    assert titles("Patterns", "le_self_add_all") == {  # an induction, and its two cases
        "": "", "2": "Proof that $\\forall n \\in \\mathbb{N},\\ k \\le k + n$",
        "2.1": "Proof, in the base case, that $\\forall n \\in \\mathbb{N},\\ 0 \\le 0 + n$",
        "2.2": "Proof, in the inductive step, that $\\forall n \\in \\mathbb{N},\\ k + 1 \\le k + 1 + n$"}
    assert titles("Principles", "Principles.shadow3")["1.2"] == "Proof, in this case, that $1 < 3 \\lor 3 \\le 1$"
    assert titles("Principles", "Principles.wlog_order")["2"] == "Why the case assumed is enough"
    say = lambda role: title("claim", "p a", role, set(), {"p", "a"}, {"p", "a"})
    assert say("") == "Proof that $p(a)$" and say("case") == "Proof, in this case, that $p(a)$"
    assert title("claim", "False", "case", set(), set(), set()) == "Derivation, in this case, of a contradiction"
    assert title("claim", "match a with | b => p", "case", set(), {"p", "a"}, {"p", "a"}) == "Part of the proof"


NAMES = {"a", "b", "c", "n", "s", "f", "g", "p"}


def say(claim, role="", arithmetic=(), elsewhere=()):
    return title("claim", claim, role, set(), NAMES, NAMES, meant=(set(arithmetic), list(elsewhere)))


def test_what_a_title_has_no_room_for_is_left_out_and_marked_as_in_a_quotation():
    long, whole = " + ".join(f"f (a * {n})" for n in range(16)), " + ".join(rf"f(a \cdot {n})" for n in range(16))
    for lean, said in ((f"f a = {long}", rf"$f(a) = {whole}$"), (f"∀ x, {long} < f x", rf"$\forall x,\ {whole} < f(x)$"),
                       (f"f a = {long} ↔ a = b", rf"$f(a) = {whole} \leftrightarrow a = b$"), (f"∃ x, f x = {long}", rf"$\exists x,\ f(x) = {whole}$"),
                       (f"a = b ∧ {long} ∈ s", rf"$a = b \land {whole} \in s$"), (f"Continuous (f ({long}))", rf"$f({whole})$ is continuous")):
        assert sentence(f"To prove: `{lean}`.", "mathematician", set(), NAMES, NAMES) == f"To prove: {said}."
        got = say(lean)
        assert got.count(r"[\ldots]") == 1 and shortened(got, said) and TITLE - 15 < linebreaks.width(got) - len("Proof that ") <= TITLE, got
    # A claim that a title has room for is told in full, up to a few signs more than that.
    assert say(" + ".join(["f a"] * 14) + " = b") == "Proof that $" + " + ".join(["f(a)"] * 14) + " = b$"


def test_what_no_formula_can_be_made_of_is_left_out_of_a_title():
    # `1 b`, where the 1 is a function: the sentence below has the claim as Lean writes it, and so the title says less, not something else.
    assert "`f a = g (1 b)`" in sentence("To prove: `f a = g (1 b)`.", "mathematician", set(), NAMES, NAMES)
    assert say("f a = g (1 b)") == r"Proof that $f(a) = g([\ldots])$" and say("∀ x ∈ s, 1 x = 0") == r"Proof that $\forall x \in s,\ [\ldots] = 0$"
    assert say("1 a → a = b") == r"Proof that $[\ldots] \to a = b$" and say("IsUnit (1 a)") == r"Proof that $[\ldots]$ is a unit"
    assert say("f (1 a)", "case") == r"Proof, in this case, that $f([\ldots])$"
    assert "Type" not in say("∀ (κ : Type w) (w : κ → s), f w = a") and r"[\ldots](" not in say("f (Type w) = f a")  # a universe goes as a whole


def test_where_hardly_anything_would_be_left_the_title_says_what_kind_of_statement_it_is():
    assert say("1 a = 1 b") == say("∀ x, 1 a + 1 x = 1 c") == "Proof of an equation" and say("1 a ≤ 1 b") == "Proof of an inequality"
    assert say("1 a ↔ 1 b") == "Proof of an equivalence" and say("∃ x, 1 x") == "Proof of an existence statement"
    assert say("a = b → 1 a") == "Proof of an implication" and say("¬ 1 a") == "Proof that a statement is false"  # the point of it is what cannot be said
    assert say("1 a ∧ 1 b ∧ 1 c") == "Proof of 3 statements" and say("1 a ∨ 1 b") == "Proof that one of 2 statements holds"
    assert say("1 a ∈ 1 s") == "Proof of a membership statement" and say("1 a ≠ 1 b") == "Proof that two things are different"
    assert say("∀ᵐ x ∂s, 1 x") == "Proof that something holds almost everywhere" and say("∀ᶠ x in f a, 1 x") == "Proof that something holds eventually"
    assert say("f (1 a) (1 b) = g (1 a) (1 b) (1 c)") == "Proof of an equation"  # with five gaps a title is a riddle
    assert say("∀ P : ℕ → Prop, (∀ n ∈ s, P n) ↔ a = b") == "Proof of an equivalence"  # and not "∀ P : ℕ → […]", for a property P
    assert say("match a with | b => p") == say("f (match a with | b => p) = c") == "Part of the proof"  # it cannot be read at all
    assert say("False") == "Derivation of a contradiction"


def test_a_claim_about_another_kind_of_number_says_where_it_holds():
    """Lean prints `↑d = 1` for the claim that d is 1 modulo p, and "Proof that $d = 1$" is false. The sentence below the title
    has a note on that; a title stands alone."""
    table = {"↑a = 1": {"hidden\t↑a = 1\tZMod p"}, "∀ x, ↑(f x) = 0": {"hidden\t↑(f x) = 0\tℚ"}, "a = b": set(), "n / 2 ≤ n": {"natDiv"}}
    assert meant_in("↑a = 1", table) == (set(), [("↑a = 1", "ZMod p")]) and meant_in("a = b", table) == meant_in("b = a", table) == (set(), [])
    assert meant_in("n / 2 ≤ n", table) == ({"natDiv"}, [])
    assert say("↑a = 1", elsewhere=[("↑a = 1", "ZMod p")]) == r"Proof that $a = 1$ in $\operatorname{ZMod}(p)$"
    assert say("∀ x, ↑(f x) = 0", "case", elsewhere=[("↑(f x) = 0", "ℚ")]) == r"Proof, in this case, that $\forall x,\ f(x) = 0$ in $\mathbb{Q}$"
    assert say("¬1 = 0", elsewhere=[("1 = 0", "s")]) == r"Proof that $1 \ne 0$ in $s$"
    # Of a relation that is only a part of the claim, and of a kind that no formula can be made of, it cannot be said in a word.
    assert say("↑a = 1 ∨ a = b", elsewhere=[("↑a = 1", "ZMod p")]) == "Proof that one of 2 statements holds"
    assert say("↑a = 1", elsewhere=[("↑a = 1", "1 b")]) == "Proof of an equation"
    # Nor where a letter that the claim brings in is something else in another step.
    two = {"x : ℕ", "x : ℝ", "f : ℕ → ℕ"}
    assert title("claim", "∀ x, ↑(f x) = 0", "", set(), NAMES | {"x"}, NAMES | {"x"}, two, meant=(set(), [("↑(f x) = 0", "ℚ")])) == "Proof of an equation"


def test_arithmetic_that_is_not_the_ordinary_kind_has_a_word_beside_it():
    assert say("n / 2 ≤ n", arithmetic=["natDiv"]) == r"Proof that $\frac{n}{2} \le n$ (division of natural numbers rounds down)"
    assert say("n - 1 + 1 = n", arithmetic=["natSub"]) == "Proof that $n - 1 + 1 = n$ (subtraction of natural numbers stops at 0)"
    assert say("(n - 1) / 2 ≤ n", arithmetic=["natDiv", "natSub"]).endswith(
        " (division of natural numbers rounds down, and their subtraction stops at 0)")
    assert say("n.sqrt ≤ n", arithmetic=["natSqrt"]) == r"Proof that $\operatorname{sqrt}(n) \le n$ (sqrt rounds down)"
    assert say("0 (2 * a) = 0") == r"Proof that $0(2 \cdot a) = 0$ (the 0 before a bracket is a function)"
    # Where the division stands in what the title leaves out, there is nothing to explain.
    assert say("f a = g (1 (n / 2))", arithmetic=["natDiv"]) == r"Proof that $f(a) = g([\ldots])$"
    assert titles("Principles", "Principles.halves")["2"] == r"Proof that $\frac{n + 1}{2} \le n + 1$ (division of natural numbers rounds down)"


def test_an_object_that_is_to_be_given():
    names = NAMES
    assert title("object", "f a", "", set(), names, names) == "Construction of an element of $f(a)$"
    assert title("object", "1 a", "", set(), names, names) == "Construction of an object"
    assert title("object", "a ≃ b", "", set(), names, names) == "Construction of a bijection from $a$ to $b$" or \
        title("object", "a ≃ b", "", set(), names, names).startswith("Construction of ")


def test_two_sides_that_lean_prints_alike_make_no_title():
    """`𝓝 0 ≤ 𝓝 0`, for two topologies on one space: "Proof that N(0) ≤ N(0)" would be a title for nothing."""
    assert say("𝓝 0 ≤ 𝓝 0") == "Proof of an inequality" and say("gcd = gcd") == "Proof of an equation"
    assert say("∀ (x y : s), x ≤ y ↔ x ≤ y") == "Proof of an equivalence"
    assert say("0 < 0") == "Proof that $0 < 0$" and say("a + 1 = a + 1") == "Proof that $a + 1 = a + 1$"  # a contradiction; and what hides nothing


def test_steps_that_work_on_several_goals_say_so():
    assert titles("Principles", "Principles.some_of_the_cases_cannot_arise")["2"] == "Steps that finish 8 goals at once"


def test_steps_inside_the_reason_for_a_link_do_not_prove_the_link():
    # `_ ≤ c := mul_le hb (by simp)`: the title was the link's own relation, and the steps below it prove `0 ≤ a`.
    chain = "calc\n    a ≤ b := h\n    _ ≤ c := k.trans (by omega)"
    source = f"theorem t (a b c : Nat) (h : a ≤ b) (k : b ≤ c) : a ≤ c := by\n  {chain}\n"
    known = [("a", "Nat", False), ("b", "Nat", False), ("c", "Nat", False), ("h", "a ≤ b", True), ("k", "b ≤ c", True)]
    block = source[source.index("by\n  calc"):].rstrip()
    doc = _document(source, block, [
        (None, "Lean.Parser.Term.byTactic", block, [goal("g0", "a ≤ c", *known)], []),
        (0, "Lean.calcTactic", chain, [goal("g0", "a ≤ c", *known)], []),
        (1, "Lean.calcFirstStep", "a ≤ b := h", [], []), (1, "Lean.calcStep", "_ ≤ c := k.trans (by omega)", [], []),
        (3, "Lean.Parser.Tactic.omega", "omega", [goal("g1", "c ≤ c", *known)], [])])
    thm = doc.theorems[0]
    link = next(n for n in thm.root.walk() if n.text.startswith("_ ≤ c"))
    assert link.synthetic and link.proves() == ("claim", "c ≤ c")


def test_a_sign_that_stands_for_two_things_is_not_put_in_a_title():
    names = {"a", "b"}
    note = "Notation: Not every `/` here is of that kind."
    assert title("claim", "a / 2 = b", "", set(), names, names) == "Proof that $\\frac{a}{2} = b$"
    assert title("claim", "a / 2 = b", "", set(), names, names, line=note) == "Proof of an equation"


def test_the_title_that_a_model_gave_a_saved_part_gives_way():
    doc = recorded("Principles")
    thm = next(t for t in doc.theorems if t.name == "Principles.iff_at_the_end")
    entry = {"key": "k", "findings": [], "subproofs": {part.id: {"title": "Existence of an idempotent", "mathematician": []} for part in thm.subproofs()}}
    for _ in range(2):  # doing it again changes nothing
        entry = brought_up_to_date(entry, thm, doc.consts)
        assert [p["title"] for p in entry["subproofs"].values()][:2] == ["", "Proof that $q \\to p$"]


def test_steps_behind_a_comment_still_prove_the_link_they_are_written_for():
    # `_ ≤ c := by` with a comment before the first step: the Exact reading said that the steps prove "not the link itself".
    second = "_ ≤ c := by\n      -- we have it (by k)\n      /- and\n      so -/ exact k"
    chain = "calc\n    a ≤ b := h\n    " + second
    source = f"theorem t (a b c : Nat) (h : a ≤ b) (k : b ≤ c) : a ≤ c := by\n  {chain}\n"
    known = [("a", "Nat", False), ("b", "Nat", False), ("c", "Nat", False), ("h", "a ≤ b", True), ("k", "b ≤ c", True)]
    doc = _document(source, source[source.index("by\n  calc"):].rstrip(), [
        (None, "Lean.Parser.Term.byTactic", source[source.index("by\n  calc"):].rstrip(), [goal("g0", "a ≤ c", *known)], []),
        (0, "Lean.calcTactic", chain, [goal("g0", "a ≤ c", *known)], []),
        (1, "Lean.calcFirstStep", "a ≤ b := h", [], []), (1, "Lean.calcStep", second, [], []),
        (1, "Lean.Parser.Tactic.exact", "exact k", [goal("g1", "b ≤ c", *known)], [])])
    lines = [line["text"] for line in doc.theorems[0].root.exact()]
    assert "One link of the calc chain, as the author wrote it; the steps written for it prove `b ≤ c`" in " ".join(lines)
    assert not any("not the link itself" in line for line in lines)
