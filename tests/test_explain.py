"""Checks the model-independent audit and the explain loop, using a scripted fake model."""
import json
from pathlib import Path

from prooflens.explain import (_fix_latex, _function_powers, brought_up_to_date, explain_subproof,
                               rule_findings, sheet)
from prooflens.model import build_document

ROOT = Path(__file__).resolve().parent.parent


def load(stem="Basics"):
    trace = json.loads((ROOT / f"tests/fixtures/{stem}.trace.json").read_text(encoding="utf-8"))
    return build_document(trace, (ROOT / f"examples/{stem}.lean").read_text(encoding="utf-8"))


def item(text, *lines):
    return {"lines": list(lines), "text": text}


def problems(doc, thm, audience, items, sub=None):
    sh = sheet(thm, sub or thm.root, doc.consts)
    return [(f["item"], f["problem"]) for f in rule_findings(sh, audience, items)]


def and_swap():
    """Its part reads: 1 the goal, 2 intro h, 3 constructor, 4 exact h.2, 5 exact h.1."""
    doc = load()
    return doc, doc.theorems[1]


def test_the_model_is_shown_the_exact_reading_line_by_line():
    doc, thm = and_swap()
    text = sheet(thm, thm.root, doc.consts).text
    assert "1. Given `p q : Prop`. To prove: `p ∧ q → q ∧ p`." in text
    assert "2. [step: intro h] Adds the known fact `h : p ∧ q`; the claim becomes `q ∧ p`." in text
    assert "⊢" not in text  # no raw goals: the lines carry what the goals show
    # Lean's goal labels are presented as labels, not as descriptions of a case.
    assert "(1) the goal labelled left: replaces the claim" in text
    assert ("4. [step: exact h.2] The goal Lean labels `left`: finishes the proof of `q`; "
            "the step names the known fact `h : p ∧ q`.") in text
    assert thm.root.exact()[3]["text"].startswith("Case `left`: finishes the proof of `q`;")  # the page's wording

    doc = load()
    nested = sheet(doc.theorems[4], doc.theorems[4].nodes()["t4.1.2"], doc.consts).text  # the cons case
    assert "The proof as a whole starts from:\n  Given `xs ys : List Nat`." in nested
    rewrite = sheet(doc.theorems[0], doc.theorems[0].root, doc.consts).text  # zero_add'
    assert "(inside the step of line 5) [step: ← Nat.add_assoc]" in rewrite
    assert "LEMMA STATEMENTS" in rewrite and "Nat.add_assoc : " in rewrite


def test_complete_explanation_passes():
    doc, thm = and_swap()
    items = [
        item("Assume $p \\land q$; we must show $q \\land p$.", 1, 2),
        item("It suffices to prove $q$ and $p$ separately.", 3),
        item("Both follow from the assumption.", 4, 5),
    ]
    assert problems(doc, thm, "mathematician", items) == []


def test_line_nobody_restates_is_reported():
    doc, thm = and_swap()
    found = problems(doc, thm, "mathematician", [item("Assume $p \\land q$.", 2)])
    assert len(found) == 1 and found[0][0] == 0
    assert "line 3 [step: constructor]" in found[0][1] and "line 5 [step: exact h.1]" in found[0][1]
    assert "line 1" not in found[0][1]  # restating the goal is optional


def test_item_without_lines_is_reported():
    doc, thm = and_swap()
    items = [item("A remark about nothing."), item("All of it.", 2, 3, 4, 5)]
    assert problems(doc, thm, "undergraduate", items)[0][0] == 1


def test_whole_answer_pasted_into_one_sentence_is_rejected():
    doc, thm = and_swap()
    pasted = item('title: Swap items": [ { "lines": [2], "content": "Assume $p \\land q$." } ]', 2)
    found = problems(doc, thm, "mathematician", [pasted, item("Split.", 3), item("Done.", 4, 5)])
    assert found == [(1, "This is not one or two sentences.")]


def test_items_must_follow_the_order_of_the_lines():
    doc, thm = and_swap()
    items = [item("Split into two.", 3), item("Assume $p \\land q$.", 2), item("Done.", 4, 5)]
    (found,) = problems(doc, thm, "mathematician", items)
    assert found[0] == 2 and "Out of order" in found[1]


def test_one_item_may_not_swallow_a_whole_part():
    doc = load()
    thm = doc.theorems[0]  # zero_add': eight lines
    (found,) = problems(doc, thm, "mathematician", [item("By induction, with rewriting.", 2, 3, 4, 5, 6, 7, 8)])
    assert found[0] == 1 and "7 lines at once" in found[1]


def test_backward_step_may_not_be_told_as_an_established_fact():
    doc = load("MathlibBasics")
    thm = next(t for t in doc.theorems if t.name == "injective_comp'")  # line 3: apply hf
    rest = [item("Let $x, y$ with $g(f(x)) = g(f(y))$.", 2), item("Likewise for $g$: it suffices that "
            "$g(f(x)) = g(f(y))$.", 4), item("This is the assumption.", 5)]
    told_forwards = [rest[0], item("Since $f$ is injective, $f(x) = f(y)$.", 3), *rest[1:]]
    (found,) = problems(doc, thm, "mathematician", told_forwards)
    assert found[0] == 2 and "backward step" in found[1]
    told_backwards = [rest[0], item("As $f$ is injective, it suffices to show $f(x) = f(y)$.", 3), *rest[1:]]
    assert problems(doc, thm, "mathematician", told_backwards) == []


def test_number_that_occurs_nowhere_in_the_part_is_reported():
    doc, thm = and_swap()  # no number anywhere in this proof
    rest = [item("Two parts.", 3), item("Done.", 4, 5)]
    (found,) = problems(doc, thm, "mathematician", [item("Assume $p \\land q$, so $7 = 7$.", 2), *rest])
    assert found[0] == 1 and "contain 7," in found[1]
    # 0, 1 and 2 arrive with ordinary notation and are let through.
    assert problems(doc, thm, "mathematician", [item("Assume $p \\land q$ with $0 < 1$.", 2), *rest]) == []
    # An index on a variable is a name, not a number of the proof.
    assert problems(doc, thm, "mathematician", [item("Assume $h_1 : p \\land q$.", 2), *rest]) == []
    doc = load("MathlibBasics")
    amgm = doc.theorems[0]  # two_mul_le_add_sq': 0 and 2 occur, 4 does not
    fine = [item("We have $0 \\le (a-b)^2$.", 2), item("Expand.", 3, 4), item("So $0 \\le a^2 - 2ab + b^2$.", 5)]
    assert problems(doc, amgm, "mathematician", [*fine, item("Hence $2ab \\le a^2 + b^2$.", 6)]) == []
    (found,) = problems(doc, amgm, "mathematician", [*fine, item("Hence $4ab \\le 2a^2 + 2b^2$.", 6)])
    assert found[0] == 4 and "contain 4," in found[1]


def test_lean_vocabulary_only_matters_for_non_lean_readers():
    doc, thm = and_swap()
    items = [item("We use `intro` and then simp, by And.left.", 2, 3, 4, 5)]
    assert problems(doc, thm, "lean_learner", items) == []
    (found,) = problems(doc, thm, "mathematician", items)
    assert found[0] == 1
    for word in ("intro", "simp", "And.left", "backticks"):
        assert word in found[1]


def test_ordinary_words_and_maths_are_not_flagged():
    doc, thm = and_swap()
    items = [item("We obtain the exact claim $rw = simp$ and decide it.", 2, 3, 4, 5)]
    assert problems(doc, thm, "mathematician", items) == []


def test_latex_broken_by_json_escapes_is_repaired():
    # "\text", "\to", "\frac", "\rho", "\beta", "\neq" each written with one backslash in JSON.
    broken = json.loads('"$p \\text{ and } q \\to r$, $\\frac{a}{b}$, $\\rho \\beta$, $a \\neq b$"')
    assert "\t" in broken and "\n" in broken
    assert _fix_latex(broken) == r"$p \text{ and } q \to r$, $\frac{a}{b}$, $\rho \beta$, $a \neq b$"


def test_calc_link_may_not_be_told_as_the_claim_being_reduced():
    doc = load("MathlibBasics")
    thm = next(t for t in doc.theorems if t.name == "abs_mul_le_one")
    sh = sheet(thm, thm.root, doc.consts)
    link = next(i for i, line in enumerate(sh.lines, 1) if line["lean"].startswith("|x * y| = |x| * |y|"))
    assert "link of the calc chain" in sh.lines[link - 1]["text"]
    wrong = rule_findings(sh, "undergraduate", [item("The claim reduces to $|x| \\cdot |y|$.", link)])
    assert any("links of a calc chain" in f["problem"] for f in wrong)
    right = rule_findings(sh, "undergraduate", [item("First, $|x y| = |x| \\cdot |y|$.", link)])
    assert not any("links of a calc chain" in f["problem"] for f in right)


def test_slips_of_form_are_put_right_without_asking_the_model():
    # LaTeX inside quoted Lean code would be shown letter for letter.
    assert _fix_latex(r"The tactic `obtain \langle m, hm \rangle := ha` gives $m$.") == \
        "The tactic `obtain ⟨m, hm⟩ := ha` gives $m$."
    assert _fix_latex(r"`rw [\leftarrow \text{Nat.add_assoc}, ih]` and `have : a \le b`") == \
        "`rw [← Nat.add_assoc, ih]` and `have : a ≤ b`"
    assert _fix_latex(r"`n : \mathbb{N}` and `\foo x`") == r"`n : ℕ` and `\foo x`"  # unknown: left alone
    # One backslash too many is a line break to LaTeX; mathematics outside code is not touched.
    assert _fix_latex("Let $n \\\\text{ be } \\le m$.") == r"Let $n \text{ be } \le m$."
    # A remainder written with the macro for a congruence would display as "n (mod 3)".
    assert _fix_latex(r"Let $t = n \pmod 3$; then $2^n \equiv 2^{n \pmod 3} \pmod 7$.") == \
        r"Let $t = n \bmod 3$; then $2^n \equiv 2^{n \bmod 3} \pmod 7$."
    assert _fix_latex(r"$2^t \equiv 1 \pmod 7 \leftrightarrow n \pmod 3 = 0$ and $c \pmod b < b$") == \
        r"$2^t \equiv 1 \pmod 7 \leftrightarrow n \bmod 3 = 0$ and $c \bmod b < b$"
    # The sheet's own labels, copied into a sentence.
    assert _fix_latex("(inside the step of line 2) [step: rw [h, add_comm]] The claim becomes $b$.") == \
        "The claim becomes $b$."
    assert _fix_latex("[step: `exact this hn`] Done; see [step: never closed") == "Done; see [step: never closed"


def test_raw_symbols_inside_maths_are_reported():
    doc, thm = and_swap()
    lines = (2, 3, 4, 5)
    assert problems(doc, thm, "mathematician", [item("Assume $p \\land q$ — then done.", *lines)]) == []
    (found,) = problems(doc, thm, "mathematician", [item("Assume $p ∧ q$.", *lines)])
    assert found[0] == 1 and "∧" in found[1]


def test_invented_result_of_an_automation_step_is_reported():
    doc = load()
    thm = doc.theorems[4]  # length_append': line 3 is `simp` on the nil case, line 4 the cons case
    frame, rest = item("By induction on the list.", 2), item("The other case is treated separately.", 4)
    invented = [frame, item("In the base case the claim simplifies to $|ys| = |ys|$.", 3), rest]
    assert [(p[0], "automation" in p[1]) for p in problems(doc, thm, "lean_learner", invented)] == [(2, True)]
    honest = [frame, item("The base case $|ys| = 0 + |ys|$ follows by routine simplification.", 3), rest]
    assert problems(doc, thm, "lean_learner", honest) == []
    # A step whose resulting claim Lean does record may be described as a reduction.
    case = thm.nodes()["t4.1.2"]  # line 2: simp only [...], line 3: omega
    recorded = [item("The claim reduces to $a + b + 1 = a + 1 + b$.", 2), item("That is arithmetic.", 3)]
    assert problems(doc, thm, "lean_learner", recorded, sub=case) == []


def test_unknown_latex_commands_are_reported():
    doc, thm = and_swap()
    lines = (2, 3, 4, 5)
    fine = [item("Let $x \\in \\mathbb{R}$ with $\\lvert x \\rvert \\le \\frac{a}{b}$ and $g \\circ f$.", *lines)]
    assert problems(doc, thm, "lean_learner", fine) == []
    (found,) = problems(doc, thm, "lean_learner", [item("Let $x, y \\rin \\alpha$.", *lines)])
    assert found[0] == 1 and "\\rin" in found[1] and "\\alpha" not in found[1]


def test_lean_notation_inside_maths_is_reported_but_text_labels_are_fine():
    doc, thm = and_swap()
    lines = (2, 3, 4, 5)
    fine = [item("So $\\text{length}(xs) + a = |xs| + a$ and $f(x).$", *lines)]
    assert problems(doc, thm, "mathematician", fine) == []
    (found,) = problems(doc, thm, "undergraduate", [item("So $(x :: xs ++ ys).length = n$.", *lines)])
    for spelling in ("::", "++", ").length"):
        assert spelling in found[1]
    assert problems(doc, thm, "lean_learner", [item("So $(x :: xs).length = n$.", *lines)]) == []


class ScriptedModel:
    """Stands in for a backend: returns canned answers and records what it was asked."""
    name = "scripted"

    def __init__(self, answers):
        self.answers = list(answers)
        self.requests = []
        self.contexts = []

    def complete(self, system, context, turns, schema):
        self.requests.append(turns)
        self.contexts.append(context)
        return self.answers.pop(0)


def test_cut_off_answer_is_asked_for_again_differently():
    from prooflens.backends import OllamaBackend
    backend = OllamaBackend("some-model")
    backend._think, backend._capabilities = False, []
    replies = [{"done_reason": "length", "message": {"content": '{"title": "x", "it'}},
               {"done_reason": "stop", "message": {"content": '{"ok": 1}'}}]
    sent = []

    def request(path, payload=None, timeout=900):
        sent.append(dict(payload["options"]))
        return replies[len(sent) - 1]

    backend._request = request
    assert backend.complete("system", "trace", [{"role": "user", "content": "q"}], {}) == {"ok": 1}
    first, second = sent
    # Nothing is left to chance at first, and a runaway answer is capped.
    assert first["temperature"] == 0 and first["num_predict"] < first["num_ctx"]
    # The same request would fail the same way, so the second one differs.
    assert second["temperature"] > 0 and second["seed"] and second["repeat_penalty"] > 1
    assert second["num_ctx"] == 2 * first["num_ctx"]


def test_variable_lean_named_itself_is_shown_primed_and_may_not_be_merged():
    trace = json.loads((ROOT / "tests/fixtures/Imo1964Q1.trace.json").read_text(encoding="utf-8"))
    doc = build_document(trace, (ROOT / "tests/fixtures/Imo1964Q1.lean").read_text(encoding="utf-8"))
    thm = next(t for t in doc.theorems if t.name == "imo1964_q1a")  # (_ : 0 < n) is Lean's x✝
    sh = sheet(thm, thm.root, doc.consts)
    assert thm.root.exact()[0]["text"].startswith("Given `n : ℕ`, `x✝ : 0 < n`.")  # the page keeps Lean's name
    assert "1. Given `n : ℕ`, `x' : 0 < n`." in sh.text and "✝" not in sh.text  # the model sees a prime
    merged = rule_findings(sh, "mathematician", [item("Let $n$ be a natural number and $x > 0$.", 1)])
    assert any("x', which is a different variable from x" in f["problem"] for f in merged)
    kept_apart = rule_findings(sh, "mathematician", [item("Let $n > 0$, a fact we call $x'$.", 1)])
    assert not any("different variable" in f["problem"] for f in kept_apart)


OK = {"says": "s", "check": "c", "verdict": "supported", "problem": ""}


def doubt(problem):
    return {"says": "s", "check": "c", "verdict": "not_supported", "problem": problem}


def test_each_sentence_is_checked_alone_and_a_doubted_one_gets_one_rewrite():
    doc, thm = and_swap()
    goal = item("We prove that $p \\land q$ implies $q \\land p$.", 1)
    bad = {"title": "Swap", "items": [goal, item("Assume $p \\land q$.", 2)]}
    good = {"title": "Swap", "items": [goal, item("Assume $p \\land q$.", 2),
                                       item("Prove each half from it.", 3, 4, 5)]}
    rewritten = {"text": "It suffices to prove $q$ and $p$; both are parts of the assumption."}
    model = ScriptedModel([bad, good, OK, OK, doubt("vague"), rewritten, OK])

    answer, findings = explain_subproof(model, thm, thm.root, "mathematician", doc.consts)

    write, repair, _, review1, review2, rewrite, review3 = model.requests
    assert "1. Given `p q : Prop`" in model.contexts[0]  # the writer is shown the whole part
    assert "No item restates line 3 [step: constructor]" in repair[-1]["content"]  # after the rules
    # The reviewer is shown one sentence and the lines it claims to restate, nothing else.
    assert model.contexts[3] == "" and "THE SENTENCE:\nAssume $p \\land q$." in review1[0]["content"]
    assert "  line 2: [step: intro h] Adds the known fact" in review1[0]["content"]
    assert "line 3" not in review1[0]["content"] and "  line 3: [step: constructor]" in review2[0]["content"]
    assert "The problem: vague" in rewrite[0]["content"] and "Prove each half from it." in rewrite[0]["content"]
    assert "It suffices to prove $q$ and $p$" in review3[0]["content"]
    assert findings == []
    # Stored for the page: the steps to highlight and the Exact lines (from 0) each sentence restates.
    assert answer == {"title": "Swap", "items": [
        {"text": goal["text"], "steps": ["t1"], "lines": [0]},
        {"text": "Assume $p \\land q$.", "steps": ["t1.1"], "lines": [1]},
        {"text": rewritten["text"], "steps": ["t1.2", "t1.3", "t1.4"], "lines": [2, 3, 4]},
    ]}


def test_sentence_that_fails_twice_is_replaced_by_the_exact_lines():
    doc, thm = and_swap()
    good = {"title": "Swap", "items": [item("Assume $p \\land q$.", 2),
                                       item("Prove each half from it.", 3, 4, 5)]}
    model = ScriptedModel([good, OK, doubt("vague"), {"text": "Both halves hold."}, doubt("still vague")])

    answer, findings = explain_subproof(model, thm, thm.root, "mathematician", doc.consts)

    goal, first, *rest = answer["items"]
    # The goal of the part, which this writer left out, is shown as it stands; that is no finding.
    assert (goal["exact"], goal["lean"], goal["text"]) == (
        True, "", "Given `p q : Prop`. To prove: `p ∧ q → q ∧ p`.")
    assert first == {"text": "Assume $p \\land q$.", "steps": ["t1.1"], "lines": [1]}
    # No sentence in doubt reaches the page: Lean's own lines stand in for it.
    assert [(it["exact"], it["lean"], it["lines"]) for it in rest] == [
        (True, "constructor", [2]), (True, "exact h.2", [3]), (True, "exact h.1", [4])]
    assert rest[1]["text"] == "Case `left`: finishes the proof of `q`; the step names the known fact `h : p ∧ q`."
    assert findings == [{"item": n, "problem": "vague", "source": "model"} for n in (3, 4, 5)]


def test_line_the_model_leaves_out_is_shown_as_the_exact_line():
    doc, thm = and_swap()
    partial = {"title": "Swap", "items": [item("Assume $p \\land q$.", 2), item("Split it.", 3)]}
    model = ScriptedModel([partial, partial, OK, OK])  # the repair round changes nothing

    answer, findings = explain_subproof(model, thm, thm.root, "mathematician", doc.consts)

    assert [it.get("exact", False) for it in answer["items"]] == [True, False, False, True, True]
    # A step left out is reported; the goal line, which a writer may leave out, is only shown.
    assert findings == [{"item": n, "problem": "The model left this line out.", "source": "rule"} for n in (4, 5)]


def test_unusable_answer_costs_only_the_sentences_that_needed_it():
    from prooflens.backends import AnswerError
    doc, thm = and_swap()
    cut_off = AnswerError("some-model: the answer was cut off")

    class Failing(ScriptedModel):
        def complete(self, *args):
            reply = super().complete(*args)
            if isinstance(reply, Exception):
                raise reply
            return reply

    # No answer at all for the part: every line is shown exactly, and the page says why.
    answer, findings = explain_subproof(Failing([cut_off]), thm, thm.root, "mathematician", doc.consts)
    assert [it.get("exact") for it in answer["items"]] == [True] * 5 and len(findings) == 5
    assert all("no usable answer" in f["problem"] and "cut off" in f["problem"] for f in findings)

    # A check that cannot be made counts as a failed check; a rewrite that fails changes nothing.
    good = {"title": "Swap", "items": [item("Assume $p \\land q$.", 2),
                                       item("Prove each half from it.", 3, 4, 5)]}
    answer, findings = explain_subproof(Failing([good, cut_off, cut_off, OK]), thm, thm.root,
                                        "mathematician", doc.consts)
    assert [it.get("exact", False) for it in answer["items"]] == [True, True, False]  # goal, line 2, the rest
    assert "could not be checked" in findings[0]["problem"] and len(findings) == 1


def test_rule_failure_needs_no_review_and_the_rewrite_is_checked_by_both():
    doc = load("MathlibBasics")
    thm = next(t for t in doc.theorems if t.name == "injective_comp'")
    told = {"title": "Injective", "items": [
        item("Let $x, y$ with $g(f(x)) = g(f(y))$; we show $x = y$.", 2),
        item("Since $f$ is injective, $f(x) = f(y)$.", 3),  # line 3 is a backward step
        item("It suffices that $g(f(x)) = g(f(y))$.", 4),
        item("This is the assumption.", 5)]}
    fixed = {"text": "As $f$ is injective, it suffices to show $f(x) = f(y)$."}
    # Order of requests: write, repair (the rules object), then per sentence: review of 1;
    # sentence 2 fails a rule, so it goes straight to a rewrite, which is then reviewed; 3; 4.
    model = ScriptedModel([told, told, OK, fixed, OK, OK, OK])

    answer, findings = explain_subproof(model, thm, thm.root, "mathematician", doc.consts)

    assert "backward step" in model.requests[3][0]["content"]  # the rewrite is told the rule it broke
    assert [it["text"] for it in answer["items"]][2] == fixed["text"] and findings == []


def test_induction_on_a_fact_may_not_be_told_as_induction_on_a_variable():
    from handmade import induction_doc

    doc = induction_doc()
    (thm,) = doc.theorems

    def found(text, line=2, reader="mathematician"):
        return [p for _, p in problems(doc, thm, reader, [item(text, line)]) if "No item restates" not in p]

    assert "not over a variable" in found("The claim is proved by induction on $n$.")[0]
    assert "not over a variable" in found("The claim is proved by induction on $0 < n$.")[0]
    assert found("The claim is proved by induction on the hypothesis $n \\lt m$.") == []
    assert found("The claim is proved by an induction, set out below.") == []
    # Where the line has no such note, the rule is silent.
    plain = induction_doc(on="n")
    assert not any("not over a variable" in p for _, p in problems(
        plain, plain.theorems[0], "mathematician", [item("By induction on $n$.", 2)]))
    # Lean does not mark a fact as an induction hypothesis: only the author's name `ih` does.
    named = "The lines do not say which fact"
    assert named in found("We prove $n! < m!$, and the induction hypothesis is $n < m$.", 1)[0]
    assert not any(named in p for p in found(
        "We get a number $k$ and the induction hypothesis $n! < k!$.", 4, "lean_learner"))  # `ih : n ! < k !`


def test_fixed_variable_may_not_be_given_a_for_all():
    from handmade import induction_doc

    doc = induction_doc()
    (thm,) = doc.theorems

    def found(text, line):
        return [p for _, p in problems(doc, thm, "undergraduate", [item(text, line)]) if '"for all"' in p]

    # Line 4 introduces k and the fact n ! < k !, about the one n of the proof.
    assert found("We now have a number $k$ and the fact that for all $n$, $n! < k!$.", 4)
    assert found("We now know $\\forall n, n! < k!$.", 4)
    assert not found("For any number $k$ of this kind we know $n! < k!$.", 4)  # k is introduced here
    assert not found("We now have a number $k$ with $n! < k!$.", 4)
    # Line 1 introduces n and m, so there "for all" is a fair reading of the statement.
    assert not found("For all natural numbers $n$ and $m$ with $n < m$ we show $n! < m!$.", 1)
    # A variable the lines do not mention is the sentence's own, not a fixed one.
    assert not found("We have $n! < k!$, so for every bound $b$ below $n!$ also $b < k!$.", 4)


def test_tending_to_infinity_may_not_be_told_as_convergence():
    from handmade import limit_doc

    doc = limit_doc()
    (thm,) = doc.theorems

    def found(text, line, reader="mathematician"):
        return [p for _, p in problems(doc, thm, reader, [item(text, line)])]

    assert any("not convergence" in p for p in found("This shows that $|r|^n$ converges at infinity.", 2))
    assert found("This shows that $|r|^n$ tends to infinity as $n$ grows.", 2) == []
    # Line 1 also has a fact about convergence to 0, so the word is in order there.
    assert not any("not convergence" in p for p in found(
        "Given that $r^n$ converges to $0$, we show that $|r|^n$ tends to infinity.", 1))
    # Lean's own notation for limits says nothing to a reader who does not know Lean.
    leaked = "This proves Tendsto $|r|^n$ atTop atTop."
    assert any("notation for limits (Tendsto, atTop)" in p for p in found(leaked, 2))
    assert not any("notation for limits" in p for p in found(leaked, 2, "lean_learner"))


def test_lean_notation_and_labels_are_kept_from_readers_who_do_not_know_lean():
    from handmade import induction_doc

    doc = induction_doc()  # facts h, hk, ih; variables n, m, k; goals labelled refl and step
    (thm,) = doc.theorems

    def found(text, reader="mathematician", line=4):
        return " ".join(p for _, p in problems(doc, thm, reader, [item(text, line)]))

    # Lean's way of applying a function, and of taking a part of a fact.
    for formula in ("$n! < k.succ!$", "$n! < k'.succ!$", "$n.\\text{descFactorial}(k) \\le n^k$", "$h.1$"):
        assert "uses Lean notation" in found(f"We must prove {formula}.")
    assert "uses Lean notation" not in found("We must prove $n! < (k + 1)!$, about $1.5$ times more.")
    # Lean's name for a contradiction.
    assert "Lean's name for a contradiction" in found("It remains to prove $\\text{False}$.")
    assert "Lean's name for a contradiction" in found("This proves False.")
    assert "Lean's name for a contradiction" not in found("It remains to derive a contradiction.")
    # The author's names for facts, and Lean's for goals.
    assert "Lean's labels (hk)" in found("By hk we know that $n + 1 \\le k$.")
    assert "Lean's labels (hk)" in found("By $hk$ we know that $n + 1 \\le k$.")
    assert "Lean's labels (h)" in found("This follows from $h$.")
    assert "Lean's labels (refl)" in found("In the case refl there is nothing to prove.")
    assert "Lean's labels" not in found("In the next step we use $n + 1 \\le k$, which holds here.")  # `step`
    assert "Lean's labels" not in found("Since $n \\le k$ and $n! < k!$, the claim follows for $k + 1$.")
    # Words for the proof's text.
    assert "proof's text (block)" in found("This block as a whole proves $n! < m!$.")
    # A reader who is learning Lean is meant to see all of these.
    learner = found("By hk, this block proves False in the case refl, giving $n! < k.succ!$.", "lean_learner")
    assert "Lean" not in learner and "proof's text" not in learner
    # A backslash a model puts before one of Lean's own symbols inside quoted code is dropped.
    assert _fix_latex("Given `\\𝕜 : Type` and `inst\\✝ : Field \\𝕜`.") == "Given `𝕜 : Type` and `inst✝ : Field 𝕜`."


def test_garbled_relation_is_rejected_and_two_more_slips_of_form_are_put_right():
    doc, thm = and_swap()
    found = " ".join(p for _, p in problems(doc, thm, "mathematician", [item("Then $2^t \\not\\not\\to 1$.", 2)]))
    assert "twice in a row" in found
    assert "twice in a row" not in " ".join(
        p for _, p in problems(doc, thm, "mathematician", [item("Then $a \\not\\equiv b$ and $x \\notin S$.", 2)]))
    # A bracketed exponent after a bare caret, and "in" written as text for membership.
    assert _fix_latex("$(2 * n) ^ (2 * (n / 3)) * 4 ^ (n + 1)$") == "$(2 * n) ^{(2 * (n / 3))} * 4 ^{(n + 1)}$"
    assert _fix_latex("$a^{b} + c^2 + d ^ (e$") == "$a^{b} + c^2 + d ^ (e$"  # nothing to mend, or never closed
    assert _fix_latex("Let $k \\text{in} \\mathbb{Z}$ and $n \\text{in } \\mathbb{N}$.") == (
        "Let $k \\in \\mathbb{Z}$ and $n \\in \\mathbb{N}$.")
    assert _fix_latex("the sum over $i \\text{ in } S$") == "the sum over $i \\text{ in } S$"

    # Lean's remainder sign for every reader, and its product sign for those who do not know Lean.
    assert _fix_latex("$n \\% 3 = 0$ and $50\\%$") == "$n \\bmod 3 = 0$ and $50\\%$"
    assert _fix_latex("$a = 2 * m$ and $x^* y$", "undergraduate") == "$a = 2 \\cdot m$ and $x^* y$"
    assert _fix_latex("$a = 2 * m$", "lean_learner") == "$a = 2 * m$"


def test_rounding_division_and_root_may_not_be_written_as_the_ordinary_kind():
    from handmade import rounding_doc

    doc = rounding_doc()
    (thm,) = doc.theorems

    def found(text, line, reader="undergraduate"):
        return " ".join(p for _, p in problems(doc, thm, reader, [item(text, line)]))

    assert "natural-number square root" in found("We know that $\\sqrt{n} \\le n$.", 2)
    assert "natural-number square root" not in found("We know that $\\lfloor \\sqrt{n} \\rfloor \\le n$.", 2)
    assert "natural-number square root" not in found("The integer square root of $n$ is at most $n$.", 2)
    assert "rounds down" in found("We must show $3 \\cdot (n / 3) \\le n$.", 1)
    assert "rounds down" in found("We must show $3 \\cdot \\frac{n}{3} \\le n$.", 1)
    assert "rounds down" not in found("We must show $3 \\cdot \\lfloor n / 3 \\rfloor \\le n$.", 1)
    assert "rounds down" not in found("We must show $3 q \\le n$, where $q$ is $n / 3$ rounded down.", 1)
    assert "rounds down" not in found("This is routine arithmetic.", 3)  # the line quotes no such formula


def test_reader_learning_lean_is_shown_steps_as_they_are_written():
    doc = load()
    thm = doc.theorems[0]  # zero_add': 5 is `rw [← Nat.add_assoc, ih]`, 6 and 7 its two rules
    sh = sheet(thm, thm.root, doc.consts)
    assert [sh.lines[n - 1]["lean"] for n in (5, 6, 7)] == ["rw [← Nat.add_assoc, ih]", "← Nat.add_assoc", "ih"]

    def found(text, *lines, reader="lean_learner"):
        return " ".join(p for _, p in problems(doc, thm, reader, [item(text, *lines)]) if "No item" not in p)

    # A rule of the rewrite is a lemma or a fact, not a tactic.
    assert "calls `ih` a tactic" in found("The tactic `ih` turns the claim into $k + 1 = k + 1$.", 7)
    assert "calls `← Nat.add_assoc` a tactic" in found("The `← Nat.add_assoc` tactic regroups the sum.", 6)
    assert "a tactic" not in found("Rewriting with `ih` turns the claim into $k + 1 = k + 1$.", 7)
    # A step is quoted as it is written, or by the name of its tactic alone.
    assert "not how the step is written" in found("The tactic `rw [Nat.add_assoc, ih]` rewrites the claim.", 5)
    assert "`rw [← Nat.add_assoc, ih]`" in found("The tactic `rw []` rewrites the claim.", 5)
    assert found("The tactic `rw [← Nat.add_assoc, ih]` rewrites the claim.", 5) == ""
    assert found("The tactic `rw` rewrites the claim with two rules.", 5) == ""
    # Other readers see no step names at all; that is another rule's business.
    assert "not how the step" not in found("The tactic `rw []` rewrites the claim.", 5, reader="mathematician")


def test_step_that_goes_on_is_not_quoted_as_if_it_ended_there():
    from handmade import induction_doc
    from prooflens.explain import _whole_quotes

    doc = induction_doc()
    (thm,) = doc.theorems
    sh = sheet(thm, thm.root, doc.consts)
    assert sh.lines[1]["lean"] == "induction h with …"
    assert _whole_quotes("The tactic `induction h with` splits the claim.", sh, [2]) == (
        "The tactic `induction h with …` splits the claim.")
    assert _whole_quotes("The tactic `induction h with …` splits the claim.", sh, [2]).count("…") == 1
    # A tactic's name misspelt before the step's own text is given back the name the step has.
    assert _whole_quotes("The tactic `inducton h with …` splits the claim.", sh, [2]) == (
        "The tactic `induction h with …` splits the claim.")
    assert _whole_quotes("The fact `this h with …` is used.", sh, [2]) == "The fact `this h with …` is used."


def test_what_the_lines_prove_may_not_be_told_as_what_something_reduces_to():
    doc = load()
    swap = doc.theorems[1]  # and_swap: 3 `constructor` splits the claim, 4 `exact h.2` closes `q`
    add = doc.theorems[0]  # zero_add': 5 is a `rw` block proving its claim, 6 to 8 the steps inside it

    def found(thm, text, *lines):
        return " ".join(p for _, p in problems(doc, thm, "mathematician", [item(text, *lines)])
                        if "No item" not in p)

    # A line that closes a goal reduces nothing to anything.
    assert "None of these lines puts a new claim" in found(swap, "It suffices to prove $q$.", 4)
    assert found(swap, "It suffices to prove $q$ and $p$ separately.", 3) == ""
    # A block's own claim is what it proves, even though the steps inside it do reduce it.
    # (Formulas are compared by their letters and digits, so line 6, which only moves brackets, is left out.)
    own = found(add, "It suffices to prove $0 + (k + 1) = k + 1$, by the fact for $k$.", 5, 7)
    assert "That is the claim these lines prove" in own
    assert found(add, "By the fact for $k$, the claim reduces to $k + 1 = k + 1$.", 5, 7) == ""


def test_step_quoted_under_another_tactics_name_is_reported():
    doc = load()
    thm = doc.theorems[0]
    wrong = [p for _, p in problems(doc, thm, "lean_learner", [
        item("The tactic `rww [← Nat.add_assoc, ih]` rewrites the claim.", 5)]) if "No item" not in p]
    assert len(wrong) == 1 and "is written with `rw`, not `rww`" in wrong[0]


def test_changed_fact_may_not_be_told_as_a_changed_claim_nor_a_number_given_another_kind():
    from handmade import stale_fact_doc

    doc = stale_fact_doc()  # line 2: `rw [h] at hnm` changes the fact hnm; the claim is unchanged
    (thm,) = doc.theorems

    def found(text, line=2, reader="lean_learner"):
        return " ".join(p for _, p in problems(doc, thm, reader, [item(text, line)]) if "No item" not in p)

    assert "the claim is unchanged" in found("Rewriting with `h` simplifies the claim to $m! < m!$.")
    assert "the claim is unchanged" in found("After this the goal becomes $m! < m!$.")
    assert found("Rewriting with `h` changes the fact `hnm` to $m! < m!$; the claim stays $n = m$.") == ""
    # Line 1 gives `n m : Nat`.
    assert "keep that kind of number" in found("Given $n : \\mathbb{R}$ and $m \\in \\mathbb{N}$, we show $n = m$.", 1)
    assert "keep that kind of number" not in found("Given $n, m \\in \\mathbb{N}$ we show $n = m$.", 1)


def test_power_of_a_function_is_not_shown_as_the_function_of_a_power():
    from handmade import cosine_doc

    doc = cosine_doc()  # line 1: the goal `cos x ^ 2 = 1 / 2 + cos (2 * x) / 2`; line 2: rw [cos_sq]
    (thm,) = doc.theorems
    sh = sheet(thm, thm.root, doc.consts)
    # Lean's `cos x ^ 2` is (cos x)^2. Copied into LaTeX it would display as cos(x^2).
    copied = {"title": "Cosine", "items": [
        item("We must prove $\\cos x^2 = \\frac{1}{2} + \\frac{\\cos(2x)}{2}$.", 1),
        item("This is a known identity for $\\cos x^{2}$.", 2)]}
    answer, findings = explain_subproof(ScriptedModel([copied, OK, OK]), thm, thm.root, "undergraduate", doc.consts)
    assert [it["text"] for it in answer["items"]] == [
        "We must prove $\\cos^2 x = \\frac{1}{2} + \\frac{\\cos(2x)}{2}$.",
        "This is a known identity for $\\cos^{2} x$."] and findings == []

    def fixed(text, sheet_=sh):
        return _function_powers(text, sheet_)

    assert fixed("$\\cos(2x)^2$ and $\\cos \\theta^2$") == "$\\cos^2 (2x)$ and $\\cos^2 \\theta$"
    assert fixed("$\\cos x^{-1}$") == "$(\\cos x)^{-1}$"  # not the inverse function
    assert fixed("$\\cos x^n$") == "$(\\cos x)^n$"
    # Already right, quoted Lean code, and a function the part does not raise to a power: left alone.
    for text in ("$\\cos^2 x$", "$(\\cos x)^2$", "`cos x ^ 2`", "$\\sin y^2$", "$\\cos(2x) / 2$"):
        assert fixed(text) == text

    # With the cosine of a power also in the part, code cannot tell which is meant: a rule asks.
    both = cosine_doc(also_of_a_power=True)
    (thm,) = both.theorems
    assert fixed("$\\cos x^2$", sheet(thm, thm.root, both.consts)) == "$\\cos x^2$"
    found = " ".join(p for _, p in problems(both, thm, "undergraduate", [item("We prove a fact about $\\cos x^2$.", 1, 2)]))
    assert "with brackets" in found
    assert "with brackets" not in " ".join(
        p for _, p in problems(both, thm, "undergraduate", [item("We prove a fact about $(\\cos x)^2$.", 1, 2)]))


def test_saved_reading_is_given_the_goal_lines_it_lacks_without_a_model():
    doc, thm = and_swap()
    partial = {"title": "Swap", "items": [item("Assume $p \\land q$.", 2), item("Split it.", 3)]}
    answer, findings = explain_subproof(ScriptedModel([partial, partial, OK, OK]), thm, thm.root,
                                        "mathematician", doc.consts)
    # As an earlier version saved it: without the goal line, findings numbered accordingly.
    old = {"subproofs": {"t1": {"title": "Swap", "mathematician": answer["items"][1:]}},
           "findings": [dict(f, item=f["item"] - 1, subproof="t1", audience="mathematician") for f in findings]}
    assert [f["item"] for f in old["findings"]] == [3, 4]

    new = brought_up_to_date(json.loads(json.dumps(old)), thm, doc.consts)

    items = new["subproofs"]["t1"]["mathematician"]
    assert items == answer["items"] and items[0]["text"].startswith("Given `p q : Prop`. To prove:")
    assert [f["item"] for f in new["findings"]] == [4, 5]  # they still point at the same lines
    assert brought_up_to_date(json.loads(json.dumps(new)), thm, doc.consts) == new  # nothing more to do
