"""Checks the model-independent audit and the explain loop, using a scripted fake model."""
import json
from pathlib import Path

from dataclasses import replace

from prooflens.explain import (_fix_latex, _function_powers, _left_to_the_model, _said_by_rule, _settled,
                               brought_up_to_date, explain_document,
                               explain_subproof, missing_parts, rule_findings, sentence_problems, sheet,
                               valid_cached)
from prooflens.model import build_document

ROOT = Path(__file__).resolve().parent.parent


def load(stem="Basics"):
    trace = json.loads((ROOT / f"tests/fixtures/{stem}.trace.json").read_text(encoding="utf-8"))
    return build_document(trace, (ROOT / f"examples/{stem}.lean").read_text(encoding="utf-8"))


def item(text, *lines):
    return {"lines": list(lines), "text": text}


# What fixed code says for line 1 of `and_swap`, whatever the model wrote for it.
OPENING = {"text": "What is given: $p$ and $q$ are statements. To prove: $p \\land q \\to q \\land p$.",
           "steps": ["t1"], "lines": [0], "fixed": True}
FOR_A_LEARNER_OF_LEAN = {**OPENING, "text": "Given `p q : Prop`. The goal is `p ∧ q → q ∧ p`."}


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


def but_for_formulas(found):
    """What is found apart from formulas that the proof does not have: the sentences of some tests are made up."""
    return [p for p in found if "does not occur in this part of the proof" not in p[1]]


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
    found = problems(doc, thm, "lean_learner", [item("Assume $p \\land q$.", 2)])
    assert len(found) == 1 and found[0][0] == 0
    assert "line 3 [step: constructor]" in found[0][1] and "line 5 [step: exact h.1]" in found[0][1]
    assert "line 1" not in found[0][1]  # restating the goal is optional
    # What a step assumes, brings in or splits is said by fixed code to those who do not know Lean: it need not be restated.
    ((_, missed),) = problems(doc, thm, "mathematician", [item("It is part of the assumption.", 4)])
    assert "line 5 [step: exact h.1]" in missed and "line 2" not in missed and "line 3" not in missed
    assert problems(doc, thm, "mathematician", [item("Both are parts of the assumption.", 4, 5)]) == []
    assert "line 2 [step: intro h]" in problems(doc, thm, "lean_learner", [item("Use `h`.", 4, 5)])[-1][1]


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
    assert but_for_formulas(problems(doc, thm, "mathematician", [item("Assume $h_1 : p \\land q$.", 2), *rest])) == []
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
    assert but_for_formulas(problems(doc, thm, "mathematician", items)) == []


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
    # A set written as a formula, but not between dollar signs, would show with its backslashes.
    assert _fix_latex(r"The point is in the convex hull of \{p, q, a_{z} \cdot x\}, as $\{p\} \subseteq \{p, q\}$ and `{a} = s` show.") == \
        r"The point is in the convex hull of $\{p, q, a_{z} \cdot x\}$, as $\{p\} \subseteq \{p, q\}$ and `{a} = s` show."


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
    assert [(p[0], "automation" in p[1]) for p in but_for_formulas(problems(doc, thm, "lean_learner", invented))] == [(2, True)]
    honest = [frame, item("The base case $|ys| = 0 + |ys|$ follows by routine simplification.", 3), rest]
    assert but_for_formulas(problems(doc, thm, "lean_learner", honest)) == []
    # A step whose resulting claim Lean does record may be described as a reduction.
    case = thm.nodes()["t4.1.2"]  # line 2: simp only [...], line 3: omega
    recorded = [item("The claim reduces to $a + b + 1 = a + 1 + b$.", 2), item("That is arithmetic.", 3)]
    assert but_for_formulas(problems(doc, thm, "lean_learner", recorded, sub=case)) == []


def test_unknown_latex_commands_are_reported():
    doc, thm = and_swap()
    lines = (2, 3, 4, 5)
    fine = [item("Let $x \\in \\mathbb{R}$ with $\\lvert x \\rvert \\le \\frac{a}{b}$ and $g \\circ f$.", *lines)]
    assert but_for_formulas(problems(doc, thm, "lean_learner", fine)) == []
    (found,) = but_for_formulas(problems(doc, thm, "lean_learner", [item("Let $x, y \\rin \\alpha$.", *lines)]))
    assert found[0] == 1 and "\\rin" in found[1] and "\\alpha" not in found[1]


def test_lean_notation_inside_maths_is_reported_but_text_labels_are_fine():
    doc, thm = and_swap()
    lines = (2, 3, 4, 5)
    fine = [item("So $\\text{length}(xs) + a = |xs| + a$ and $f(x).$", *lines)]
    assert but_for_formulas(problems(doc, thm, "mathematician", fine)) == []
    (found,) = but_for_formulas(problems(doc, thm, "undergraduate", [item("So $(x :: xs ++ ys).length = n$.", *lines)]))
    for spelling in ("::", "++", ").length"):
        assert spelling in found[1]
    assert but_for_formulas(problems(doc, thm, "lean_learner", [item("So $(x :: xs).length = n$.", *lines)])) == []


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

    def answer(payload, timeout=900):
        sent.append(dict(payload["options"]))
        return replies[len(sent) - 1]

    backend._answer = answer
    assert backend.complete("system", "trace", [{"role": "user", "content": "q"}], {}) == {"ok": 1}
    first, second = sent
    # Nothing is left to chance at first, and a runaway answer is capped.
    assert first["temperature"] == 0 and first["num_predict"] < first["num_ctx"]
    # The same request would fail the same way, so the second one differs.
    assert second["temperature"] > 0 and second["seed"] and second["repeat_penalty"] > 1
    assert second["num_ctx"] == 2 * first["num_ctx"]

    # Where the longer answer fits the window as it is, the window stays: a change of it
    # has the model loaded anew. Where the question itself is long, it grows.
    for asked, times in ((1000, 1), (first["num_ctx"] - 4000, 2)):
        sent.clear()
        replies[0]["prompt_eval_count"] = asked
        assert backend.complete("system", "trace", [{"role": "user", "content": "q"}], {}) == {"ok": 1}
        assert sent[1]["num_predict"] == 2 * sent[0]["num_predict"]
        assert sent[1]["num_ctx"] == times * first["num_ctx"]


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
    model = ScriptedModel([bad, good, OK, doubt("vague"), rewritten, OK])

    answer, findings = explain_subproof(model, thm, thm.root, "lean_learner", doc.consts)

    # The model's own sentence about the goal is not even checked: fixed code says what is to be proved.
    write, repair, review1, review2, rewrite, review3 = model.requests
    assert "1. Given `p q : Prop`" in model.contexts[0]  # the writer is shown the whole part
    assert "No item restates line 3 [step: constructor]" in repair[-1]["content"]  # after the rules
    # The reviewer is shown one sentence and the lines it claims to restate, nothing else.
    assert model.contexts[2] == "" and "THE SENTENCE:\nAssume $p \\land q$." in review1[0]["content"]
    assert "  line 2: [step: intro h] Adds the known fact" in review1[0]["content"]
    assert "line 3" not in review1[0]["content"] and "  line 3: [step: constructor]" in review2[0]["content"]
    assert "The problem: vague" in rewrite[0]["content"] and "Prove each half from it." in rewrite[0]["content"]
    assert "It suffices to prove $q$ and $p$" in review3[0]["content"]
    assert findings == []
    # Stored for the page: the steps to highlight and the Exact lines (from 0) each sentence restates.
    assert answer == {"title": "", "items": [  # no title is taken from the model (see test_titles)
        FOR_A_LEARNER_OF_LEAN,
        {"text": "Assume $p \\land q$.", "steps": ["t1.1"], "lines": [1]},
        {"text": rewritten["text"], "steps": ["t1.2", "t1.3", "t1.4"], "lines": [2, 3, 4]},
    ]}


def test_sentence_that_fails_twice_is_replaced_by_the_exact_lines():
    doc, thm = and_swap()
    good = {"title": "Swap", "items": [item("Assume $p \\land q$.", 2),
                                       item("Prove each half from it.", 3, 4, 5)]}
    model = ScriptedModel([good, OK, doubt("vague"), {"text": "Both halves hold."}, doubt("still vague")])

    answer, findings = explain_subproof(model, thm, thm.root, "lean_learner", doc.consts)

    goal, first, *rest = answer["items"]
    assert goal == FOR_A_LEARNER_OF_LEAN  # the goal of the part, which this writer left out; that is no finding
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

    assert [it.get("exact", False) for it in answer["items"]] == [False, False, False, True, True]
    assert answer["items"][0] == OPENING  # a step left out is reported; the goal line never is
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

    # No answer at all for the part: every step is shown exactly, and the page says why.
    answer, findings = explain_subproof(Failing([cut_off]), thm, thm.root, "lean_learner", doc.consts)
    assert answer["items"][0] == FOR_A_LEARNER_OF_LEAN
    assert [it.get("exact") for it in answer["items"][1:]] == [True] * 4 and len(findings) == 4
    assert all("no usable answer" in f["problem"] and "cut off" in f["problem"] for f in findings)

    # A check that cannot be made counts as a failed check; a rewrite that fails changes nothing.
    good = {"title": "Swap", "items": [item("Assume $p \\land q$.", 2),
                                       item("Prove each half from it.", 3, 4, 5)]}
    answer, findings = explain_subproof(Failing([good, cut_off, cut_off, OK]), thm, thm.root,
                                        "lean_learner", doc.consts)
    assert [it.get("exact", False) for it in answer["items"]] == [False, True, False]  # goal, line 2, the rest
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

    answer, findings = explain_subproof(model, thm, thm.root, "lean_learner", doc.consts)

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
    for formula in ("$n! < k.succ!$", "$n! < k'.succ!$", "$n.\\text{descFactorial}(k) \\le n^k$", "$h.1$",
                    "$\\forall \\{n m \\in \\mathbb{N}\\}, n < m$"):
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
    answer, findings = explain_subproof(ScriptedModel([copied, OK]), thm, thm.root, "undergraduate", doc.consts)
    assert [it["text"] for it in answer["items"]] == [
        "What is given: $x \\in \\mathbb{R}$. To prove: $\\operatorname{cos}(x)^{2} = "
        "\\frac{1}{2} + \\frac{\\operatorname{cos}(2 \\cdot x)}{2}$.",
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
    assert items == answer["items"] and items[0] == OPENING
    assert [f["item"] for f in new["findings"]] == [4, 5]  # they still point at the same lines
    assert brought_up_to_date(json.loads(json.dumps(new)), thm, doc.consts) == new  # nothing more to do


def test_reviewer_is_shown_what_is_known_where_the_lines_start():
    from prooflens.explain import review_sentence
    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)
    # A sentence may say where its step happens ("in the case ...", "it remains to prove q"). The
    # line of the step alone does not show that; Lean's goal at that point does.
    model = ScriptedModel([OK, doubt("no"), OK])
    assert review_sentence(model, sh, item("The first half, $q$, is part of the assumption.", 4)) == ""
    shown = model.requests[0][0]["content"]
    assert ("WHAT IS KNOWN WHERE THESE LINES START (from Lean's record):\n"
            "  The goal Lean labels `left`. Given `p q : Prop`, `h : p ∧ q`. To prove: `q`.") in shown
    assert "FOR CONTEXT ONLY" not in shown
    assert review_sentence(model, sh, item("So $p$ holds.", 3)) == "no"
    assert "Given `p q : Prop`, `h : p ∧ q`. To prove: `q ∧ p`." in model.requests[1][0]["content"]
    # A sentence for the line that states the goal has nothing before it.
    review_sentence(model, sh, item("We prove that $p \\land q$ implies $q \\land p$.", 1))
    assert "WHAT IS KNOWN" not in model.requests[2][0]["content"]


def test_lean_notation_that_has_an_exact_ordinary_form_is_put_in_it_for_other_readers():
    def fixed(text):
        once = _fix_latex(text, "mathematician", casts=True)
        assert _fix_latex(once, "undergraduate", casts=True) == once  # twice changes nothing
        assert "\\in \\mathbb" not in _fix_latex(text, "lean_learner") or "\\in \\mathbb" in text
        return once

    # What a variable ranges over, as membership; but not the colon of a map.
    assert fixed("Let $n : \\mathbb{N}$ and $a, b \\text{ : } \\mathbb{Z}$.") == (
        "Let $n \\in \\mathbb{N}$ and $a, b \\in \\mathbb{Z}$.")
    assert fixed("$\\forall (n : \\mathbb{N}), n \\le n$") == "$\\forall n \\in \\mathbb{N}, n \\le n$"
    assert fixed("$f : \\mathbb{N} \\to \\mathbb{N}$") == "$f : \\mathbb{N} \\to \\mathbb{N}$"
    # A number read as a rational or real one is that number; a natural number stays marked.
    assert fixed("$(2 : \\mathbb{Q}) / (n : \\mathbb{R})$") == "$2 / n$"
    assert fixed("$(n : \\mathbb{N}) + 1$") == "$(n : \\mathbb{N}) + 1$"
    # Lean's range n is 0, ..., n - 1.
    assert fixed("$\\sum_{i \\text{ in } \\text{range}(n)} (2i + 1) = n^2$") == "$\\sum_{i < n} (2i + 1) = n^2$"
    assert fixed("$\\prod_{i \\in \\operatorname{range} (k + 1)} f(i)$") == "$\\prod_{i < k + 1} f(i)$"
    assert fixed("$\\sum_{x \\in s} f(x)$") == "$\\sum_{x \\in s} f(x)$"
    assert fixed("$a_{i \\in \\text{range } n \\cup t}$") == "$a_{i \\in \\text{range } n \\cup t}$"
    # The arrow of a cast goes, except where what it is applied to rounds or truncates first.
    assert fixed("$2 / (\\uparrow k \\cdot (\\uparrow k + 1)) + \\uparrow(n + 1)$") == "$2 / (k \\cdot (k + 1)) + (n + 1)$"
    assert fixed("$\\uparrow(a / b) + \\uparrow(n - 1)$") == "$\\uparrow(a / b) + \\uparrow(n - 1)$"
    # ... and in a part where a division or subtraction rounds, every arrow stays: there the
    # arrows are what tells an exact quotient from a rounded one.
    assert _fix_latex("$\\uparrow n / \\uparrow d$", "mathematician") == "$\\uparrow n / \\uparrow d$"
    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)
    assert _settled("$\\uparrow n + 1$", sh, [2], "mathematician") == "$n + 1$"
    rounding = replace(sh, shown=["Given `n d : ℕ`. To prove: `n / d ≤ n`."],
                       sub=replace(sh.sub, traps={"n / d ≤ n": {"natDiv"}}))
    assert _settled("$\\uparrow n + 1$", rounding, [1], "mathematician") == "$\\uparrow n + 1$"
    # The reader learning Lean is shown Lean's own notation.
    assert _fix_latex("$\\uparrow n$ with $n : \\mathbb{N}$", "lean_learner") == "$\\uparrow n$ with $n : \\mathbb{N}$"


def test_two_slips_a_looser_review_let_through_are_caught_by_rule():
    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)

    def found(text, sheet_=sh):
        return " ".join(f["problem"] for f in rule_findings(sheet_, "mathematician", [item(text, 2, 3, 4, 5)]))

    # Lean's `a ^ b.gcd c - 1`, carried over with the name between its arguments: the "- 1"
    # then ends up in the exponent.
    slip = "It suffices to prove $a^{b \\text{gcd } c - 1} = 1$ and $q$."
    dotted = replace(sh, text=sh.text + " To prove: `a ^ b.gcd c - 1 = 1`.")
    assert "a name written between the two things it is applied to (gcd)" in found(slip, dotted)
    assert "written between" not in found(slip)  # only a name the lines have as `x.name`
    for fine in ("It suffices to prove $a^{\\gcd(b, c)} - 1 = 1$.", "$x = 1 \\text{ if } n = 0$, and $q \\text{ and } p$",
                 "$2 \\operatorname{descFactorial}(n, k) \\le n$", "$i \\in \\text{Fin } n$ and $a \\text{ divides } b$"):
        assert "written between" not in found(fine, dotted)
    # An algebraic structure the theorem does not assume.
    monoid = replace(sh, text="Given `R : Type`, `inst' : AddCommMonoidWithOne R`. To prove: `trace 1 = 1`.")
    assert "Nothing in this part is given as a ring: the lines have `AddCommMonoidWithOne`" in found(
        "Let $R$ be a ring; it suffices to prove $q$ and $p$.", monoid)
    assert "given as a" not in found("Let $R$ be an additive monoid with one; it suffices to prove $q$.", monoid)
    ring = replace(sh, text="Given `R : Type`, `inst' : CommRing R`.")
    assert "given as a" not in found("Let $R$ be a commutative ring; it suffices to prove $q$.", ring)
    assert "given as a field" in found("Let $R$ be a field; it suffices to prove $q$.", ring)


def test_a_cast_told_as_a_rounding_and_a_backslash_too_many():
    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)

    def found(text):
        return " ".join(f["problem"] for f in rule_findings(sh, "lean_learner", [item(text, 2, 3, 4, 5)]))

    # `↑x * s`, written with floor brackets: nothing is rounded there.
    assert "a rounding down, $\\lfloor x \\rfloor$, where nothing is divided" in found(
        "The goal becomes $\\lfloor x \\rfloor s = q$.")
    assert "rounding down" not in found("The goal becomes $\\lfloor b / a \\rfloor = q$.")
    # A goal labelled `succ` told as a case of some variable: the lines do not say which one.
    assert "It says that $n$ is a successor" in found("In the case where $n$ is a successor, it suffices to prove $q$.")
    assert "is a successor" not in found("In the successor case it suffices to prove $q$.")
    # Slips of form that auditors found in sentences which had passed every check.
    assert "an arrow under a sum" in found("It suffices to prove $\\sum_{i \\to s} q \\le p$.")
    assert "an arrow under a sum" not in found("It suffices to prove $\\sum_{i \\in s} q \\le p$, as $n \\to \\infty$.")
    assert "\\text with no braces" in found("It follows that $p \\text moste q$.")
    assert "do not match" in found("Let $p \\text{ be a proposition. We show $q$.")
    assert "do not match" not in found("Let $p$ be a proposition with $\\{p\\} = \\text{set}$.")
    assert "\"round\" for a division" in found("The goal becomes $p - \\text{round}(b/a) q$.")
    assert _fix_latex("$p \\text{\\land } q$ and $a, b : \\alpha$", "mathematician") == "$p \\land q$ and $a, b \\in \\alpha$"
    assert _fix_latex("$f : \\alpha \\to \\beta$", "mathematician") == "$f : \\alpha \\to \\beta$"
    # Three backslashes where one was meant: LaTeX would read a line break and the letters "in".
    assert _fix_latex("Given $a \\\\\\in \\alpha$ and $b \\\\\\\\text{ in } \\alpha$.") == (
        "Given $a \\in \\alpha$ and $b \\text{ in } \\alpha$.")


def test_the_sheet_says_which_step_made_a_labelled_goal_and_from_what():
    doc = load()
    thm = doc.theorems[0]  # zero_add': induction n with | zero => rfl | succ k ih => rw [...]
    sh = sheet(thm, thm.root, doc.consts)
    note = "`zero`, `succ`: goals made by the step `induction n with`, acting on the goal `0 + n = n`."
    assert "WHERE THE LABELLED GOALS COME FROM (from Lean's record):\n  " + note in sh.text
    # The reviewer of one sentence is given the note for the goals of its lines, and only then.
    assert sh.origins([3]) == [note] and sh.origins([7]) == [note]  # a later step on the goal `succ`
    assert sh.origins([1]) == []  # the theorem's own goal has no label
    from prooflens.explain import review_sentence
    model = ScriptedModel([OK])
    assert review_sentence(model, sh, item("In the base case $n = 0$ the claim $0 + 0 = 0$ holds.", 3)) == ""
    assert "WHERE THE LABELLED GOALS COME FROM (from Lean's record):\n  " + note in model.requests[0][0]["content"]

    # "n is a successor" is a guess where the splitting step names no variable, and none
    # where it names that one.
    def found(sh, text, *lines):
        return " ".join(f["problem"] for f in rule_findings(sh, "mathematician", [item(text, *lines)]))
    assert "is a successor" not in found(sh, "In the case where $n$ is a successor, it suffices to prove the claim.", 4)
    assert "It says that $m$ is a successor" in found(sh, "In the case where $m$ is a successor, it suffices.", 4)

    # A part set out separately no longer has the splitting step among its lines: the note has it.
    doc = load("MathlibBasics")
    thm = next(t for t in doc.theorems if t.name == "sum_odd")
    part = [s for s in thm.subproofs() if s is not thm.root][0]
    inner = sheet(thm, part, doc.consts)
    assert "induction n with" not in "\n".join(inner.shown)
    assert ("`succ`: a goal made by the step `induction n with`, acting on the goal "
            "`∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2`.") in inner.text

    # A proof with no labelled goal has no such note.
    doc = load()
    plain = next(t for t in doc.theorems if t.name == "le_add_right'")
    assert "WHERE THE LABELLED GOALS" not in sheet(plain, plain.root, doc.consts).text


def test_four_things_an_audit_found_wrong_are_caught_by_rule_and_one_sign_is_put_right():
    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)

    def found(text, sheet_=sh, *lines):
        return " ".join(f["problem"] for f in rule_findings(sheet_, "mathematician", [item(text, *(lines or (4,)))]))

    # A fact the step only names, told as a new fact. Line 2 (`intro h`) does add one.
    added = "This closes the first part, while the fact $p \\land q$ is added to the known facts."
    assert "These lines add none" in found(added)
    assert "These lines add none" not in found("The hypothesis $p \\land q$ is added to the known facts.", sh, 2)
    # `induction k generalizing n`: "for a fixed n" says the opposite.
    general = replace(sh, text=sh.text + "\n3. [step: induction k generalizing n with] This block proves it.")
    told = found("We proceed by induction on $k$ for a fixed $n$.", general)
    assert "The induction here generalizes $n$: at each stage" in told
    assert "calls a variable fixed" not in found("We proceed by induction on $k$, for all $n$ at once.", general)
    assert "calls a variable fixed" not in found("We proceed by induction on $k$ for a fixed $n$.")
    # `IsCoprime a b` is not `gcd(a, b) = 1` where the lines have no gcd.
    coprime = replace(sh, text="Given `R : Type`, `h : IsCoprime (s i) x`. To prove: `IsCoprime (∏ i ∈ t, s i) x`.")
    assert "for `IsCoprime a b`" in found("Given $\\gcd(s(i), x) = 1$, it remains to prove $q$.", coprime)
    assert "IsCoprime a b" not in found("Given that $s(i)$ and $x$ are coprime, it remains to prove $q$.", coprime)
    with_gcd = replace(coprime, text=coprime.text + " `Nat.gcd a b = 1`")
    assert "IsCoprime a b" not in found("Given $\\gcd(s(i), x) = 1$, it remains to prove $q$.", with_gcd)
    # Lean's join `⊔` comes back as the sign of a disjoint union: put right, where the lines have a join.
    join = replace(sh, text=sh.text + " To prove: `a ⊔ b = b ⊔ a`.")
    assert _settled("Then $a \\uplus b = b \\uplus a$.", join, [2], "mathematician") == "Then $a \\sqcup b = b \\sqcup a$."
    assert "\\uplus" in _settled("Then $a \\uplus b$.", sh, [2], "mathematician")

    # A changed fact told as the claim being replaced.
    from handmade import stale_fact_doc

    doc = stale_fact_doc()  # line 2: `rw [h] at hnm` changes the fact hnm; the claim is unchanged
    (thm,) = doc.theorems
    told = " ".join(p for _, p in problems(doc, thm, "undergraduate",
                                           [item("The claim $n = m$ is replaced by $m! < m!$.", 2)]))
    assert "the claim is unchanged" in told


def test_a_long_proof_gets_an_overview_and_a_sentence_in_doubt_is_left_out_of_it():
    from prooflens.explain import OVERVIEW, explain_overview, explain_theorem, missing_parts, parts_of, wants_overview

    doc = load("MathlibBasics")
    thm = next(t for t in doc.theorems if t.name == "sq_nonneg_cases")
    short = load().theorems[1]  # and_swap, four steps: an overview would only say it twice
    assert wants_overview(thm) and not wants_overview(short)
    assert parts_of(thm)[0] == OVERVIEW and OVERVIEW not in parts_of(short)
    # It is written first, before the parts, for the reader asked for.
    assert missing_parts(None, thm, ["undergraduate"])[0] == (OVERVIEW, "undergraduate")

    cases = item("The proof treats two cases, $0 \\le x$ and $x < 0$.", 2)
    each = item("Each case is proved on its own.", 3, 4)
    invented = item("The second case uses that a product of two negatives is positive.", 4)
    again = {"text": "The second case rests on the sign of a product."}
    # Draft; the reviews: fine, fine, in doubt; one rewrite of the third; in doubt again.
    model = ScriptedModel([{"items": [cases, each, invented]}, OK, OK, doubt("not in the lines"), again,
                           doubt("still not in the lines")])
    kept, dropped = explain_overview(model, thm, "mathematician", doc.consts)
    assert [k["text"] for k in kept] == [cases["text"], each["text"]] and dropped == 1
    assert kept[1] == {"text": each["text"], "steps": ["t6.2", "t6.3"], "lines": [2, 3]}
    assert "THE SENTENCE:\nThe second case rests on the sign of a product." in model.requests[-1][0]["content"]
    assert "two to four sentences" in model.requests[0][0]["content"] and model.answers == []

    # Saved with the proof's other readings, under its own hash; a reading saved before
    # overviews existed gets one without anything else being written again.
    entry = {"subproofs": {s.id: {"title": "t", "mathematician": []} for s in thm.subproofs()}, "findings": []}
    assert missing_parts(entry, thm, ["mathematician"]) == [(OVERVIEW, "mathematician")]
    model = ScriptedModel([{"items": [cases]}, OK])
    explain_theorem(model, thm, doc.consts, report=lambda e: None, audiences=["mathematician"], entry=entry)
    assert entry["overview"]["mathematician"][0]["text"] == cases["text"]
    assert entry["overview"]["dropped"] == {"mathematician": 0} and entry["overview"]["hash"]
    assert missing_parts(entry, thm, ["mathematician"]) == []
    # Written under other instructions (another hash), it is dropped, to be written anew.
    entry.update(key="scripted")  # what explain_document records: the hash is of the backend too
    assert "overview" in brought_up_to_date(dict(entry, overview=dict(entry["overview"])), thm, doc.consts)
    stale = dict(entry, overview=dict(entry["overview"], hash="old"))
    assert "overview" not in brought_up_to_date(stale, thm, doc.consts)


def test_summaries_can_have_a_writer_of_their_own_and_nothing_is_paid_for_twice(tmp_path):
    from prooflens.backends import BackendError

    doc = load("MathlibBasics")
    thm = next(t for t in doc.theorems if t.name == "sq_nonneg_cases")
    cases = item("The proof treats two cases, $0 \\le x$ and $x < 0$.", 2)

    class Steps:
        """The local model: a sentence for every line."""
        name, cache_key = "local", "local"

        def __init__(self, key="local"):
            self.name = self.cache_key = key
            self.overviews = 0

        def prepare(self):
            pass

        def complete(self, system, context, turns, schema):
            if "verdict" in json.dumps(schema):
                return OK
            if "two to four sentences" in turns[0]["content"]:
                self.overviews += 1
                return {"items": [cases]}
            return {"title": "t", "items": []}

    class Paid(ScriptedModel):
        name, cache_key = "claude-opus-5-5 (Claude API)", "claude/x"

    class Unreachable(Paid):
        def complete(self, *args):
            raise BackendError("no key was found.")

    out = tmp_path / "e.json"
    ask = dict(only=thm.name, report=lambda e: None, audiences=["mathematician"])

    # Out of reach: the steps are written all the same, and the summary is still to be written.
    steps = Steps()
    entry = explain_document(doc, out, steps, summaries=Unreachable([]), **ask)["theorems"][thm.id]
    assert all("mathematician" in p for p in entry["subproofs"].values()) and entry["subproofs"]
    assert entry["overview"]["failed"] == {"mathematician": "no key was found."} and steps.overviews == 0
    assert missing_parts(entry, thm, ["mathematician"]) == [("overview", "mathematician")]
    assert valid_cached(doc, out)["theorems"][thm.id]["overview"]["failed"]  # and the page can say why

    # Written by the paid model, and checked by it.
    # The model of the steps has nothing to do then, and need not even be there.
    paid = Paid([{"items": [cases]}, OK])
    steps.prepare = lambda: 1 / 0
    entry = explain_document(doc, out, steps, summaries=paid, **ask)["theorems"][thm.id]
    assert paid.answers == [] and steps.overviews == 0
    assert entry["overview"]["by"]["mathematician"]["name"] == paid.name and not entry["overview"]["failed"]
    assert missing_parts(entry, thm, ["mathematician"]) == []

    # It holds without the option, and when another local model writes the steps anew.
    for again in (Steps(), Steps("another")):
        entry = explain_document(doc, out, again, **ask)["theorems"][thm.id]
        assert entry["overview"]["mathematician"][0]["text"] == cases["text"] and again.overviews == 0
        assert entry["overview"]["by"]["mathematician"]["name"] == paid.name
        assert "by" in valid_cached(doc, out)["theorems"][thm.id]["overview"]

    # A second reader's by the local model stands beside it, each under its own hash.
    other = Steps("another")
    entry = explain_document(doc, out, other, **dict(ask, audiences=["undergraduate"]))["theorems"][thm.id]
    assert other.overviews == 1 and set(entry["overview"]["by"]) == {"mathematician"}
    over = valid_cached(doc, out)["theorems"][thm.id]["overview"]
    assert over["mathematician"] and over["undergraduate"]

    # A summary that is there is not replaced because the option is on, only when asked for.
    entry = explain_document(doc, out, other, summaries=Paid([]), **dict(ask, audiences=["undergraduate"]))
    entry = explain_document(doc, out, other, force=True, **ask)["theorems"][thm.id]
    assert other.overviews == 2 and "mathematician" not in entry["overview"]["by"]

    # Written under other instructions, it goes.
    saved = json.loads(out.read_text(encoding="utf-8"))
    saved["theorems"][thm.id]["overview"]["by"] = {"mathematician": {"key": "claude/x", "name": "n", "hash": "old"}}
    out.write_text(json.dumps(saved), encoding="utf-8")
    over = valid_cached(doc, out)["theorems"][thm.id]["overview"]
    assert "mathematician" not in over and over["undergraduate"]


def test_sides_of_two_divisibilities_may_not_be_put_together():
    from prooflens.explain import _mixed_division

    doc, thm = and_swap()
    sh = replace(sheet(thm, thm.root, doc.consts), text=(
        "the goal labelled inl: adds `h1 : a * b + c * d ∣ a * c + b * d`; "
        "the goal labelled inr: adds `h2 : a * c + b * d ∣ a * d + b * c`; `n ^ (k + 1) = n ^ k * n`"))
    wrong = "$a \\cdot b + c \\cdot d \\mid a \\cdot d + b \\cdot c$"
    assert _mixed_division(sh, f"The second case is {wrong}.")
    assert _mixed_division(sh, "There $a * b + c * d$ divides $a * d + b * c$.")  # the same in words
    for right in ("$ab + cd \\mid ac + bd$", "$a * c + b * d$ divides $a * d + b * c$",
                  "$a \\cdot b + c \\cdot d = a \\cdot d + b \\cdot c$",  # another relation: not this rule's business
                  "$7 \\mid ac + bd$"):  # a side that stands in no such fact here
        assert _mixed_division(sh, right) == "", right


def test_words_a_model_guesses_at_are_explained_where_they_occur_and_only_there():
    from prooflens.explain import _terms_used

    assert [t.split()[0] for t in _terms_used("`MonovaryOn x y s`, `hx : AntitoneOn x s`")] == ["`Monovary", "`Antitone"]
    assert "SAME" in _terms_used("Monovary f g")[0] and "OPPOSITE" in _terms_used("AntivaryOn f g s")[0]
    assert _terms_used("Matrix.diag_one : Matrix.diag 1 = 1") and _terms_used("Matrix; `∑ i, diag 1 i`")
    assert not _terms_used("Matrix.diagonal d, my.diag x") and not _terms_used("`diag 1 i` of something else")
    doc, thm = and_swap()
    assert "WHAT SOME WORDS MEAN" not in sheet(thm, thm.root, doc.consts).text


def test_opposite_directions_need_a_line_that_says_so():
    doc, thm = and_swap()
    said = item("Both follow since $x$ and $y$ are monotone in opposite directions.", 2)
    same = replace(sheet(thm, thm.root, doc.consts), text="`MonovaryOn x y s`")
    assert "same direction" in " ".join(sentence_problems(same, "mathematician", said))
    other = replace(same, text="`AntivaryOn x y s`")
    assert "same direction" not in " ".join(sentence_problems(other, "mathematician", said))


def test_a_summary_may_not_begin_by_showing_the_claim_itself():
    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)

    def begins(text, *lines):
        return "what the whole proof is for" in " ".join(sentence_problems(sh, "mathematician", item(text, *lines), many=True))

    assert begins("The proof begins by showing that $q \\land p$ holds.", 1, 2)
    assert not begins("The proof begins by showing that $q$ holds.", 3)
    assert not begins("The aim is to show that $q \\land p$ holds.", 1)


def test_a_fact_quoted_under_its_name_must_be_that_fact():
    doc, thm = and_swap()
    sh = replace(sheet(thm, thm.root, doc.consts), text="adds the fact `h2 : a * c + b * d ∣ (a * d) + b * c`")

    def misquotes(text):
        return "another statement under that name" in " ".join(sentence_problems(sh, "lean_learner", item(text, 2)))

    assert misquotes("The second goal adds `h2 : a * b + c * d ∣ a * d + b * c`.")
    assert not misquotes("The second goal adds `h2 : a * c + b * d ∣ a * d + b * c`.")
    assert not misquotes("The second goal adds `h3 : a ∣ b`.")  # not a name of this part: other rules' business


def test_stray_line_breaks_images_and_sizes_of_one_element():
    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)

    def found(text, sh=sh):
        return " ".join(sentence_problems(sh, "mathematician", item(text, 2)))

    assert "stray line break" in found("Let $j \\\\ s$ be given.") and "stray line break" in found("Let $j \\/ s$.")
    assert "stray line break" not in found("Let $f = \\begin{cases} 0 & p \\\\ 1 & q \\end{cases}$.")
    assert "stray line break" not in found("Let $n // d$ be the quotient.")
    assert "speaks of the image" in found("It suffices to count the image of the set.")
    assert "speaks of the image" not in found("It suffices to count the image of the set.", replace(sh, text="`f '' s`"))
    # `#(f j)` is the size of the set f j; braces would make it the size of a set of one element.
    told = _settled("Let $k = \\#\\{f(j)\\}$ and $\\#\\{j \\in s \\mid p\\}$.", replace(sh, text="`#(f j)`"), [1], None)
    assert "\\#(f(j))" in told and "\\#\\{j \\in s" in told
    assert "\\#\\{f(j)\\}" in _settled("Let $k = \\#\\{f(j)\\}$.", replace(sh, text="`#{f j}`"), [1], None)


def test_what_it_suffices_to_prove_may_not_be_told_as_proved():
    trace = json.loads((ROOT / "tests/fixtures/Patterns.trace.json").read_text(encoding="utf-8"))
    doc = build_document(trace, (ROOT / "tests/fixtures/Patterns.lean").read_text(encoding="utf-8"))
    thm, sh, n = next((t, s, i) for t in doc.theorems if t.root for s in [sheet(t, t.root, doc.consts)]
                      for i, line in enumerate(s.lines, 1) if "prove the earlier claim" in line["text"])

    def told(text):
        return "prove only that the new claim is enough" in " ".join(sentence_problems(sh, "mathematician", item(text, n)))

    assert told("It suffices to prove that $2a \\le 2b$. This follows by routine arithmetic.")
    assert told("The claim reduces to $2a \\le 2b$, which is proved by routine arithmetic.")
    assert not told("It suffices to prove that $2a \\le 2b$.")
    one_way = " ".join(sentence_problems(sh, "mathematician", item("The claim is equivalent to $2a \\le 2b$.", n)))
    assert "one direction only" in one_way
    assert not told("It suffices to prove that $2a \\le 2b$, because this gives the claim by routine arithmetic.")


def test_several_variables_lean_named_itself_are_not_powers_of_one():
    """x✝³ x✝² x✝¹ x✝ came back from the model as x^3, x^2, x^1, x'."""
    from prooflens.explain import _daggers, _primes

    lean = "Given `x✝² x✝¹ x✝ : Int`, `inst✝¹ : Ring R`, `α✝ : Type`."
    assert _primes(lean) == "Given `x''' x'' x' : Int`, `inst✝¹ : Ring R`, `α' : Type`."
    assert _daggers("x''' x'' x'") == "x✝² x✝¹ x✝" and _primes("x✝¹", 2) == "x'''"

    trace = json.loads((ROOT / "tests/fixtures/Patterns.trace.json").read_text(encoding="utf-8"))
    source = next(p for p in (ROOT / "tests/fixtures/Patterns.lean", ROOT / "examples/Patterns.lean") if p.exists())
    doc = build_document(trace, source.read_text(encoding="utf-8"))
    thm = next(t for t in doc.theorems if t.name == "ne_nil_of_length_eq")
    sh = next(s for s in (sheet(thm, p, doc.consts) for p in thm.subproofs()) if any("tail''" in x for x in s.shown))
    assert "✝" not in sh.text
    at = next(i for i, line in enumerate(sh.shown, 1) if "tail''" in line)
    power = rule_findings(sh, "mathematician", [item("The length of $tail^2$ is that of $tail'$.", at)])
    assert any("writes a power of tail" in f["problem"] for f in power)
    right = rule_findings(sh, "mathematician", [item("The length of $tail''$ is that of $tail'$.", at)])
    assert not any("power" in f["problem"] for f in right)


def test_names_and_iterates_are_set_as_such_in_formulas():
    """`this : t < 3` in slanted letters is a product of four; of Lean's f^[n] only `[` was raised."""
    from prooflens.explain import _settled

    trace = json.loads((ROOT / "tests/fixtures/Imo1964Q1.trace.json").read_text(encoding="utf-8"))
    doc = build_document(trace, (ROOT / "tests/fixtures/Imo1964Q1.lean").read_text(encoding="utf-8"))
    thm = next(t for t in doc.theorems if t.name == "imo1964_q1a")
    sh = next(s for s in (sheet(thm, p, doc.consts) for p in thm.subproofs()) if "this" in s.facts)
    once = _settled("We have $this : t < 3$, as this shows, and $f^[n] x = f^[2 * n] y$.", sh, [1], "lean_learner")
    assert once == "We have $\\text{this} : t < 3$, as this shows, and $f^{[n]} x = f^{[2 * n]} y$."
    assert _settled(once, sh, [1], "lean_learner") == once

    # Lean's own words too, but no command, nothing upright already, and no product the lines do not name.
    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)
    sh.shown[0] = "Given `s : Finset α`. To prove: `card s = max a b`."
    for text, shown in (("$card s = \\max(a, b)$", "$\\text{card}\\, s = \\max(a, b)$"),
                        ("$\\frac{card s}{2}$", "$\\frac{\\text{card}\\, s}{2}$"),
                        ("$\\operatorname{card}(s) + \\text{the card of } s$",) * 2,
                        ("$abc + \\mathbb{N}$",) * 2):
        assert _settled(text, sh, [1], "mathematician") == shown == _settled(shown, sh, [1], "mathematician")


def test_a_quote_keeps_leans_dot():
    """`\\cdot` in quoted code became `*`, also where Lean has `•`."""
    from prooflens.explain import _settled

    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)
    sh.shown[0] = "Given `p : R`. To prove: `∃ k, k • p * a = z • r`."
    sh.text = sh.shown[0]
    text = "The claim is `∃ k, k \\cdot p \\cdot a = z \\cdot r`, and `2 * a` is not in it."
    assert _settled(text, sh, [1], "lean_learner") == \
        "The claim is `∃ k, k • p * a = z • r`, and `2 * a` is not in it."


def test_a_quote_with_an_identity_in_it_has_leans_dot_at_once():
    """`r \\cdot \\mathbb{1} X` was `r * 𝟙 X` until the saved text was opened again."""
    from prooflens.explain import _settled

    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)
    sh.shown[0] = sh.text = "Given `r : R`. To prove: `F.map (r • 𝟙 X) = r • 𝟙 (F.obj X)`."
    once = _settled("The claim is `F.map (r \\cdot \\mathbb{1} X) = r \\cdot \\mathbb{1} (F.obj X)`.", sh, [1], "lean_learner")
    assert once == "The claim is `F.map (r • 𝟙 X) = r • 𝟙 (F.obj X)`." == _settled(once, sh, [1], "lean_learner")
    # A product stays one.
    sh.shown[0] = sh.text = "Given `r : R`. To prove: `r * 𝟙 = 𝟙 • r`."
    assert _settled("Now `r \\cdot \\mathbb{1} = \\mathbb{1} \\cdot r`.", sh, [1], "lean_learner") == "Now `r * 𝟙 = 𝟙 • r`."


def test_a_formula_with_a_lost_sign_and_real_numbers_from_nowhere_are_refused():
    """Both seen in the readings of Mathlib's `zsmul_mem_zmultiples_iff_exists_sub_div`."""
    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)
    said = lambda text: " ".join(f["problem"] for f in rule_findings(sh, "undergraduate", [item(text, 1)]))
    assert "quotation mark" in said('We have $k ") ", p = z ", r$.')
    assert "quotation mark" not in said('We have "p" and $x \\text{ is "q" } y$.')
    assert "speaks of real numbers" in said("The real number representation of $z$ is not zero.")
    assert "speaks of real numbers" not in said("This is the real content of the claim.")
    sh.text += " `x : ℝ`"
    assert "speaks of real numbers" not in said("Let $x$ be a real number.")


def test_an_element_of_x_is_not_of_the_identity_of_x():
    from prooflens.explain import _settled

    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)
    sh.shown[0] = "Given `X : Frm`, `x : ↑X`. To prove: `(hom (𝟙 X)) x = x`."
    assert _settled("Given $x : \\mathbb{1}X$, we show $\\mathbb{1}X(x) = x$.", sh, [1], "lean_learner") == \
        "Given $x : X$, we show $\\mathbb{1}X(x) = x$."


def test_names_that_look_alike_or_look_like_other_signs():
    """All three seen in readings of a file of odd names."""
    from prooflens.explain import _settled

    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)
    said = lambda text: " ".join(f["problem"] for f in rule_findings(sh, "mathematician", [item(text, 1)]))
    # x₂ and x2 are two variables
    sh.shown[0] = "Given `x₁ x₂ x2 : ℤ`, `h : x₁ ^ 2 = x2`. To prove: `x₁ ^ 2 + x₂ = x2 + x₂`."
    for wrong in ("$x_1^2 + x_2 = x_2 + x_2$", "$x_1^2 = x_2$", "Let $x_1, x_2, x_2$ be integers",
                  r"$x_1^2 + x_2 = \text{x2} + \text{x2}$"):  # told apart, but the formula is another one
        assert "mixes them up" in said(wrong), wrong
    for right in (r"$x_1^{2} + x_2 = \text{x2} + x_2$", r"$x_1^2 = \text{x2}$", r"$x_1, x_2, \text{x2} \in \mathbb{Z}$",
                  "$x_1$ is an integer"):
        assert "mixes them up" not in said(right), right
    sh.shown[0] = "Given `x₁ x₂ : ℤ`. To prove: `x₁ = x₂`."
    assert "mixes them up" not in said("We show $x_1 = x_2 + x_2$.")
    # a' is a fact, a''' the number
    sh.shown[0] = "Introduces `a''' b' : ℤ`; adds the known facts `a'' : a''' = 2`, `a' : b' = a'''`."
    assert "It writes a' as if it were a number" in said("Let $a'$ and $b'$ be integers with $a' = 2$ and $b' = a'$.")
    assert "as if it were" in said("Substituting the values of $a'$ and $b'$, it remains to prove $2^2 = 4$.")
    assert "as if it were" not in said("We have $a''' = 2$ by $a'' : a''' = 2$, and $b' = a'''$.")
    # y' is a number that was given a value: the `=` of `:=` does not make a fact of it
    sh.shown[0] = "Given `y' : ℚ := f y`, `hy : y' = f y`. To prove: `y' < 2`."
    assert "as if it were" not in said("In the case $y' = 0$, we have $y' < 2$.")
    sh.shown[0] = "Given `y' : b ≤ a := h`. To prove: `b < a + 1`."
    assert "It writes y' as if it were a number" in said("We have $y' = 2$.")
    # f '' s is the image of s, not a second derivative
    sh.text = sh.shown[0] = "To prove: `f '' s ⊆ f '' (t ∩ u)`."
    assert _settled("We show $f''s \\subseteq f''(t \\cap u)$ and $f x \\in f\\text{''}t_1$.", sh, [1], "mathematician") == \
        "We show $f(s) \\subseteq f(t \\cap u)$ and $f x \\in f(t_1)$."
    sh.text = sh.shown[0] = "To prove: `f'' x = f '' s`."  # then nobody can tell them apart
    assert _settled("We show $f''x$.", sh, [1], "mathematician") == "We show $f''x$."


def test_a_power_of_an_inverse_keeps_its_brackets():
    """`g⁻¹ ^ n ^ j` came back as g^{-1}^{n^j}, which does not display, and as g^{-1^{n^j}}."""
    from prooflens.explain import _settled

    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)
    sh.shown[0] = "Given `g : G`. To prove: `g⁻¹ ^ n ^ j = 1`."
    for said in ("$g^{-1}^{n^j} = 1$", "$g^{-1^{n^j}} = 1$", "$g^{-1}{^{n^j}} = 1$", "$(g^{-1})^{n^j} = 1$"):
        assert _settled(said, sh, [1], "mathematician") == "$(g^{-1})^{n^j} = 1$"
    sh.shown[0] = "To prove: `g ^ (-1) ^ n = 1`."
    assert _settled("$g^{-1^{n}} = 1$", sh, [1], "mathematician") == "$g^{-1^{n}} = 1$"
    said = lambda text: " ".join(f["problem"] for f in rule_findings(sh, "mathematician", [item(text, 1)]))
    assert "power of a power" in said("We have $2^3^{(n/3)} = 1$.")
    for fine in ("$2^{3^{n}} = a^2 b^3$", "$(2^3)^{n} = x'^{2}$", "$g^{-1}^{n^j} = 1$", "$x^{a_{1}} y^2$"):
        assert "power of a power" not in said(f"We have {fine}.")


def test_an_element_is_not_a_subset_and_an_iterate_has_no_bar():
    """Both seen in the reading of Mathlib's `smul_eq_self_of_preimage_zpow_eq_self`."""
    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)
    sh.shown[0] = "Given `s : Set G`, `h : A ⊆ B`. To prove: `f^[j] (g' * y) ∈ s`."
    said = lambda text: " ".join(f["problem"] for f in rule_findings(sh, "lean_learner", [item(text, 1)]))
    assert "`∈`, not `⊆`" in said("The goal is $f^{[j]} (g' * y) \\subset s$.")
    assert "`∈`, not `⊆`" in said("The goal is $f^{[j]} (g' * y) \\subseteq s$.")
    assert "not `⊆`" not in said("The goal is $f^{[j]} (g' * y) \\in s$, where $A \\subseteq B$ and $s \\subset G$.")
    assert "a bar in it" in said("The set is $(x \\mapsto x^n)^{[j] \\| -1} s$.")
    assert "a bar in it" not in said("We have $\\|x\\|^{2} = |x|^{2}$.")


def test_a_primed_name_of_the_models_own_making_is_refused():
    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)
    made_up = rule_findings(sh, "mathematician", [item("We are given $p' \\land q$ and show $q \\land p$.", 1)])
    assert any("It speaks of p', a name the lines do not have" in f["problem"] for f in made_up)
    right = rule_findings(sh, "mathematician", [item("We are given $p \\land q$ and show $q \\land p$.", 1)])
    assert not any("a name the lines do not have" in f["problem"] for f in right)


def test_saved_openings_by_the_model_give_way_to_those_of_fixed_code():
    doc, thm = and_swap()
    rest = [{"text": "Assume $p \\land q$.", "steps": ["t1.1"], "lines": [1]},
            {"text": "Both halves hold.", "steps": ["t1.2", "t1.3", "t1.4"], "lines": [2, 3, 4]}]
    by_model = {"text": "We prove that $p$ implies $q$.", "steps": ["t1"], "lines": [0]}  # which is wrong
    in_lean = {"exact": True, "lean": "", "text": "Given `p q : Prop`. To prove: `p ∧ q → q ∧ p`.", "steps": ["t1"], "lines": [0]}
    about_it = [{"item": 1, "problem": "vague", "source": "model", "subproof": "t1", "audience": "lean_learner"},
                {"item": 3, "problem": "vague", "source": "model", "subproof": "t1", "audience": "lean_learner"}]
    for first in (by_model, in_lean):
        old = {"subproofs": {"t1": {"title": "Swap", "lean_learner": [first, *rest]}}, "findings": about_it}
        new = brought_up_to_date(json.loads(json.dumps(old)), thm, doc.consts)
        assert new["subproofs"]["t1"]["lean_learner"] == [FOR_A_LEARNER_OF_LEAN, *rest]
        assert [f["item"] for f in new["findings"]] == [3]  # what was said about the old sentence goes with it
        assert brought_up_to_date(json.loads(json.dumps(new)), thm, doc.consts) == new


def test_an_opening_joined_to_a_step_is_said_by_fixed_code_all_the_same():
    doc, thm = and_swap()
    joined = {"title": "Swap", "items": [item("Assume $p \\land q$; we show $q \\land p$.", 1, 2),
                                         item("Prove each half from it.", 3, 4, 5)]}
    answer, _ = explain_subproof(ScriptedModel([joined, OK, OK]), thm, thm.root, "lean_learner", doc.consts)
    assert answer["items"][0] == FOR_A_LEARNER_OF_LEAN and len(answer["items"]) == 3


def test_a_sentence_about_a_goal_and_a_step_stands_at_the_step():
    # The part proves the fact `h3 : q → p`: line 1 says so, line 2 says what is to be proved, line 3 is `intro hq`. A sentence for
    # all three must not stand before "to prove: q → p", since the claim is p by then.
    import gzip
    fixtures = ROOT / "tests/fixtures"
    doc = build_document(json.loads(gzip.decompress((fixtures / "Principles.trace.json.gz").read_bytes())),
                         (fixtures / "Principles.lean").read_text(encoding="utf-8"))
    thm = next(t for t in doc.theorems if t.name == "Principles.iff_at_the_end")
    part = next(s for s in thm.subproofs() if s.id.endswith(".1"))
    sh = sheet(thm, part, doc.consts)
    assert [bool(line["lean"]) for line in sh.lines][:3] == [False, False, True] and len(sh.lines) == 5
    joined, rest = item("Assume $q$; it remains to prove $p$.", 1, 2, 3), item("Suppose $p$ is false; the facts then contradict each other.", 4, 5)
    answer, _ = explain_subproof(ScriptedModel([{"title": "", "items": [joined, rest]}, OK, OK]), thm, part, "lean_learner", doc.consts)
    assert [i["lines"] for i in answer["items"]] == [[0], [1], [0, 1, 2], [3, 4]]
    assert "`q → p`" in answer["items"][1]["text"]
    # And so in a reading that was saved in the other order.
    saved = [answer["items"][n] for n in (0, 2, 1, 3)]
    entry = {"key": "k", "findings": [{"item": 2, "problem": "about the joined one", "source": "model", "subproof": part.id, "audience": "lean_learner"}],
             "subproofs": {part.id: {"title": "", "lean_learner": saved}}}
    now = brought_up_to_date(entry, thm, doc.consts)
    assert now["subproofs"][part.id]["lean_learner"] == answer["items"]
    assert [f["item"] for f in now["findings"]] == [3]  # what was noted of a sentence goes with it


def test_a_formula_that_the_proof_does_not_have_is_reported():
    doc = load("MathlibBasics")
    amgm = doc.theorems[0]  # two_mul_le_add_sq': `0 ≤ (a - b) ^ 2`, `(a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2`
    sh = sheet(amgm, amgm.root, doc.consts)
    line = next(n for n, shown in enumerate(sh.shown, 1) if "0 ≤ (a - b) ^ 2" in shown)
    said = lambda text: sentence_problems(sh, "mathematician", {"lines": [line], "text": text})
    assert said("We have $(a-b)^2 \\ge 0$.") == []
    (problem,) = said("We have $(a+b)^2 \\ge 0$.")
    assert "The formula $(a+b)^2 \\ge 0$ does not occur" in problem and "`h : 0 ≤ (a - b) ^ 2`" in problem
    assert sh.formulas is not None  # read once for the whole part


def test_a_formula_with_other_things_under_the_fraction_bar_is_reported():
    from handmade import _document, goal
    source = "theorem t (a b c d : ℚ) (h : a / (b + c) = d) : d = a / (b + c) := by\n  exact h.symm\n"
    start = goal("g0", "d = a / (b + c)", *[(n, "ℚ", False) for n in "abcd"], ("h", "a / (b + c) = d", True))
    proof = source[source.index("by\n"):].rstrip()
    (thm,) = _document(source, proof, [(None, "Lean.Parser.Term.byTactic", proof, [start], []),
                                       (0, "Lean.Parser.Tactic.exact", "exact h.symm", [start], [])]).theorems
    sh = sheet(thm, thm.root, {})
    said = lambda text: sentence_problems(sh, "mathematician", {"lines": [2], "text": text})
    assert said("This is the fact $\\frac{a}{b + c} = d$, read from right to left.") == []
    (problem,) = said("This is the fact $\\frac{a}{b} + c = d$, read from right to left.")
    assert "other things stand under a fraction bar" in problem and "`h : a / (b + c) = d`" in problem


def test_code_that_the_proof_does_not_have_is_reported():
    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)
    said = lambda text: [p for p in sentence_problems(sh, "lean_learner", {"lines": [2], "text": text}) if "nowhere" in p]
    for text in ("The fact `h : p ∧ q` is assumed.", "From `p ∧ q` we get `q`.", "The goal is `q ∧ p`.", "Here `intro h …` begins."):
        assert said(text) == [], text
    (problem,) = said("The fact `h : p \\\\ q` is assumed.")
    assert "nowhere in this part of the proof" in problem


def test_a_saved_sentence_with_a_formula_of_its_own_gives_way():
    doc = load("MathlibBasics")
    thm = doc.theorems[0]
    model = ScriptedModel([])
    sh = sheet(thm, thm.root, doc.consts)
    steps = [n for n in range(len(sh.lines)) if sh.lines[n]["lean"]]
    saved = [{"text": "We have $(a+b)^2 \\ge 0$.", "lines": [steps[0]], "steps": sh.lines[steps[0]]["steps"]},
             {"text": "The rest is arithmetic.", "lines": steps[1:], "steps": sh.lines[steps[1]]["steps"]}]
    entry = {"key": model.name, "subproofs": {thm.root.id: {"title": "", "mathematician": saved}}, "findings": []}
    now = brought_up_to_date(entry, thm, doc.consts)["subproofs"][thm.root.id]["mathematician"]
    texts = [i["text"] for i in now]
    assert "The rest is arithmetic." in texts and not any("(a+b)^2" in t for t in texts)
    gone = next(i for i in now if i.get("exact"))
    assert gone["lines"] == [steps[0]] and gone["said"]
    (finding,) = entry["findings"]
    assert "does not occur in this part of the proof" in finding["problem"] and now[finding["item"] - 1] is gone


def test_leans_way_to_write_a_function_is_for_those_who_know_it():
    # `fin_cases i` leaves `w ((fun i => i) ⟨0, ⋯⟩)`, which is w(0): a sentence for a mathematician that copies the function
    # is asked for again, and a saved one gives way to what fixed code says of the line.
    from handmade import _document, goal
    source = "theorem t (w : Fin 3 → ℝ) (h : ∀ i, 0 ≤ w i) : 0 ≤ w ((fun i => i) ⟨0, by decide⟩) := by\n  exact h 0\n"
    start = goal("g0", "0 ≤ w ((fun i => i) ⟨0, ⋯⟩)", ("w", "Fin 3 → ℝ", False), ("h", "∀ (i : Fin 3), 0 ≤ w i", True))
    proof = source[source.index("by\n"):].rstrip()
    (thm,) = _document(source, proof, [(None, "Lean.Parser.Term.byTactic", proof, [start], []),
                                       (0, "Lean.Parser.Tactic.exact", "exact h 0", [start], [])]).theorems
    sh = sheet(thm, thm.root, {})
    copied = "By the known fact, $0 \\le w((\\text{fun } i \\Rightarrow i) \\langle 0, \\dots \\rangle)$."
    said = lambda text, reader: [p for p in sentence_problems(sh, reader, {"lines": [2], "text": text}) if "notation for a function" in p]
    assert said(copied, "mathematician") and said(copied, "undergraduate") and not said(copied, "lean_learner")
    assert said("Take $\\lambda x. x + 1$.", "mathematician") and said("Take $\\operatorname{fun} x \\mapsto x$.", "undergraduate")
    for text in ("This is $0 \\le w(0)$.", "Take $x \\mapsto x + 1$.", "We have $\\lambda x \\le y$, with $y = \\lambda x$.", "Here `fun i => i` is meant."):
        assert not said(text, "mathematician"), text
    steps = sh.lines[1]["steps"]
    entry = {"key": "k", "findings": [], "subproofs": {thm.root.id: {
        "title": "", **{reader: [{"text": copied, "lines": [1], "steps": steps}] for reader in ("mathematician", "lean_learner")}}}}
    now = brought_up_to_date(entry, thm, {})["subproofs"][thm.root.id]
    assert next(i for i in now["mathematician"] if i["lines"] == [1])["said"] == (
        "From $\\forall i \\in \\{0, 1, 2\\},\\ 0 \\le w(i)$, this proves that $0 \\le w(0)$.")
    assert next(i for i in now["lean_learner"] if i["lines"] == [1])["text"] == copied


ASSUMED = {"text": "Suppose that $p \\land q$. We now have to prove that $q \\land p$.", "steps": ["t1.1"], "lines": [1], "fixed": True}
IN_TWO = {"text": "It now suffices to prove 2 claims, each separately: (1) $q$; (2) $p$.", "steps": ["t1.2"], "lines": [2], "fixed": True}


def test_what_a_step_assumes_or_splits_is_said_by_fixed_code():
    doc, thm = and_swap()
    told = {"title": "", "items": [item("Assume $p$ and $q$.", 2), item("Split it.", 3), item("Both are parts of the assumption.", 4, 5)]}
    for audience in ("mathematician", "undergraduate"):
        model = ScriptedModel([told, OK])  # its sentences for lines 2 and 3 are not even checked
        answer, findings = explain_subproof(model, thm, thm.root, audience, doc.consts)
        assert answer["items"] == [OPENING, ASSUMED, IN_TWO, {"text": "Both are parts of the assumption.", "steps": ["t1.3", "t1.4"], "lines": [3, 4]}]
        assert findings == [] and len(model.requests) == 2 and "THE SENTENCE:\nBoth are" in model.requests[1][0]["content"]
    # Nothing is asked for twice where the model says only what fixed code says anyway, and nothing is noted against it.
    model = ScriptedModel([{"title": "", "items": []}, {"title": "", "items": []}])
    answer, findings = explain_subproof(model, thm, thm.root, "mathematician", doc.consts)
    assert answer["items"][:3] == [OPENING, ASSUMED, IN_TWO] and [f["item"] for f in findings] == [4, 5]


def test_a_sentence_that_also_tells_such_a_step_is_asked_for_again_without_it():
    doc, thm = and_swap()
    told = {"title": "", "items": [item("Assume $p \\land q$; the first half is part of it.", 2, 3, 4), item("So is the other.", 5)]}
    model = ScriptedModel([told, {"text": "The first half is part of the assumption."}, OK, OK])
    answer, findings = explain_subproof(model, thm, thm.root, "mathematician", doc.consts)
    asked = model.requests[1][0]["content"]
    assert "line 4:" in asked and "line 2:" not in asked and "line 3:" not in asked and "told elsewhere on the page" in asked
    assert [i["lines"] for i in answer["items"]] == [[0], [1], [2], [3], [4]] and findings == []
    assert answer["items"][3]["text"] == "The first half is part of the assumption."
    # Where no sentence for the rest of it passes, the reader is told so of that step alone.
    model = ScriptedModel([told, {"text": "It is so."}, doubt("vague"), OK])
    answer, findings = explain_subproof(model, thm, thm.root, "mathematician", doc.consts)
    assert answer["items"][1:3] == [ASSUMED, IN_TWO] and answer["items"][3]["exact"] and [f["item"] for f in findings] == [4]


def test_what_is_left_of_a_sentence_is_asked_for_in_runs_of_lines():
    doc, thm = and_swap()
    sh = sheet(thm, thm.root, doc.consts)
    left = lambda *lines: _left_to_the_model(sh, list(lines), "mathematician")
    assert left(4, 5) == [[4, 5]] and left(2, 3, 4, 5) == [[4, 5]] and left(2, 4) == [[4]] and left(3, 5) == [[5]]
    assert left(1, 4) == [[1, 4]]  # a goal it only touches on stays with it
    sh.words[2], sh.words[3] = "Assume `p ∧ q`.", ""  # fixed code has no words, or not for all of it: the model tells the step
    assert left(2, 3, 4, 5) == [[2, 3, 4, 5]] and not _said_by_rule(sh, 2, "mathematician") and not _said_by_rule(sh, 3, "undergraduate")
    sh.words[4] = "This proves that $q$."
    assert not _said_by_rule(sh, 4, "mathematician")  # a step that makes no new goal is the model's
    sh.words[2] = "Suppose that $p \\land q$."
    assert _said_by_rule(sh, 2, "undergraduate") and not _said_by_rule(sh, 2, "lean_learner")
    assert left(1, 2, 3, 4, 5) == [[3, 4, 5]]
    doc = load("MathlibBasics")  # and in two runs, where fixed code speaks between them
    thm = next(t for t in doc.theorems if t.name == "injective_comp'")
    sh = sheet(thm, thm.root, doc.consts)
    assert [n for n in sh.step_lines() if _said_by_rule(sh, n, "mathematician")] == [2] and sh.step_lines() == [2, 3, 4, 5]
    sh.lines[3] = {**sh.lines[3], "text": "Introduces `x : α`; the claim is unchanged."}
    sh.words[4] = "This brings in $x \\in \\alpha$."
    assert _left_to_the_model(sh, [3, 4, 5], "mathematician") == [[3], [5]]


def test_a_saved_sentence_about_such_a_step_gives_way_when_the_reading_is_opened():
    doc, thm = and_swap()
    halves = {"text": "Both are parts of the assumption.", "steps": ["t1.3", "t1.4"], "lines": [3, 4]}
    first = {"text": "Assume $p$ and $q$.", "steps": ["t1.1"], "lines": [1]}
    about = lambda n: {"item": n, "problem": "vague", "source": "model", "subproof": "t1", "audience": "mathematician"}
    def opened(items, findings):
        old = {"subproofs": {"t1": {"title": "", "mathematician": items}}, "findings": findings}
        new = brought_up_to_date(json.loads(json.dumps(old)), thm, doc.consts)
        assert brought_up_to_date(json.loads(json.dumps(new)), thm, doc.consts) == new
        return new["subproofs"]["t1"]["mathematician"], new["findings"]
    split = {"text": "Split it.", "steps": ["t1.2"], "lines": [2]}
    items, findings = opened([OPENING, first, split, halves], [about(2), about(4)])
    assert items == [OPENING, ASSUMED, IN_TWO, halves] and findings == [about(4)]
    # A line shown as it stands, since the model's sentence for it had not passed, is said in words now, and no more is noted of it.
    shown = {"text": "Adds the known fact `h : p ∧ q`; the claim becomes `q ∧ p`.", "lean": "intro h", "steps": ["t1.1"], "lines": [1], "exact": True}
    items, findings = opened([OPENING, shown, split, halves], [about(2)])
    assert items == [OPENING, ASSUMED, IN_TWO, halves] and findings == []
    # A sentence that told such a step and others: no model is asked here, so fixed code speaks for all of its lines.
    joined = {"text": "Assume $p \\land q$, split, and use it.", "steps": ["t1.1", "t1.2", "t1.3"], "lines": [1, 2, 3]}
    last = {"text": "So is $p$.", "steps": ["t1.4"], "lines": [4]}
    items, findings = opened([OPENING, joined, last], [])
    assert items[:3] == [OPENING, ASSUMED, IN_TWO] and items[4] == last
    assert items[3]["exact"] and items[3]["said"] == "From $p \\land q$, this proves that $q$."
    assert [(f["item"], f["source"]) for f in findings] == [(4, "rule")] and "now said by fixed rules" in findings[0]["problem"]
