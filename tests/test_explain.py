"""Checks the model-independent audit and the explain loop, using a scripted fake model."""
import json
from pathlib import Path

from prooflens.explain import _fix_latex, explain_subproof, rule_findings, sheet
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


def test_rule_failures_get_one_repair_round_then_a_review():
    doc, thm = and_swap()
    bad = {"title": "Swap", "items": [item("Assume $p \\land q$.", 2)]}
    good = {"title": "Swap", "items": [item("Assume $p \\land q$.", 2),
                                       item("Prove each half from it.", 3, 4, 5)]}
    review = {"reviews": [
        {"item": 1, "check": "Same as line 2.", "verdict": "supported", "problem": ""},
        {"item": 2, "check": "Lines 3 to 5 say more.", "verdict": "not_supported", "problem": "vague"},
        {"item": 7, "check": "?", "verdict": "not_supported", "problem": "no such item"},
    ]}
    clean = {"reviews": []}
    better = {"title": "Swap", "items": [item("Assume $p \\land q$.", 2),
                                         item("It suffices to prove $q$ and $p$.", 3),
                                         item("Both are parts of the assumption.", 4, 5)]}
    model = ScriptedModel([bad, good, review, better, clean])

    answer, findings = explain_subproof(model, thm, thm.root, "mathematician", doc.consts)

    assert len(model.requests) == 5
    assert all("1. Given `p q : Prop`" in context for context in model.contexts)  # the sheet, each time
    assert "No item restates line 3 [step: constructor]" in model.requests[1][-1]["content"]  # after the rules
    # The reviewer sees each sentence beside the lines it claims to restate.
    assert "ITEM 2: Prove each half from it.\n    line 3: [step: constructor] Splits" in model.requests[2][-1]["content"]
    assert "Item 2: vague" in model.requests[3][-1]["content"]  # repair after the review
    assert findings == []
    # Stored for the page: the steps to highlight and the Exact lines (from 0) each sentence restates.
    assert answer == {"title": "Swap", "items": [
        {"text": "Assume $p \\land q$.", "steps": ["t1.1"], "lines": [1]},
        {"text": "It suffices to prove $q$ and $p$.", "steps": ["t1.2"], "lines": [2]},
        {"text": "Both are parts of the assumption.", "steps": ["t1.3", "t1.4"], "lines": [3, 4]},
    ]}


def test_rewrite_after_review_is_dropped_unless_it_reviews_better():
    doc, thm = and_swap()
    good = {"title": "Swap", "items": [item("Assume $p \\land q$.", 2),
                                       item("Prove each half from it.", 3, 4, 5)]}
    doubt = {"reviews": [{"item": 2, "check": "c", "verdict": "not_supported", "problem": "vague"}]}
    worse = {"title": "Swap", "items": [item("Everything at once.", 2, 3, 4, 5)]}
    still = {"reviews": [{"item": 1, "check": "c", "verdict": "not_supported", "problem": "too coarse"}]}
    model = ScriptedModel([good, doubt, worse, still])

    answer, findings = explain_subproof(model, thm, thm.root, "mathematician", doc.consts)

    assert [it["text"] for it in answer["items"]] == ["Assume $p \\land q$.", "Prove each half from it."]
    assert findings == [{"item": 2, "problem": "vague", "source": "model"}]
