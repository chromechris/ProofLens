"""Checks the model-independent audit and the explain loop, using a scripted fake model."""
import json
from pathlib import Path

from prooflens.explain import _fix_latex, explain_subproof, rule_findings, trace_text
from prooflens.model import build_document

ROOT = Path(__file__).resolve().parent.parent


def load():
    trace = json.loads((ROOT / "tests/fixtures/Basics.trace.json").read_text(encoding="utf-8"))
    return build_document(trace, (ROOT / "examples/Basics.lean").read_text(encoding="utf-8"))


def item(text, *steps):
    return {"text": text, "steps": list(steps)}


def problems(thm, audience, items):
    return [(f["item"], f["problem"]) for f in rule_findings(thm.root, audience, items, set(thm.nodes()))]


def test_complete_explanation_passes():
    thm = load().theorems[1]  # and_swap: intro, constructor, exact, exact
    items = [
        item("Assume $p \\land q$.", "t1.1"),
        item("It suffices to prove $q$ and $p$ separately.", "t1.2"),
        item("Both follow from the assumption.", "t1.3", "t1.4"),
    ]
    assert problems(thm, "mathematician", items) == []


def test_uncited_step_is_reported():
    thm = load().theorems[1]
    found = problems(thm, "mathematician", [item("Assume $p \\land q$.", "t1.1")])
    assert len(found) == 1 and found[0][0] == 0
    assert "[t1.2] constructor" in found[0][1] and "[t1.4] exact h.1" in found[0][1]


def test_rewrite_chain_is_covered_by_any_of_its_rules():
    thm = load().theorems[0]  # zero_add': induction -> rfl, rw [..]
    items = [item("Base case.", "t0.1.1"), item("Regroup the sum.", "t0.1.2.1")]
    assert problems(thm, "lean_learner", items) == []


def test_item_without_a_step_is_reported():
    thm = load().theorems[1]
    items = [item("A remark about nothing.", "t9.9"), item("All of it.", "t1.1", "t1.2", "t1.3", "t1.4")]
    assert problems(thm, "undergraduate", items)[0][0] == 1


def test_lean_vocabulary_only_matters_for_non_lean_readers():
    thm = load().theorems[1]
    items = [item("We use `intro` and then simp, by And.left.", "t1.1", "t1.2", "t1.3", "t1.4")]
    assert problems(thm, "lean_learner", items) == []
    (found,) = problems(thm, "mathematician", items)
    assert found[0] == 1
    for word in ("intro", "simp", "And.left", "backticks"):
        assert word in found[1]


def test_ordinary_words_and_maths_are_not_flagged():
    thm = load().theorems[1]
    items = [item("We obtain the exact claim $rw = simp$ and decide it.", "t1.1", "t1.2", "t1.3", "t1.4")]
    assert problems(thm, "mathematician", items) == []


def test_latex_broken_by_json_escapes_is_repaired():
    # "\text", "\to", "\frac", "\rho", "\beta", "\neq" each written with one backslash in JSON.
    broken = json.loads('"$p \\text{ and } q \\to r$, $\\frac{a}{b}$, $\\rho \\beta$, $a \\neq b$"')
    assert "\t" in broken and "\n" in broken
    assert _fix_latex(broken) == r"$p \text{ and } q \to r$, $\frac{a}{b}$, $\rho \beta$, $a \neq b$"


def test_raw_symbols_inside_maths_are_reported():
    thm = load().theorems[1]
    steps = ("t1.1", "t1.2", "t1.3", "t1.4")
    assert problems(thm, "mathematician", [item("Assume $p \\land q$ — then done.", *steps)]) == []
    (found,) = problems(thm, "mathematician", [item("Assume $p ∧ q$.", *steps)])
    assert found[0] == 1 and "∧" in found[1]


def test_invented_result_of_an_automation_step_is_reported():
    thm = load().theorems[4]  # length_append': t4.1.1 is `simp`, t4.1.2 the cons case
    rest = item("The other case.", "t4.1.2")
    invented = [item("In the base case the claim simplifies to $0 = 0$.", "t4.1.1"), rest]
    assert [p[0] for p in problems(thm, "lean_learner", invented)] == [1]
    assert "automation" in problems(thm, "lean_learner", invented)[0][1]
    honest = [item("The base case $|ys| = 0 + |ys|$ follows by routine simplification.", "t4.1.1"), rest]
    assert problems(thm, "lean_learner", honest) == []
    # A step whose goals Lean does record may be described as a reduction.
    recorded = [item("Base case.", "t4.1.1"),
                item("The claim reduces to $a + b + 1 = a + 1 + b$, then arithmetic.", "t4.1.2.1", "t4.1.2.2")]
    assert problems(thm, "lean_learner", recorded) == []


def test_unknown_latex_commands_are_reported():
    thm = load().theorems[1]
    steps = ("t1.1", "t1.2", "t1.3", "t1.4")
    fine = [item("Let $x \\in \\mathbb{R}$ with $\\lvert x \\rvert \\le \\frac{1}{2}$ and $g \\circ f$.", *steps)]
    assert problems(thm, "lean_learner", fine) == []
    (found,) = problems(thm, "lean_learner", [item("Let $x, y \\rin \\alpha$.", *steps)])
    assert found[0] == 1 and "\\rin" in found[1] and "\\alpha" not in found[1]


def test_lean_notation_inside_maths_is_reported_but_text_labels_are_fine():
    thm = load().theorems[1]
    steps = ("t1.1", "t1.2", "t1.3", "t1.4")
    fine = [item("So $\\text{length}(xs) + 1 = |xs| + 1.5$ and $f(x).$", *steps)]
    assert problems(thm, "mathematician", fine) == []
    (found,) = problems(thm, "undergraduate", [item("So $(x :: xs ++ ys).length = n$.", *steps)])
    for spelling in ("::", "++", ").length"):
        assert spelling in found[1]
    assert problems(thm, "lean_learner", [item("So $(x :: xs).length = n$.", *steps)]) == []


class ScriptedModel:
    """Stands in for a backend: returns canned answers and records what it was asked."""
    name = "scripted"

    def __init__(self, answers):
        self.answers = list(answers)
        self.requests = []

    def complete(self, system, context, turns, schema):
        self.requests.append(turns)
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
    doc = load()
    thm = doc.theorems[1]
    bad = {"title": "Swap", "items": [item("Assume $p \\land q$.", "[t1.1]")]}
    good = {"title": "Swap", "items": [item("Assume $p \\land q$.", "t1.1"),
                                       item("Prove each half from it.", "t1.2", "t1.3", "t1.4")]}
    review = {"reviews": [
        {"item": 1, "check": "Matches the goal after t1.1.", "verdict": "supported", "problem": ""},
        {"item": 2, "check": "The steps prove q then p.", "verdict": "not_supported", "problem": "vague"},
        {"item": 7, "check": "?", "verdict": "not_supported", "problem": "no such item"},
    ]}
    clean = {"reviews": []}
    better = {"title": "Swap", "items": [item("Assume $p \\land q$.", "t1.1"),
                                         item("It suffices to prove $q$ and $p$.", "t1.2"),
                                         item("Both are parts of the assumption.", "t1.3", "t1.4")]}
    model = ScriptedModel([bad, good, review, better, clean])

    answer, findings = explain_subproof(model, thm, thm.root, "mathematician", trace_text(thm, doc.consts))

    assert len(model.requests) == 5
    assert "No item cites these steps" in model.requests[1][-1]["content"]  # repair after the rules
    assert "Item 2: vague" in model.requests[3][-1]["content"]  # repair after the review
    assert answer == better and findings == []


def test_rewrite_after_review_is_dropped_unless_it_reviews_better():
    doc = load()
    thm = doc.theorems[1]
    good = {"title": "Swap", "items": [item("Assume $p \\land q$.", "t1.1"),
                                       item("Prove each half from it.", "t1.2", "t1.3", "t1.4")]}
    doubt = {"reviews": [{"item": 2, "check": "c", "verdict": "not_supported", "problem": "vague"}]}
    worse = {"title": "Swap", "items": [item("Everything at once.", "t1.1", "t1.2", "t1.3", "t1.4")]}
    still = {"reviews": [{"item": 1, "check": "c", "verdict": "not_supported", "problem": "too coarse"}]}
    model = ScriptedModel([good, doubt, worse, still])

    answer, findings = explain_subproof(model, thm, thm.root, "mathematician", trace_text(thm, doc.consts))

    assert answer == good  # the rewrite did not review better, so the original stands
    assert findings == [{"item": 2, "problem": "vague", "source": "model"}]
