"""How often a sentence a model wrote is wrong, as last measured: the one place that says it.

The page and every exported document take their wording from here. The figure is for proofs
that no rule of ProofLens had been fitted to; proofs the rules were improved on come out far
better and say nothing about a reader's own file. See "How often a sentence is wrong" in
the README for how it was measured."""
from __future__ import annotations

# The second check of December 2026, on 30 proofs drawn at random from Mathlib files not used before.
MODEL = "gemma4:12b"
PROOFS = 30
WRONG = {"mathematician": (38, 279), "undergraduate": (41, 298), "lean_learner": (10, 368)}


def caution(reader: str, model: str | None) -> str:
    """What a reader should know before relying on one of the model-written readings."""
    if reader not in WRONG:
        return ""
    wrong, of = WRONG[reader]
    if not (model or "").startswith(MODEL):
        return ("How often this model's sentences are wrong on proofs it has not met has not been measured. "
                f"For the local model {MODEL} it was about one in {round(of / wrong)} in this reading. ")
    return (f"In a check on {PROOFS} proofs from Mathlib that ProofLens had not been tuned on, about one sentence in "
            f"{round(of / wrong)} of this reading was wrong ({wrong} of {of}), and more in category theory. "
            "The judges were AI models. ")


# The trial of the careful check, December 2026: sentences judged wrong and how many of them it
# turned down, and the same for sentences judged correct. The prompt was made on other proofs.
CAREFUL = {"wrong": (44, 104), "correct": (1, 200), "proofs": 39}


def careful_note() -> str:
    """What the careful check can be relied on for, and what it cannot."""
    (caught, wrong), (lost, correct) = CAREFUL["wrong"], CAREFUL["correct"]
    return (f"In a trial on {CAREFUL['proofs']} proofs it had not been tuned on, with the model {MODEL}, it turned down {caught} of "
            f"{wrong} wrong sentences and {lost} of {correct} correct ones. So more than half of the errors still get through.")
