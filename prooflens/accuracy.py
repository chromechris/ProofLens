"""How often a sentence a model wrote is wrong, as last measured: the one place that says it.

The page and every exported document take their wording from here. The figure is for proofs
that no rule of ProofLens had been fitted to; proofs the rules were improved on come out far
better and say nothing about a reader's own file. See "How often a sentence is wrong" in
the README for how it was measured."""
from __future__ import annotations

# The third, fourth and fifth check of December 2026 together: 24, 30 and 36 proofs, each time drawn at
# random from Mathlib files not used before. These are the sentences as written, before any careful check,
# and only those a model still writes: what is given and what is to be proved is said by fixed code since
# 1.3.0 (`openings`), and is left out for the two checks before that. The model writes the rest as it did.
MODEL = "gemma4:12b"
PROOFS = 90
WRONG = {"mathematician": (67, 655), "undergraduate": (77, 705), "lean_learner": (27, 914)}


def caution(reader: str, model: str | None) -> str:
    """What a reader should know before relying on one of the model-written readings."""
    if reader not in WRONG:
        return ""
    wrong, of = WRONG[reader]
    if not (model or "").startswith(MODEL):
        return ("How often this model's sentences are wrong on proofs it has not met has not been measured. "
                f"For the local model {MODEL} it was about one in {round(of / wrong)} in this reading. ")
    return (f"In a check on {PROOFS} proofs from Mathlib that ProofLens had not been tuned on, about one sentence in "
            f"{round(of / wrong)} that the model wrote about the steps for this reading was wrong ({wrong} of {of}). "
            "The judges were AI models. ")


# The careful check on the same proofs, run as the app runs it: sentences judged wrong and how many
# of them it turned down, the same for sentences judged correct, and what was wrong before and after.
CAREFUL = {"wrong": (58, 171), "correct": (63, 1780), "before": (171, 2274), "after": (113, 2105)}


def careful_note() -> str:
    """What the careful check can be relied on for, and what it cannot."""
    (caught, wrong), (lost, correct) = CAREFUL["wrong"], CAREFUL["correct"]
    before, after = (f"{100 * n / of:.0f}%" for n, of in (CAREFUL["before"], CAREFUL["after"]))
    return (f"On {PROOFS} proofs it had not been tuned on, with the model {MODEL}, it turned down {caught} of {wrong} "
            f"wrong sentences and {lost} of {correct} correct ones. That took the wrong ones from {before} of the "
            f"model's sentences to {after}. So about two errors in three still get through.")
