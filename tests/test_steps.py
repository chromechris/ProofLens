"""What a step does, said by fixed code to a reader who does not know Lean (`steps`)."""
import gzip
import json
import re
from pathlib import Path

import pytest

from prooflens.explain import AUDIENCES, _stand_in, _step_in_words, brought_up_to_date, sheet
from prooflens.model import build_document
from prooflens.steps import sentence, states_anew

FIXTURES = Path(__file__).resolve().parent / "fixtures"
FACTS = {"h : a ≤ b", "h : p", "h : q", "h : a = b", "hn : n ≠ 0", "hp : p → q", "H : k = 0", "hr : 0 < r", "hs : 0 < s", "ht : 0 < t",
         "hu : 0 < u", "hf : f ∈ s", "hx : x = y", "rs : ¬r ∣ s", "h₂ : b ≤ c"}
THINGS = set("a b c d f k m n p q r s t u v x y α β K P".split())


def said(line, lean):
    return sentence(line, lean, FACTS, THINGS | {fact.partition(" : ")[0] for fact in FACTS}, THINGS)


APART = " The two read the same here; Lean tells them apart as "


# Each wording of the Exact reading once (`model.Node.effect`, `Node._exact_steps`), as real proofs have it.
@pytest.mark.parametrize("lean, line, words", [
    ("intro x",
     "Introduces `x : α`; the claim becomes `¬P x`.",
     r"Let $x \in \alpha$. We now have to prove that $\neg P(x)$."),
    ("intro H",
     "Adds the known fact `H : k = 0`; the claim becomes `False`.",
     "Suppose that $k = 0$. We now have to derive a contradiction."),
    ("rintro x hx",
     "Introduces `x : α`; adds the known fact `hx : x = y`; the claim becomes `y = x`.",
     r"Let $x \in \alpha$, and suppose that $x = y$. We now have to prove that $y = x$."),
    ("rintro s hs ht",
     "Introduces `s : Set α`; adds the known facts `hr : 0 < r`, `ht : 0 < t`; the claim becomes `0 < r * t`.",
     r"Let $s$ be a subset of $\alpha$, and suppose: $0 < r$; and $0 < t$. We now have to prove that $0 < r \cdot t$."),
    ("rintro n f ⟨hr, ht⟩",
     "Introduces `n : ℕ`, `f : ℕ → ℝ`; adds the known facts `hr : 0 < r`, `ht : 0 < t`; the claim becomes `f n < r`.",
     r"Let $n \in \mathbb{N}$ and $f : \mathbb{N} \to \mathbb{R}$, and suppose: $0 < r$; and $0 < t$. We now have to prove "
     "that $f(n) < r$."),
    ("have ⟨hr, _⟩ := mul_pos_iff.mp h",
     "Adds the known facts `hr : 0 < r`, `ht : 0 < t`; the claim is unchanged.",
     "We now know: $0 < r$; and $0 < t$."),
    ("obtain ⟨x, hx⟩ := h",
     "Introduces `x : α`; adds the known fact `hx : x = y`; the claim is unchanged; the step names the known fact `h : p`.",
     r"From $p$, this brings in $x \in \alpha$. We now know that $x = y$."),
    ("refine have hu := foo; ?_",
     "Introduces `x : ℕ`; adds the known fact `hu : 0 < u`; the claim is unchanged.",
     r"This brings in $x \in \mathbb{N}$. We now know that $0 < u$."),
    ("let K := Finset.range n",
     "Introduces `K : Finset ℕ := Finset.range n`; the claim is unchanged.",
     r"New here: $K$ is a finite subset of $\mathbb{N}$, namely $\{0, \ldots, n - 1\}$."),
    ("push_cast at hn",
     "Changes the known fact `hn` from `n + 1 ≤ m` to `n < m`; the claim is unchanged.",
     r"The known fact $n + 1 \le m$ becomes $n < m$."),
    ("Ne",
     "Changes the known fact `hn` from `n ≠ 0` to `¬n = 0`; the claim is unchanged.",
     r"The known fact $n \ne 0$ reads the same after this step."),
    # What is left to prove need not come from the fact that is named: that may stand in it for Lean's sake only.
    ("apply lt_of_le_of_lt h",
     "Replaces the claim `a < c` by `b < c` (a backward step: nothing new is known yet, it now suffices to prove the new "
     "claim); the step names the known fact `h : a ≤ b`.",
     r"With $a \le b$ at hand, it now suffices to prove that $b < c$."),
    # For a natural number r and for the same among the real numbers: one formula on paper, two in Lean.
    ("have : (0 : ℝ) < r := mod_cast hr",
     "Adds the known fact `this : 0 < ↑r`; the claim is unchanged; the step names the known fact `hr : 0 < r`.",
     "From $0 < r$, we now know that $0 < r$." + APART + "`0 < r` and `0 < ↑r`."),
    ("exact mod_cast hr",
     "Finishes the proof of `0 < ↑r`; the step names the known fact `hr : 0 < r`.",
     "From $0 < r$, this proves that $0 < r$." + APART + "`0 < r` and `0 < ↑r`."),
    ("conv_lhs => rw [foo]",
     "Changes what is in focus from `¬a = b` to `a ≠ b`.",
     r"The expression in focus, $a \ne b$, reads the same after this step."),
    ("have := Fintype.ofFinite α",
     "Introduces `this : Fintype α`; the claim is unchanged.",
     r"New here: a finite set that contains every element of $\alpha$."),
    ("intro α _",
     "Introduces `α : Type u`, `x✝ : Fintype α`; the claim becomes `a = b`.",
     r"Let $\alpha$ be a set and let $\alpha$ be finite. We now have to prove that $a = b$."),
    ("rw [Set.sInter_empty]",
     "Replaces the claim `(⋂₀ ∅).Nonempty` by `Set.univ.Nonempty` (a backward step: nothing new is known yet, it now "
     "suffices to prove the new claim).",
     r"It now suffices to prove that $\operatorname{Set.univ}$ is not empty. Here $\operatorname{Set.univ}$ stands for a whole set "
     "or space, which Lean's line does not name."),
    ("change Fin 2 at a",
     "Changes the type of `a` from `Fin (1 + 1)` to `Fin 2`; the claim is unchanged.",
     r"Instead of $a \in \{0, \ldots, 1\}$ there is now $a \in \{0, 1\}$."),
    ("clear x",
     "`x : ℝ` is no longer available; the claim is unchanged.",
     r"No longer available: $x \in \mathbb{R}$."),
    ("subst hx",
     "`x : α`, `hx : x = y` are no longer available; the claim becomes `P y`; the step names the known fact `hx : x = y`.",
     r"No longer available: $x = y$; and $x \in \alpha$. We now have to prove that $P(y)$. This step refers to the known fact "
     "$x = y$."),
    ("rintro ⟨n, rfl⟩",
     "Introduces `n : ℕ`; the `n` here is a new variable, brought in by this step; it is not the earlier `n`; the claim "
     "becomes `p * n = 0`.",
     r"Let $n \in \mathbb{N}$. The $n$ here is new and not the earlier $n$. We now have to prove that $p \cdot n = 0$."),
    ("obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h",
     "Introduces `a b : ℕ`; the `a`, `b` here are new variables, brought in by this step; they are not the earlier ones; the "
     "claim is unchanged.",
     r"This brings in $a, b \in \mathbb{N}$. The $a$ and $b$ here are new and not the earlier ones."),
    ("rename_i x",
     "The earlier `x✝` is now shown as `x`; the claim is the same, now shown as `x < y`.",
     "The earlier `x✝` is now written $x$. The claim is the same, now written $x < y$."),
    ("refine h (fun f hf => ?_) f",
     "Introduces `f : ℕ → ℝ`; adds the known fact `hf : f ∈ s`; the earlier `f` is now shown as `f✝`; the claim reads the "
     "same, `P f`, but is now about the new `f`.",
     r"Let $f : \mathbb{N} \to \mathbb{R}$, and suppose that $f \in s$. The earlier $f$ is now written `f✝`. The claim reads "
     "the same, $P(f)$, but is now about the new $f$."),
    ("rw [mul_comm]",
     "Replaces the claim `a * b = c` by `b * a = c` (a backward step: nothing new is known yet, it now suffices to prove the "
     "new claim).",
     r"It now suffices to prove that $b \cdot a = c$."),
    ("zify",
     "Replaces the claim `a ≤ b` by `↑a ≤ ↑b` (a backward step: nothing new is known yet, it now suffices to prove the new "
     "claim).",
     r"The claim reads the same after this step: $a \le b$."),
    ("refine fun v ↦ ⟨v, ?_⟩",
     "Introduces `v : α`; what is asked for becomes the claim `P v`.",
     r"Let $v \in \alpha$. We now have to prove that $P(v)$."),
    ("intro x",
     "Introduces `x : α`; what is asked for becomes an element of `Set β`.",
     r"Let $x \in \alpha$. To be given now: a subset of $\beta$."),
    ("zero_mul",
     "Replaces what is to be given, an element of `Fin (0 * n)`, by an element of `Fin 0` (a backward step: nothing new is "
     "known yet, it now suffices to do that).",
     r"It is now enough to give an element of $\operatorname{Fin}(0)$."),
    ("exfalso",
     "Replaces what is to be given, an element of `α`, by the claim `False` (a backward step: nothing new is known yet, it "
     "now suffices to do that).",
     "It now suffices to derive a contradiction."),
    ("refine absurd ?_ h",
     "Replaces the claim `False` by an element of `Fintype α`, which is to be given (an object, not the proof of a statement) "
     "(a backward step: nothing new is known yet, it now suffices to do that).",
     r"It is now enough to give the data by which $\alpha$ is finite."),
    ("lhs",
     "Changes what is in focus from `a + b = c` to `a + b`.",
     "The expression in focus, $a + b = c$, becomes $a + b$."),
    ("skip",
     "What is in focus is unchanged.",
     "The expression in focus is unchanged."),
    ("dsimp",
     "No visible change to this goal.",
     "This step changes nothing that can be seen in the claim."),
    ("refine ⟨fun h => ?_, congr_arg _⟩",
     "Adds the known fact `h : a = b`; the claim becomes `n = m`; of the equivalence this leaves the direction from `a = b` "
     "to `n = m`; the other direction, from `n = m` to `a = b`, is proved by this step itself.",
     "Suppose that $a = b$. We now have to prove that $n = m$. That is one direction of the equivalence, and the other one is "
     "proved by this step itself."),
    ("refine ⟨fun h => ?_, fun h ↦ by exact f h⟩",
     "Adds the known fact `h : a = b`; the claim becomes `n = m`; of the equivalence this leaves the direction from `a = b` "
     "to `n = m`; the other direction, from `n = m` to `a = b`, is proved by this step itself. The steps inside it prove the "
     "other direction:",
     "Suppose that $a = b$. We now have to prove that $n = m$. That is one direction of the equivalence. The steps that "
     "follow prove the other direction."),
    ("lia",
     "Proves `n < m` outright; Lean records no intermediate steps for it.",
     "Automatic reasoning proves that $n < m$."),
    ("rfl",
     "Finishes the proof of `0 = 0`.",
     "This proves that $0 = 0$."),
    ("exact foo",
     "The goal Lean labels `inl`: finishes the proof of `a ≤ b`.",
     r"This proves that $a \le b$."),
    ("simp at h",
     "Finishes the proof of `False`; the step names the known fact `hn : n ≠ 0`.",
     r"With $n \ne 0$ at hand, this derives a contradiction from what is known."),
    ("exact h",
     "Finishes the proof of `a ≤ b`; the step names the known fact `h : a ≤ b`.",
     r"What is to be proved is a fact already known: $a \le b$."),
    ("exact hp h",
     "Finishes the proof of `q`; the step names the known facts `hp : p → q`, `h : p`.",
     r"From $p \to q$ and $p$, this proves that $q$."),
    ("simp [hn, hr]",
     "Proves `n * r ≠ 0` outright; Lean records no intermediate steps for it; the step names the known facts `hn : n ≠ 0`, "
     "`hr : 0 < r`.",
     r"With $n \ne 0$ and $0 < r$ at hand, automatic reasoning proves that $n \cdot r \ne 0$."),
    ("exact foo hr hs ht hu",
     "Finishes the proof of `0 < r * s * t * u`; the step names the known facts `hr : 0 < r`, `hs : 0 < s`, `ht : 0 < t`, `hu "
     ": 0 < u`.",
     r"This proves that $0 < r \cdot s \cdot t \cdot u$. This step refers to the known facts $0 < r$, $0 < s$, $0 < t$ and $0 "
     "< u$."),
    ("nlinarith [hr, hs, ht, hu]",
     "Proves `0 < r * s * t * u` outright; Lean records no intermediate steps for it; the step names the known facts `hr : 0 "
     "< r`, `hs : 0 < s`, `ht : 0 < t` and 1 more.",
     r"Automatic reasoning proves that $0 < r \cdot s \cdot t \cdot u$. This step refers to the known facts $0 < r$, $0 < s$, "
     "$0 < t$ and 1 more."),
    ("calc",
     "This block as a whole proves `a < c`. The steps inside it:",
     "This part proves that $a < c$. The details follow."),
    ("use x",
     "Gives the element of `ℝ` that is asked for.",
     r"This gives what is asked for, an element of $\mathbb{R}$."),
    ("classical",
     "This block as a whole gives the element of `α` that is asked for. The steps inside it:",
     r"This gives what is asked for, an element of $\alpha$. The details follow."),
    ("rw [zero_pow]",
     "Finishes the proof of `0 ^ n = 0`, except that a side condition of the rewrite remains to be proved: `n ≠ 0`.",
     "This proves that $0^{n} = 0$, except for what is said next. A side condition of the rewriting remains to be proved: $n "
     r"\ne 0$."),
    ("rwa [div_lt_iff, mul_comm]",
     "Finishes the proof of `a / c < b`, except that 2 side conditions of the rewrite remain to be proved: `c ≠ 0`; `0 < c`, "
     "given `hr : 0 < r`. The steps inside it:",
     r"This proves that $\frac{a}{c} < b$, except for what is said next. 2 side conditions of the rewriting remain to be "
     r"proved: (1) $c \ne 0$; (2) $0 < c$ (given: $0 < r$). The details follow."),
    ("zero_pow",
     "Changes the known fact `h` from `0 ^ n = m` to `0 = m`; the claim is unchanged; a side condition of the rewrite remains "
     "to be proved: `n ≠ 0`.",
     r"The known fact $0^{n} = m$ becomes $0 = m$. A side condition of the rewriting remains to be proved: $n \ne 0$."),
    ("← one_pow",
     "Replaces the claim `x ∣ 1` by `x ∣ 1 ^ ?m.126` (a backward step: nothing new is known yet, it now suffices to prove the "
     "new claim); the rewrite still has to be given an element of `ℕ`.",
     r"It now suffices to prove that `x ∣ 1 ^ ?m.126`. Still to be given for the rewriting: an element of $\mathbb{N}$."),
    ("assumption'",
     "Finishes 2 goals at once: `a ≤ b`; `b ≤ c`.",
     r"This proves 2 claims at once: (1) $a \le b$; (2) $b \le c$."),
    ("all_goals",
     "Finishes 7 goals at once: `b ≠ 0`; `p ≠ 0`; `0 ≤ b`; and 4 more. The steps inside it:",
     r"This proves 7 claims at once: (1) $b \ne 0$; (2) $p \ne 0$; (3) $0 \le b$; and 4 more. The details follow."),
    ("apply add_sub_cancel_right",
     "Finishes 2 goals at once: `a + b - b = a`; to give an element of `ℕ`.",
     r"This settles 2 claims at once: (1) $a + b - b = a$; (2) to give an element of $\mathbb{N}$."),
    ("exacts [Or.inr h, Or.inl h]",
     "Finishes 2 goals at once: `q ∨ p`; `q ∨ p`; the step names the known fact `h` (`p` in goal 1, `q` in goal 2).",
     r"This proves 2 claims at once: (1) $q \lor p$; (2) $q \lor p$. This step refers to a known fact that is $p$ in (1) and "
     "$q$ in (2)."),
    ("·",
     "This block as a whole ends the rewriting of what was in focus, `1 / 2` (its steps are set out separately below).",
     r"This ends the rewriting of the expression in focus, $\frac{1}{2}$. The details are set out separately below."),
    ("exact h",
     "Puts the expression it names in the place of what was in focus, `a + b`.",
     "Another expression takes the place of the one in focus, $a + b$."),
    ("apply le_antisymm",
     "Splits this into 2 goals, each to be proved separately: (1) the goal labelled a: replaces the claim `a = b` by `a ≤ b`; "
     "(2) the goal labelled a: replaces the claim `a = b` by `b ≤ a`.",
     r"It now suffices to prove 2 claims, each separately: (1) $a \le b$; (2) $b \le a$."),
    ("rcases n with - | n",
     "Splits this into 2 goals, each to be proved separately: (1) the goal labelled zero: changes the known fact `h` from `p "
     "n` to `p 0`; `n : ℕ` is no longer available; the claim becomes `p (0 + 1)`; (2) the goal labelled succ: introduces `n : "
     "ℕ`; the `n` here is a new variable, brought in by this case; it is not the earlier `n`; the `h` here is a new fact, "
     "brought in by this case; it is not the earlier `h`; adds the known fact `h : p (n + 1)`; the claim becomes `p (n + 1 + "
     "1)`.",
     "This leaves 2 parts, each to be proved separately. (1) The known fact $p(n)$ becomes $p(0)$; no longer available: $n "
     r"\in \mathbb{N}$; to prove: $p(0 + 1)$. (2) New here: $n \in \mathbb{N}$; known: $p(n + 1)$; the $n$ here is new and not "
     "the earlier $n$; to prove: $p(n + 1 + 1)$."),
    ("by_cases hx : x = y",
     "Splits this into 2 goals, each to be proved separately: (1) the goal labelled pos: adds the known fact `hx : x = y`; "
     "the claim is unchanged; (2) the goal labelled neg: adds the known fact `hx : ¬x = y`; the claim is unchanged.",
     r"This leaves 2 parts, each to be proved separately. (1) Known: $x = y$; the claim is unchanged. (2) Known: $x \ne y$; "
     "the claim is unchanged."),
    ("constructor",
     "Splits this into 2 goals, each to be proved separately: (1) the goal labelled mp: introduces `x : ℕ`; replaces the "
     "claim `p` by an element of `ℕ`; (2) no visible change to this goal.",
     r"This leaves 2 parts, each to be proved separately. (1) New here: $x \in \mathbb{N}$; to be given: an element of "
     r"$\mathbb{N}$. (2) The claim is unchanged."),
    ("rfl",
     "Is run 2 times, on different goals: run 1 (case a): finishes the proof of `0 = 0`; run 2 (case b): finishes the proof "
     "of `1 = 1`.",
     "This is done for 2 goals. (1) This proves that $0 = 0$. (2) This proves that $1 = 1$."),
    ("rfl",
     "Is run 5 times, on different goals: run 1 (case le): finishes the proof of `a ≤ a`; run 2 (case lt): replaces the claim "
     "`a < b` by `¬b ≤ a`; run 3: closes no goal and creates none; run 4: proves `False` outright; Lean records no "
     "intermediate steps for it; the other run is not listed here.",
     r"This is done for 5 goals. (1) This proves that $a \le a$. (2) It now suffices to prove that $\neg (b \le a)$. (3) "
     "Nothing changes. (4) Automatic reasoning derives a contradiction from what is known. The last one is not listed here."),
    # The cases inside the cases have letters, so that no (1) follows a (1).
    ("by_cases h : a ≤ b",
     "Is run 2 times, on different goals: run 1 (case pos): splits this into 2 goals, each to be proved separately: (1) the "
     "goal labelled pos: adds the known fact `h : a ≤ b`; the claim is unchanged; (2) the goal labelled neg: adds the known "
     "fact `hn : n ≠ 0`; the claim is unchanged; run 2 (case neg): splits this into 2 goals, each to be proved separately: "
     "(1) replaces the claim `p` by `0 < r`; (2) replaces the claim `p` by `0 < s`.",
     r"This is done for 2 goals. (1) This leaves 2 parts, each to be proved separately. (a) Known: $a \le b$; the claim is "
     r"unchanged. (b) Known: $n \ne 0$; the claim is unchanged. (2) It now suffices to prove 2 claims, each separately: "
     "(a) $0 < r$; (b) $0 < s$."),
    ("assumption",
     "Is run 6 times, on different goals: run 1: finishes the proof of `p`; run 2: finishes the proof of `q`; the other 4 "
     "runs are not listed here.",
     "This is done for 6 goals. (1) This proves that $p$. (2) This proves that $q$. The other 4 are not listed here."),
    # `repeat` ends on a run that changes nothing.
    ("assumption",
     "Is run 3 times, on different goals: run 1: finishes the proof of `p`; run 2: finishes the proof of `q`; the other run "
     "changes nothing.",
     "This is done for 3 goals. (1) This proves that $p$. (2) This proves that $q$. Nothing changes for the last one."),
    ("assumption",
     "Is run 6 times, on different goals: run 1: finishes the proof of `p`; run 2: finishes the proof of `q`; the other 4 "
     "runs change nothing.",
     "This is done for 6 goals. (1) This proves that $p$. (2) This proves that $q$. Nothing changes for the other 4."),
    ("assumption",
     "Is run 6 times, on different goals: run 1: finishes the proof of `p`; run 2: finishes the proof of `q`; the other 4 "
     "runs, 1 of which changes nothing, are not listed here.",
     "This is done for 6 goals. (1) This proves that $p$. (2) This proves that $q$. The other 4, 1 of which stays as it was, "
     "are not listed here."),
    ("assumption",
     "Is run 6 times, on different goals: run 1: finishes the proof of `p`; run 2: finishes the proof of `q`; the other 4 "
     "runs, 2 of which change nothing, are not listed here.",
     "This is done for 6 goals. (1) This proves that $p$. (2) This proves that $q$. The other 4, 2 of which stay as they "
     "were, are not listed here."),
    ("rwa [h₂]",
     "Is run 2 times, on different goals: run 1: finishes the proof of `r < s`; run 2: finishes the proof of `s < t`; the "
     "step names the known fact `h₂` (`s = a` in run 1, `t = b` in run 2).",
     "This is done for 2 goals. (1) This proves that $r < s$. (2) This proves that $s < t$. This step refers to a known fact "
     "that is $s = a$ in (1) and $t = b$ in (2)."),
    ("·",
     "Is run 2 times, on different goals: run 1 (case zero): this block as a whole proves `a = b`; run 2 (case succ): this "
     "block as a whole proves `b = a` (the steps of every run are set out together, separately below).",
     "This is done for 2 goals. (1) This part proves that $a = b$. (2) This part proves that $b = a$. The details are set out "
     "separately below."),
    ("mul_one",
     "Takes up 2 goals at once (`a - 1 = b * 1`; to give an element of `ℕ`) and leaves 1 in their place (`a - 1 = b`).",
     r"2 claims are taken up at once: (1) $a - 1 = b \cdot 1$; (2) to give an element of $\mathbb{N}$. In their place 1 is "
     "left: (1) $a - 1 = b$."),
    ("replace := foo this",
     "Is run 82 times, each time on the goal the run before left; taken together it changes the known fact `h` from `p 9` to "
     "`p 91`; the claim is unchanged. The steps inside it:",
     "This is done 82 times over. The known fact $p(9)$ becomes $p(91)$. The details follow."),
    ("swap",
     "Reorders the pending goals; it neither closes a goal nor creates one.",
     "What remains to be proved is taken in another order."),
    ("skip",
     "Neither closes a goal nor creates one.",
     "This step changes nothing in what has to be proved."),
    ('trace "x"',
     "Lean records no goals for this step.",
     "What this step does is not recorded."),
    ("1",
     "The expression the calc chain starts from; there is nothing to prove for it.",
     "A chain of relations begins here."),
    ("_ < c := by lia",
     "One link of the calc chain, as the author wrote it; the steps written for it prove `b < c`.",
     "One link of the chain: $b < c$."),
    ("_ < c := h₂",
     "One link of the calc chain, as the author wrote it; it states `b < c`; Lean records no goals for it; the link names the "
     "known fact `h₂ : b ≤ c`.",
     r"One link of the chain: $b < c$. This step refers to the known fact $b \le c$."),
    ("_ < c := by lia",
     "One link of the calc chain, as the author wrote it; Lean records no goals for it.",
     "One link of the chain; what it says is not recorded."),
    ("_ < a + b := foo (by lia)",
     "One link of the calc chain, as the author wrote it; it states `a < a + b`; the steps written inside it prove only `0 < "
     "b`, which the link needs on the way, and not the link itself. The steps inside it:",
     "One link of the chain: $a < a + b$. The steps written for it prove only that $0 < b$, which the link needs on the way. "
     "The details follow."),
    ("_ ≤ b := by gcongr; lia",
     "One link of the calc chain, as the author wrote it; the steps written inside it prove only `a < b`, which the link needs on "
     "the way, and not the link itself (its steps are set out separately below).",
     "One link of the chain. The steps written for it prove only that $a < b$, which the link needs on the way. The details are set "
     "out separately below."),
    ("_ < a + b := foo (by lia) (by lia)",
     "One link of the calc chain, as the author wrote it; it states `a < a + b`; the steps written inside it prove only what "
     "the link needs on the way, and not the link itself (its steps are set out separately below).",
     "One link of the chain: $a < a + b$. The steps written for it prove only what the link needs on the way. The details are "
     "set out separately below."),
    ("h",
     "Replaces the claim `a = c` by `b = c` (a backward step: nothing new is known yet, it now suffices to prove the new "
     "claim); the rule is the known fact `h : a = b`.",
     "Rewriting with $a = b$, it now suffices to prove that $b = c$."),
    ("rw [h, hx]",
     "Replaces the claim `a = x` by `b = y` (a backward step: nothing new is known yet, it now suffices to prove the new "
     "claim); the step names the known facts `h : a = b`, `hx : x = y`. The steps inside it:",
     "With $a = b$ and $x = y$ at hand, it now suffices to prove that $b = y$. The details follow."),
    ("rwa [mul_comm]",
     "This block as a whole proves `a * b ≤ c`; after its rewrites what is left, `b * a ≤ c`, is the known fact `h₂`, and "
     "`rwa` closes it with that. The steps inside it:",
     r"This part proves that $a \cdot b \le c$. After the rewriting, what is left to prove is a fact already known: $b \cdot a "
     r"\le c$. The details follow."),
    ("rwa [mul_comm]",
     "This block as a whole proves `a * b ≤ c`; after its rewrites `rwa` closes what is left, `b * a ≤ c`, with a fact "
     "already known. The steps inside it:",
     r"This part proves that $a \cdot b \le c$. After the rewriting, what is left to prove is a fact already known: $b \cdot a "
     r"\le c$. The details follow."),
    ("contrapose rs",
     "Changes the known fact `rs` from `¬r ∣ s` to `s = 0`; the claim becomes `r ∣ s`; this is a contraposition: the new `rs` "
     "is the negation of the earlier claim and the new claim is the negation of the earlier `rs`; the earlier `rs` is no "
     "longer known.",
     r"This argues by contraposition. Suppose the negation of the claim: $s = 0$. We now have to prove that $r \mid s$. That "
     r"is the negation of what was known, $\neg (r \mid s)$."),
    ("contrapose! h₂",
     "Changes the known fact `h₂` from `b < c` to `d ≤ a`; the claim becomes `c ≤ b`; this is a contraposition: the new `h₂` "
     "is the negation of the earlier claim and the new claim is the negation of the earlier `h₂` (both in simplified form).",
     r"This argues by contraposition. Suppose the negation of the claim, simplified: $d \le a$. We now have to prove that $c "
     r"\le b$. That is the negation of what was known, $b < c$, simplified."),
    ("contrapose! h₂ with hx",
     "Introduces `x : ℕ`; changes the known fact `h₂` from `b < c` to `d ≤ a`; the claim becomes `c ≤ b`; this is a "
     "contraposition: the new `h₂` is the negation of the earlier claim and the new claim is the negation of the earlier `h₂` "
     "(both in simplified form).",
     r"This brings in $x \in \mathbb{N}$. The known fact $b < c$ becomes $d \le a$. We now have to prove that $c \le b$. This "
     "argues by contraposition: the new fact is the negation of the earlier claim, and the new claim is the negation of the "
     "earlier fact, both simplified."),
    ("apply ack_pos",
     "Finishes the proof of `0 < a`; `ack_pos` here is the theorem being proved itself, used on other values (a recursive "
     "use).",
     "This proves that $0 < a$. The theorem itself is used here, for other values."),
    ("induction h with",
     "This block as a whole proves `a ≤ b`; the induction is over the known fact `h : a ≤ b` itself (over the ways Lean's "
     "definition lets that fact hold), not over a variable. The steps inside it:",
     r"This part proves that $a \le b$. The induction is on the ways in which $a \le b$ can hold, and not on a variable. The "
     "details follow."),
    ("induction h using Nat.le_induction with",  # this rule has cases of its own
     "This block as a whole proves `a ≤ b`; the induction is over the known fact `h : a ≤ b` itself (by the cases of the rule "
     "`Nat.le_induction`), not over a variable. The steps inside it:",
     r"This part proves that $a \le b$. The induction is on the known fact $a \le b$, by a rule for facts of this kind, and not "
     "on a variable. The details follow."),
    ("·",
     "This block as a whole proves `a ≤ b`; what was left open in this claim has been filled in since (its steps are set out "
     "separately below).",
     r"This part proves that $a \le b$. What was left open in this claim has been filled in since. The details are set out "
     "separately below."),
    ("have : 0 < n :=",
     "Adds the known fact `this : 0 < n`; the claim is unchanged. The steps inside it prove that fact:",
     "We now know that $0 < n$. The steps that follow prove this fact."),
    ("exact ext fun k ↦",
     "This block as a whole proves `f = g`. The steps inside it prove only `f k = g k`, which the step needs on the way; they "
     "follow.",
     "This part proves that $f = g$. The steps that follow prove only what is needed on the way: $f(k) = g(k)$."),
    ("suffices a = b",
     "Replaces the claim `p` by `a = b` (a backward step: nothing new is known yet, it now suffices to prove the new claim). "
     "The steps inside it prove the earlier claim `p` from the new one, which is why the new one is enough:",
     "It now suffices to prove that $a = b$. The steps that follow prove the earlier claim, $p$, from the new one, which is "
     "why the new one is enough."),
    ("conv_rhs =>",
     "Replaces the claim `a = b * 1` by `a = b` (a backward step: nothing new is known yet, it now suffices to prove the new "
     "claim). The steps inside it rewrite a part of the claim: what they work on is an expression in focus, not a claim:",
     "It now suffices to prove that $a = b$. The steps that follow rewrite a part of the claim."),
    ("conv_lhs at h =>",
     "Changes the known fact `h` from `a * 1 = b` to `a = b`; the claim is unchanged. The steps inside it rewrite a part of "
     "the known fact `h`: what they work on is an expression in focus, not a claim:",
     r"The known fact $a \cdot 1 = b$ becomes $a = b$. The steps that follow rewrite a part of a known fact."),
    ("match k with",
     "This block as a whole proves `p k`. The steps inside it prove the claim in the case of the one pattern written, `p (k + "
     "1)` (a name in the pattern is a new variable, even where it repeats an earlier one):",
     "This part proves that $p(k)$. The steps that follow prove the claim in the one case there is, $p(k + 1)$; the variables "
     "of that case are new, even where they have the name of an earlier one."),
    ("simp",
     "Proves `2 ≠ 0` outright; Lean records no intermediate steps for it. Notation: `2 ≠ 0` is a statement about elements of "
     "`K`, not about ordinary numbers.",
     r"Automatic reasoning proves that $2 \ne 0$. Notation: $2 \ne 0$ is a statement about elements of $K$, not about ordinary "
     "numbers."),
    ("rw [Nat.div_le_iff]",
     "Replaces the claim `a / 2 ≤ b` by `a ≤ b * 2 + 1` (a backward step: nothing new is known yet, it now suffices to prove "
     "the new claim). Notation: A `/` between natural numbers, here and below, rounds down (`7 / 2 = 3`).",
     r"It now suffices to prove that $a \le b \cdot 2 + 1$. Notation: Division of natural numbers rounds down, here and below, "
     "also where it is written as a fraction: $7 / 2$ is $3$."),
    ("exact foo",
     "Finishes the proof of `Foo.bar%2 a`.",
     "This proves that `Foo.bar%2 a`."),
])
def test_a_line_about_a_step_in_words(lean, line, words):
    assert said(line, lean) == words


@pytest.mark.parametrize("line", [
    "Does something new to `a ≤ b`.",
    "Finishes the proof of `a ≤ b`; and a word that no one knows.",
    "Finishes the proof of `a ≤ b`. The steps inside it do what they like.",
    "Finishes 2 goals at once: `a ≤ b`; something else.",
    # Fewer goals than it says there are: a line that was read wrongly.
    "Splits this into 3 goals, each to be proved separately: (1) replaces the claim `p` by `q`; (2) replaces the claim `p` by `r`.",
    "Is run 3 times, on different goals: run 1: finishes the proof of `a = a`; run 2: finishes the proof of `b = b`.",
])
def test_of_a_wording_that_is_not_known_nothing_is_said(line):
    assert said(line, "exact foo") == ""


def recorded(name):
    packed = FIXTURES / f"{name}.trace.json.gz"
    trace = gzip.decompress(packed.read_bytes()).decode("utf-8") if packed.exists() else (FIXTURES / f"{name}.trace.json").read_text(encoding="utf-8")
    source = FIXTURES / f"{name}.lean"
    source = source if source.exists() else FIXTURES.parent.parent / "examples" / f"{name}.lean"
    return build_document(json.loads(trace), source.read_text(encoding="utf-8"))


@pytest.mark.parametrize("name", ["Patterns", "Names", "Principles", "Kinds", "Rests", "MathlibBasics", "Imo1964Q1"])
def test_every_step_of_a_recorded_proof_is_said_and_none_of_the_exact_wording_is_left(name):
    # A wording that is changed in `model` and not in `steps` shows here.
    doc = recorded(name)
    left = re.compile(r"[Tt]he claim becomes|goal labelled|[Ii]ntroduces|[Aa]dds the known|backward step|[Tt]he step names|this block|[Rr]un \d")
    told = 0
    for thm in (t for t in doc.theorems if t.root and t.status == "verified"):
        for sub in thm.subproofs():
            sh = sheet(thm, sub, doc.consts)
            for n in sh.step_lines():
                words, line = _step_in_words(sh, n), sh.lines[n - 1]["text"]
                assert words, (thm.name, line)
                assert not left.search(re.sub(r"`[^`]*`", "", words)), (line, words)
                assert words[0].isupper() or words[0] in "`$0123456789“", words
                assert words.endswith(".") and ".." not in re.sub(r"\$[^$]*\$|`[^`]*`", "", words), words
                assert words.count("$") % 2 == 0 and words.count("`") % 2 == 0, words
                told += 1
    assert told


def test_what_was_there_is_not_said_to_be_brought_in_with_a_structure_on_it():
    # `cases A` splits a lattice α into its parts: what is new is the structure, α was there from the start.
    assert said("Introduces `U : UniformSpace α`; the claim is unchanged.", "obtain ⟨U⟩ := h") == r"New here: $\alpha$ is a uniform space."
    assert said("Introduces `x : α`, `U : UniformSpace α`; the claim is unchanged.", "obtain ⟨x, U⟩ := h") == (
        r"New here: $x \in \alpha$; and $\alpha$ is a uniform space.")
    assert said("Introduces `s t : Set α`, `f : α → β`; the claim is unchanged.", "obtain ⟨s, t, f⟩ := h") == (
        r"This brings in $s$ and $t$, subsets of $\alpha$; and $f : \alpha \to \beta$.")
    assert said("Introduces `inv : Invertible d`; the claim becomes `y = x`.", "rintro ⟨inv, rfl⟩") == (
        "New here: $d$ is invertible. We now have to prove that $y = x$.")


def test_a_line_that_no_sentence_speaks_for_is_said_in_words_and_a_learner_of_lean_is_shown_the_line():
    doc = recorded("Patterns")
    thm = next(t for t in doc.theorems if t.name == "pos_of_ne_zero'")
    sh = sheet(thm, thm.root, doc.consts)
    n = next(n for n in sh.step_lines() if not states_anew(sh.lines[n - 1]["text"]))
    shown = {a: _stand_in(sh, n, a) for a in AUDIENCES}
    for item in shown.values():  # Lean's line stays with it: a click on the sentence shows that
        assert item["exact"] and item["text"] == sh.lines[n - 1]["text"] and item["lean"] == sh.lines[n - 1]["lean"]
    assert "said" not in shown["lean_learner"]
    assert shown["mathematician"]["said"] == shown["undergraduate"]["said"] != ""
    # What a step assumes is always said by fixed code, so it does not stand in for a sentence of the model.
    n = next(n for n in sh.step_lines() if "contraposition" in sh.lines[n - 1]["text"])
    shown = {a: _stand_in(sh, n, a) for a in AUDIENCES}
    assert shown["lean_learner"]["exact"] and shown["mathematician"] == shown["undergraduate"] and "exact" not in shown["mathematician"]
    assert shown["mathematician"]["fixed"] and shown["mathematician"]["text"].startswith(
        "This argues by contraposition. Suppose the negation of the claim")


@pytest.mark.parametrize("line, anew", [
    ("Introduces `x : ℕ`; adds the known fact `h : 0 < x`; the claim becomes `x ≠ 0`.", True),
    ("Introduces `t : Set α := s ∩ u`; the claim is unchanged.", True),
    ("Case `inl`: introduces `y : β`; the claim is unchanged.", True),
    ("(inside the step of line 3) Adds the known fact `h : p`; the claim becomes `q`.", True),
    ("Splits this into 2 goals, each to be proved separately: (1) replaces the claim `p ∧ q` by `p`; (2) replaces the claim `p ∧ q` by `q`.", True),
    ("Is run 2 times, on different goals: run 1 (case inl): splits this into 2 goals, each to be proved separately: (1) the claim is unchanged; (2) the claim is unchanged; run 2 (case inr): finishes the proof of `p`.", True),
    ("Adds the known fact `h : 0 < x`; the claim is unchanged.", False),
    ("Replaces the claim `p` by `q` (a backward step: nothing new is known yet, it now suffices to prove the new claim).", False),
    ("Changes the known fact `h` from `a = b` to `b = a`; the claim is unchanged.", False),
    ("Finishes the proof of `p`; the step names the known fact `introduces : p`.", False),
])
def test_which_steps_say_what_is_given_and_to_be_proved(line, anew):
    assert states_anew(line) == anew


def test_lines_that_were_saved_as_they_stand_are_put_into_words_when_a_reading_is_opened():
    doc = recorded("Patterns")
    thm = next(t for t in doc.theorems if t.name == "pos_of_ne_zero'")
    sh = sheet(thm, thm.root, doc.consts)
    items = {a: [_stand_in(sh, n, a) for n in range(1, len(sh.lines) + 1)] for a in AUDIENCES}
    old = {"subproofs": {thm.root.id: {"title": "", **{a: [{k: v for k, v in i.items() if k != "said"} for i in items[a]] for a in AUDIENCES}}},
           "findings": [{"item": n, "problem": "vague", "source": "rule", "subproof": thm.root.id, "audience": "mathematician"} for n in (2, 3)]}
    assert len(sh.lines) == 3
    new = brought_up_to_date(json.loads(json.dumps(old)), thm, doc.consts)
    for a in AUDIENCES:
        assert new["subproofs"][thm.root.id][a] == items[a]
        assert any("said" in i for i in items[a]) == (a != "lean_learner")
    # Line 2 makes an assumption, which fixed code always says: what was noted of the sentence for it is of no more use.
    assert states_anew(sh.lines[1]["text"]) and not states_anew(sh.lines[2]["text"])
    assert new["findings"] == old["findings"][1:]
    assert brought_up_to_date(json.loads(json.dumps(new)), thm, doc.consts) == new


def test_the_name_of_a_structure_is_told_only_where_the_reader_sees_it_again():
    """Of `the earlier `this` is now shown as `this✝`` nothing is said where `this` was a fact: so "(this is written
    this)" would speak of a name that comes up nowhere."""
    line = "Introduces `this : LinearOrder ↑s := ⋯.linearOrder`; the earlier `this` is now shown as `this✝`; the claim is unchanged."
    assert said(line, "letI := hs.linearOrder") == r"New here: $s$ is linearly ordered, given by $\operatorname{linearOrder}(\cdots)$."
    line = "Introduces `m : Module α ↑s := Module.compHom (↑s) f`; the earlier `m` is now shown as `m'`; the claim is unchanged."
    assert said(line, "letI m := Module.compHom s f") == (
        r"New here: $s$ is a module over $\alpha$ (this is written $m$), given by $\operatorname{Module.compHom}(s, f)$. "
        "The earlier $m$ is now written $m'$.")


def test_what_a_structure_is_given_by_is_not_said_to_be_the_statement():
    said_ = lambda kind, value: said(f"Introduces `d : {kind} := {value}`; the claim is unchanged.", "let d := foo")
    assert said_("Fintype α", "Fintype.ofFinite α").startswith(r"New here: a finite set that contains every element of $\alpha$, namely ")
    assert said_("DecidableEq α", "Classical.decEq α").startswith(r"New here: equality in $\alpha$ is decidable, given by ")
    assert said_("Inhabited α", "⟨x⟩") == r"New here: $\alpha$ has a chosen element, namely $x$."
    assert said_("Inhabited α", "Classical.inhabited_of_nonempty h").startswith(r"New here: $\alpha$ has a chosen element, given by ")


def test_a_known_fact_that_is_taken_down_once_more():
    line = "Adds the known fact `k : a ≤ b`; the claim is unchanged; the step names the known fact `h : a ≤ b`."
    assert said(line, "have k := h") == r"The known fact $a \le b$ is noted a second time."
    # The same on paper and not the same in Lean: then it is said what tells them apart.
    line = "Adds the known fact `k : ↑a ≤ ↑b`; the claim is unchanged; the step names the known fact `h : a ≤ b`."
    assert said(line, "have k := mod_cast h") == r"From $a \le b$, we now know that $a \le b$." + APART + "`a ≤ b` and `↑a ≤ ↑b`."
