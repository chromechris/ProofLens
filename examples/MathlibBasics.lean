import Mathlib

/-!
Sample proofs for ProofLens that use Mathlib.

Undergraduate-level statements about real numbers, integers, sets and functions,
chosen to exercise the things Mathlib proofs rely on: stronger automation
(`ring`, `linarith`, `nlinarith`, `positivity`), `calc` chains, and proofs by
cases and by induction over library definitions.
-/

/-- The arithmetic–geometric mean inequality for two real numbers, in the form
`2ab ≤ a² + b²`. -/
theorem two_mul_le_add_sq' (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  have h : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  have expand : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by ring
  rw [expand] at h
  linarith

/-- The square of an even integer is even. -/
theorem even_sq_of_even (n : ℤ) (h : Even n) : Even (n ^ 2) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨2 * k ^ 2, ?_⟩
  rw [hk]
  ring

/-- A set contained in two sets is contained in their intersection. -/
theorem subset_inter' {α : Type} (A B C : Set α) (hB : A ⊆ B) (hC : A ⊆ C) : A ⊆ B ∩ C := by
  intro x hx
  constructor
  · exact hB hx
  · exact hC hx

/-- The composition of two injective functions is injective. -/
theorem injective_comp' {α β γ : Type} {f : α → β} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  intro x y hxy
  apply hf
  apply hg
  exact hxy

/-- The absolute value of a product of two numbers that are each at most 1 in
absolute value is at most 1. -/
theorem abs_mul_le_one (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  calc |x * y| = |x| * |y| := abs_mul x y
    _ ≤ 1 * 1 := by
      apply mul_le_mul hx hy
      · exact abs_nonneg y
      · norm_num
    _ = 1 := by norm_num

/-- The sum of the first `n` odd numbers is `n²`. -/
theorem sum_odd (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The square of a real number is never negative, proved by splitting into the
cases `0 ≤ x` and `x < 0`. -/
theorem sq_nonneg_cases (x : ℝ) : 0 ≤ x ^ 2 := by
  rcases le_or_gt 0 x with h | h
  · positivity
  · have hneg : 0 < -x := by linarith
    have : x ^ 2 = (-x) ^ 2 := by ring
    rw [this]
    positivity
