/-!
Sample proofs for ProofLens.

These use only core Lean (no Mathlib), so they check in seconds.
They are chosen to cover the common proof shapes: induction, case splits,
unpacking an existence statement, an intermediate claim, and automation.
-/

/-- Zero is a left identity for addition on the natural numbers. -/
theorem zero_add' (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, ih]

/-- "And" is commutative. -/
theorem and_swap (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  constructor
  · exact h.2
  · exact h.1

/-- The sum of two even numbers is even. -/
theorem even_add_even (a b : Nat) (ha : ∃ k, a = 2 * k) (hb : ∃ k, b = 2 * k) :
    ∃ k, a + b = 2 * k := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  refine ⟨m + n, ?_⟩
  rw [hm, hn, Nat.mul_add]

/-- Adding something on the right keeps an inequality true. -/
theorem le_add_right' (a b c : Nat) (h : a ≤ b) : a ≤ b + c := by
  have hb : b ≤ b + c := Nat.le_add_right b c
  exact Nat.le_trans h hb

/-- The length of two lists joined together is the sum of their lengths. -/
theorem length_append' (xs ys : List Nat) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, ih]
    omega
