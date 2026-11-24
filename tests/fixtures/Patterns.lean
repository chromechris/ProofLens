import Mathlib.Tactic

/-!
Small proofs with steps that the Exact reading once described loosely. Each was met
in a proof from Mathlib that ProofLens had not been tried on before.
-/

/-- `contrapose!` swaps a fact and the claim for each other's negations. -/
theorem pos_of_ne_zero' (x : ℕ) (h : x ≠ 0) : 0 < x := by
  contrapose! h
  omega

/-- `rwa` closes what its rewrites leave with a fact already known. -/
theorem eq_of_add (a b : ℕ) (hab : a + b = b) (hba : b + a = a) : a = b := by
  rwa [← hba, Nat.add_comm]

/-- A pattern that reuses the name of the variable it replaces. -/
theorem two_le_double (n : ℕ) (hn : 2 ≤ n) : 2 ≤ n + n := by
  rcases Nat.exists_eq_add_of_le hn with ⟨n, rfl⟩
  omega

/-- The case of an induction brings in a new `k`, after an `intro k`. -/
theorem le_self_add_all : ∀ k n : ℕ, k ≤ k + n := by
  intro k
  induction k with
  | zero =>
    intro n
    omega
  | succ k ih =>
    intro n
    omega

/-- A calc chain that sets out from a bare term. -/
theorem le_succ_of_le' (a b : ℕ) (h : a ≤ b) : a ≤ b + 1 := by
  calc a
    _ ≤ b := h
    _ ≤ b + 1 := Nat.le_succ b

/-- A calc link whose tactic block proves only an argument of the lemma it uses. -/
theorem lt_add_pos' (a b : ℕ) (h : 0 < b) : a < a + b + 0 := by
  calc a
    _ < a + b := Nat.lt_add_of_pos_right (by omega)
    _ = a + b + 0 := rfl

/-- A definition with a tactic block inside it. -/
def twoPos : { n : ℕ // 0 < n } := ⟨2, by decide⟩

open Nat in
/-- A tactic proof that follows `open ... in`. -/
theorem succ_pos'' (n : ℕ) : 0 < succ n := by
  omega

/-- Integer division, which rounds; and a hypothesis whose name has underscores. -/
theorem int_div_le (a : ℤ) (h_non_neg : 0 ≤ a) : a / 2 ≤ a := by
  have h2 : a / 2 * 2 ≤ a := Int.ediv_mul_le a (by decide)
  omega

/-- `suffices`: the block derives the old claim from the new one. -/
theorem le_of_double (a b : ℕ) (h : a + a ≤ b + b) : a ≤ b := by
  suffices h2 : 2 * a ≤ 2 * b by omega
  omega
