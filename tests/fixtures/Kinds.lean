/-! What Lean leaves out when it prints a formula: which numbers an equation is about, and what a
variable after `∃` ranges over. `Kinds.trace.json` is the extractor's record of this file. -/

theorem hidden_number (h : (3 : Fin 5) ^ 2 = -1) (k : (2 : Int) + 2 = 4) : (3 : Fin 5) * 3 = 4 := by
  decide

theorem ranges (n : Nat) : ∃ m k, m = n ∧ k = (0 : Int) := by
  exact ⟨n, 0, rfl, rfl⟩

theorem renamed (n : Nat) : ∃ n y, n = 0 ∧ y = (0 : Int) := by
  exact ⟨0, 0, rfl, rfl⟩

theorem dependent : ∃ (n : Nat) (i : Fin (n + 1)), i.val = n := by
  exact ⟨0, 0, rfl⟩
