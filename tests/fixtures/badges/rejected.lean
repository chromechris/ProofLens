theorem rejected (n : Nat) : n + 0 = n := by exact no_such_lemma n
-- want: error
theorem uses_rejected (n : Nat) : n + 0 = n := by exact rejected n
-- want: on rejected
theorem wrong_type (n : Nat) : n < n + 1 := by exact Nat.le_refl n
-- want: error
theorem uses_wrong (n : Nat) : n < n + 1 := by exact wrong_type n
-- want: on wrong_type
theorem circular (n : Nat) : n = n + 0 := by exact circular n
-- want: error
theorem uses_circular (n : Nat) : n = n + 0 := by exact circular n
-- want: on circular
theorem next_to_it (n : Nat) : n + 0 = n := by rfl
-- want: ok
theorem mentions_only (n : Nat) : n + 0 = n := by
  -- rejected would do as well
  rfl
-- want: ok
theorem unsolved (p q : Prop) (h : p) : p ∧ q := by constructor; exact h
-- want: error
theorem uses_unsolved (p : Prop) (h : p) : p := by exact (unsolved p True h).1
-- want: on unsolved
theorem tried (n : Nat) : n + 0 = n := by first | exact rejected2 n | rfl
-- want: ok
theorem tried_gap (n : Nat) : n + 0 = n := by first | rfl | sorry
-- want: ok
theorem in_have (n : Nat) : n + 0 = n := by
  have _unused := rejected n
  rfl
-- want: on rejected
