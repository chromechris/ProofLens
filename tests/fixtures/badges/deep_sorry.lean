theorem gap (a b : Nat) : a + b = b + a := by sorry
-- want: sorry
theorem one (a b : Nat) : a + b = b + a := by exact gap a b
-- want: on gap
theorem two (a b : Nat) : a + b = b + a := by exact one a b
-- want: on gap
theorem three (a b : Nat) : a + b = b + a := by rw [two]
-- want: on gap
theorem gap' (p : Prop) (h : p) : p := by
  have k : p := by sorry
  exact k
-- want: sorry
theorem both (a b : Nat) : a + b = b + a ∧ True := by
  constructor
  · exact three a b
  · exact gap' True trivial
-- want: on gap gap'
theorem beside (a b : Nat) : a * b = b * a := by exact Nat.mul_comm a b
-- want: ok
theorem on_beside (a b : Nat) : a * b = b * a := by exact beside a b
-- want: ok
theorem own_and_other (a b : Nat) : a + b = b + a ∧ 1 = 2 := by
  constructor
  · exact two a b
  · sorry
-- want: sorry
