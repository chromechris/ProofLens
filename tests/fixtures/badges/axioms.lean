axiom extra : 1 + 1 = 3
axiom native_decide_is_fine : 2 + 2 = 5
theorem direct : 1 + 1 = 3 := by exact extra
-- want: axiom extra
theorem through : 3 = 1 + 1 := by exact direct.symm
-- want: axiom extra
theorem named_like_it : 2 + 2 = 5 := by exact native_decide_is_fine
-- want: axiom native_decide_is_fine
theorem nat_dec : 2 ^ 10 = 1024 := by native_decide
-- want: compiler
theorem on_nat_dec : 1024 = 2 ^ 10 := by exact nat_dec.symm
-- want: compiler
theorem kernel : 2 ^ 10 = 1024 := by decide
-- want: ok
theorem by_propext (p q : Prop) (h : p ↔ q) : p = q := by exact propext h
-- want: ok
theorem by_choice (p : Prop) : p ∨ ¬p := by exact Classical.em p
-- want: ok
theorem by_quot (α : Type) (s : Setoid α) (a b : α) (h : s.r a b) : Quot.mk s.r a = Quot.mk s.r b := by
  exact Quot.sound h
-- want: ok
theorem all_three (f g : Nat → Prop) (h : ∀ n, f n ↔ g n) : f = g := by
  funext n; exact propext (h n)
-- want: ok
theorem gap_d : (1 : Nat) = 1 := by sorry
-- want: sorry
theorem axiom_and_gap : 1 + 1 = 3 ∧ (1 : Nat) = 1 := by exact ⟨extra, gap_d⟩
-- want: on gap_d ; axiom extra
opaque secret : Nat
theorem about_secret : secret = secret := by rfl
-- want: ok
theorem bits (x y : BitVec 8) : x + y = y + x := by exact BitVec.add_comm x y
-- want: ok
