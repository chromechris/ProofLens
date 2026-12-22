@[simp] theorem magic_simp (n : Nat) : n * 7 = 7 * n := by sorry
-- want: sorry
axiom extra : 1 + 1 = 3
class Magma (α : Type) where
  op : α → α → α
  comm : ∀ a b, op a b = op b a
instance : Magma Nat := ⟨fun a b => a + b, by sorry⟩
example (n : Nat) : n * 7 = 7 * n := by exact magic_simp n
-- want: on magic_simp
example (n : Nat) (f : Nat → Nat) : f (n * 7) = f (7 * n) := by simp
-- want: on magic_simp
example (a b : Nat) : Magma.op a b = Magma.op b a := by exact Magma.comm a b
-- want: on instMagmaNat
example (a b : Nat) : Magma.op a b = Magma.op b a := by apply Magma.comm
-- want: on instMagmaNat
example : 1 + 1 = 3 := by exact extra
-- want: axiom extra
example : 1 + 1 = 3 := by have := extra; assumption
-- want: axiom extra
example : 2 ^ 10 = 1024 := by native_decide
-- want: compiler
example (p : Prop) : p ∨ ¬p := by exact Classical.em p
-- want: ok
example (n : Nat) : n + 0 = n := by simp
-- want: ok
example (n : Nat) : n + 0 = n := by first | exact absurd (magic_simp n) (by omega) | rfl
-- want: ok
example (n : Nat) : n + 0 = n := by sorry
-- want: sorry
example (n : Nat) : n + 0 = n := by exact nope n
-- want: error
example (n : Nat) (f : Nat → Nat) : f (n * 7) = f (7 * n) := by grind [magic_simp]
-- want: ok
@[grind =] theorem magic_grind (n : Nat) : n * 9 = 9 * n + 0 := by sorry
-- want: sorry
def odd9 (n : Nat) : Nat := n
@[grind =] theorem odd9_eq (n : Nat) : odd9 n = 5 := by sorry
-- want: sorry
example (n : Nat) : odd9 n = 5 := by grind
-- want: on odd9_eq
