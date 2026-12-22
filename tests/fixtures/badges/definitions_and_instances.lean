def half (n : Nat) : Nat := sorry
def viaHalf (n : Nat) : Nat := half n + 1
theorem about_half (n : Nat) : half n = half n := by rfl
-- want: on half
theorem about_via (n : Nat) : viaHalf n = viaHalf n := by rfl
-- want: on half
structure Pt where
  x : Nat
  pos : 0 < x
def bad_pt : Pt := ⟨3, by sorry⟩
def good_pt : Pt := ⟨3, by decide⟩
theorem pt_bad : bad_pt.x = 3 := by rfl
-- want: on bad_pt
theorem pt_good : good_pt.x = 3 := by rfl
-- want: ok
class Magma (α : Type) where
  op : α → α → α
  comm : ∀ a b, op a b = op b a
instance : Magma Nat := ⟨fun a b => a + b, by sorry⟩
instance : Magma Bool := ⟨fun a b => a && b, by decide⟩
theorem magma_nat (a b : Nat) : Magma.op a b = Magma.op b a := by exact Magma.comm a b
-- want: on instMagmaNat
theorem magma_bool (a b : Bool) : Magma.op a b = Magma.op b a := by exact Magma.comm a b
-- want: ok
def slow (n : Nat) : Nat := if n = 0 then 0 else slow (n / 2)
  termination_by n
  decreasing_by sorry
theorem about_slow : slow 0 = 0 := by unfold slow; rfl
-- want: on slow
def broken_def : Nat := no_such_thing
theorem about_broken_def : broken_def = broken_def := by rfl
-- want: on broken_def
inductive Tree where
  | leaf
  | node (l r : Tree)
def Tree.size : Tree → Nat
  | .leaf => 1
  | .node l r => l.size + r.size
theorem tree_size : Tree.leaf.size = 1 := by rfl
-- want: ok
partial def spin (n : Nat) : Nat := spin (n + 1)
theorem about_spin (n : Nat) : spin n = spin n := by rfl
-- want: ok
theorem in_where (n : Nat) : n = n := by exact go n
where go (m : Nat) : m = m := by sorry
-- want: sorry
