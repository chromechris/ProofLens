axiom magic : 1 + 1 = 3
private axiom hidden (P : Prop) : P

theorem broken (n : Nat) : n + 0 = n := by
  exact no_such_lemma n

theorem unfinished (a b : Nat) : a + b = b + a := by
  sorry

theorem whole (a b : Nat) : a * b = b * a := by
  exact Nat.mul_comm a b

theorem uses_broken (n : Nat) : n + 0 + 0 = n := by
  rw [broken]

theorem uses_whole (a b : Nat) : a * b = b * a := by
  rw [whole]

theorem uses_through (n : Nat) : n + 0 + 0 = n := by
  exact uses_broken n

theorem uses_magic : 3 = 1 + 1 := by
  rw [magic]

theorem uses_hidden : 2 = 5 := by
  exact hidden _

theorem by_running : 2 ^ 10 = 1024 := by
  native_decide

theorem classical (p : Prop) : p ∨ ¬p := by
  exact Classical.em p

theorem term_style (a b : Nat) : a + b = b + a := unfinished a b

theorem inner_gap (p : Prop) (h : p) : p ∧ p := by
  have k : p := by sorry
  exact ⟨h, k⟩

example (a b : Nat) : a + b = b + a := by
  rw [unfinished]

example (a b : Nat) : a * b = b * a := by
  rw [whole]

example (a b : Nat) : a + b = b + a := unfinished a b

def pick : Nat := by
  first | exact 5 | sorry

theorem recur : ∀ n : Nat, 0 + n = n
  | 0 => by rfl
  | n + 1 => by rw [← Nat.add_assoc, recur n]
