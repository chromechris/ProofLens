theorem gap (n : Nat) : n + 0 = n := by sorry
-- want: sorry
theorem fine (n : Nat) : n + 0 = n := by rfl
-- want: ok
example (n : Nat) : n + 0 = n := gap n
-- want: on gap
example (n : Nat) : n + 0 = n := fine n
-- want: ok
example : ∀ n : Nat, n + 0 = n
  | 0 => by rfl
  | n + 1 => by exact gap (n + 1)
-- want: on gap
example : ∀ n : Nat, n + 0 = n
  | 0 => rfl
  | n + 1 => gap (n + 1)
-- want: on gap
example (n : Nat) : n + 0 = n := by
  let rec go (m : Nat) : m + 0 = m := by exact gap m
  exact go n
-- want: on gap
example (n : Nat) : n + 0 = n := go n
where go (m : Nat) : m + 0 = m := by exact gap m
-- want: on gap
example (n : Nat) : n + 0 = n := by
  have h : ∀ m : Nat, m + 0 = m := by
    intro m
    exact gap m
  exact h n
-- want: on gap
example (n : Nat) (h : n = 3) : n + 0 = 3 := by
  calc n + 0 = n := by rw [gap]
    _ = 3 := h
-- want: on gap
example (n : Nat) : n + 0 = n := by
  rcases n with _ | k
  · rfl
  · show k + 1 + 0 = k + 1
    simp only [gap]
-- want: on gap
example (a b : Nat) (h : a = b) : a + 0 = b := by
  subst h
  try exact absurd rfl (by decide)
  exact fine _
-- want: ok
example (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ True := by
  refine ⟨?_, ?_, ?_⟩ <;> first | assumption | trivial
-- want: ok
set_option warn.sorry false in
example (n : Nat) : n + 0 = n := by sorry
-- want: sorry
#guard_msgs in
example (n : Nat) : n + 0 = n := by exact gap n
-- want: on gap
example (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact gap (k + 1)
-- want: on gap
/--
error: Tactic `assumption` failed

h : ∀ (n : Nat), 0 ≤ n
⊢ ∀ (n : Int), 0 ≤ n
-/
#guard_msgs in
example (h : ∀ n : Nat, 0 ≤ n) : ∀ n : Int, 0 ≤ n := by
  assumption
-- want: error
example : (fun n : Nat => n + 0) = id := by
  funext n
  exact gap n
-- want: on gap
