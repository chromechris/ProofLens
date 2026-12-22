theorem gap (n : Nat) : n + 0 = n := by sorry
-- want: sorry
mutual
theorem m_first (n : Nat) : n * 0 = 0 := by rfl
theorem m_second (n : Nat) : n + 0 = n := by exact gap n
end
-- want: on gap
#guard_msgs in
theorem guarded (n : Nat) : n + 0 = n := by exact gap n
-- want: on gap
#guard_msgs(drop warning) in
/-- With a comment. -/
@[simp] theorem guarded_doc (n : Nat) : n + 0 = n := by exact gap n
-- want: on gap
open Nat in
set_option maxRecDepth 1000 in
theorem two_ins (n : Nat) : n + 0 = n := by exact gap n
-- want: on gap
variable (k : Nat) in
theorem var_in : k + 0 = k := by exact gap k
-- want: on gap
section
variable {p : Prop} (hp : p)
include hp in
theorem inc_in (n : Nat) : n + 0 = n ∧ p := by exact ⟨gap n, hp⟩
-- want: on gap
end
/-- A comment. -/
theorem doc_only (n : Nat) : n + 0 = n := by exact gap n
-- want: on gap
namespace Q
protected theorem prot (n : Nat) : n + 0 = n := by exact gap n
-- want: on gap
end Q
theorem by_cases_eq : ∀ n : Nat, n + 0 = n
  | 0 => by rfl
  | n + 1 => by exact gap (n + 1)
-- want: on gap
theorem with_where (n : Nat) : n + 0 = n := by exact go n
where
  go (m : Nat) : m + 0 = m := by exact gap m
-- want: on gap
theorem quiet_where (n : Nat) : n + 0 = n ∧ True := by exact ⟨go n, trivial⟩
where
  go (m : Nat) : m + 0 = m := by rfl
-- want: ok
