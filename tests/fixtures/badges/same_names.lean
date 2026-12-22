namespace Left
theorem lem (n : Nat) : n + 0 = n := by exact nope n
-- want: error
theorem user (n : Nat) : n + 0 = n := by exact lem n
-- want: on Left.lem
end Left
namespace Right
theorem lem (n : Nat) : n + 0 = n := by rfl
-- want: ok
theorem user (n : Nat) : n + 0 = n := by exact lem n
-- want: ok
end Right
theorem lem (n : Nat) : n + 0 = n := by rfl
-- want: ok
theorem user (n : Nat) : n + 0 = n := by exact lem n
-- want: ok
namespace Priv
private theorem lem (n : Nat) : n + 0 = n := by sorry
-- want: sorry
theorem user (n : Nat) : n + 0 = n := by exact lem n
-- want: on Priv.lem
theorem other (n : Nat) : n + 0 = n := by exact _root_.lem n
-- want: ok
end Priv
namespace Nat
theorem add_zero' (n : Nat) : n + 0 = n := by sorry
-- want: sorry
theorem core_one (n : Nat) : n + 0 = n := by exact Nat.add_zero n
-- want: ok
end Nat
section
open Left in
theorem opened (n : Nat) : n + 0 = n := by exact Left.lem n
-- want: on Left.lem
end
theorem «odd name» (n : Nat) : n + 0 = n := by sorry
-- want: sorry
theorem on_odd (n : Nat) : n + 0 = n := by exact «odd name» n
-- want: on odd name
