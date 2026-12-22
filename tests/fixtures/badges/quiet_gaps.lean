set_option warn.sorry false in
theorem hushed (a b : Nat) : a + b = b + a := by sorry
-- want: sorry
theorem on_hushed (a b : Nat) : a + b = b + a := by exact hushed a b
-- want: on hushed
#guard_msgs (drop warning) in
theorem swallowed (a b : Nat) : a + b = b + a := by sorry
-- want: sorry
#guard_msgs (drop error) in
theorem swallowed_error (n : Nat) : n + 0 = n := by exact nope n
-- want: error
theorem on_swallowed (n : Nat) : n + 0 = n := by exact swallowed_error n
-- want: on swallowed_error
theorem admitted (a b : Nat) : a + b = b + a := by admit
-- want: sorry
theorem by_name (a b : Nat) : a + b = b + a := by exact sorryAx _ false
-- want: sorry
@[simp] theorem magic_simp (n : Nat) : n * 7 = 7 * n := by sorry
-- want: sorry
theorem by_simp (n : Nat) : n * 7 = 7 * n := by simp only [magic_simp]
-- want: on magic_simp
theorem by_simp_silent (n : Nat) (f : Nat → Nat) : f (n * 7) = f (7 * n) := by simp
-- want: on magic_simp
theorem fine_simp (n : Nat) : n + 0 = n := by simp
-- want: ok
mutual
theorem ev : ∀ n : Nat, n = n
  | 0 => by rfl
  | n + 1 => by have := od n; rfl
theorem od : ∀ n : Nat, n = n
  | 0 => by sorry
  | n + 1 => by have := ev n; rfl
end
-- want: sorry
theorem half_term (a b : Nat) : a + b = b + a := (sorry : a + b = b + a)
-- want: sorry
