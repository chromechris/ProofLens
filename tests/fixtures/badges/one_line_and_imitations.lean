theorem left (n : Nat) : n + 0 = n := by sorry   theorem right (n : Nat) : n + 0 = n := by rfl
theorem sorry_not_sorry (n : Nat) (sorry_unused : n = n) : n + 0 = n := by rfl
-- want: ok
set_option linter.unusedVariables true in
theorem says_sorry (n : Nat) : n + 0 = n := by
  trace "sorry"
  rfl
-- want: ok
theorem two_errors (n : Nat) : n + 0 = n := by
  have a : n = n := nope
  have b : n = n := by sorry
  rfl
-- want: error
