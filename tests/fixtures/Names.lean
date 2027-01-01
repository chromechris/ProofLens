import Mathlib

/-! Names and facts that change under a proof: small proofs of the kinds that long ones are full of. -/

/-- The case has an `n` of its own, and the parts that follow in it speak of that one. -/
theorem same_letter_again (p : ℕ → Prop) (h0 : p 0) (h : ∀ n, p n → p (n + 1)) (n : ℕ) (hn : 0 < n + 1) :
    p n ∧ 0 < n + 1 := by
  induction' n with n ih
  · have k := h0
    exact ⟨k, hn⟩
  · constructor
    · have h1 := (ih n.succ_pos).1
      exact h n h1
    · have h2 := hn
      exact h2

theorem same_letter_by_a_rule (p : ℕ → Prop) (h : ∀ n, (∀ m < n, p m) → p n) (x : ℕ) : p x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    have k := h x ih
    exact k

/-- The case calls its number and its fact by the names that the theorem has. -/
theorem fact_of_the_same_name (n : ℕ) (hn : 5 ≤ n) : 3 ≤ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have k := ih
    omega

/-- And the names may be Greek. -/
theorem greek_names (p : List ℕ → Prop) (h0 : p []) (h : ∀ a l, p l → p (a :: l)) (α : ℕ) (l : List ℕ) : p (α :: l) := by
  have k : p l := by
    induction l with
    | nil => exact h0
    | cons α l ih =>
      have k := h α l ih
      exact k
  exact h α l k

/-- A variable goes whose type speaks of the old `n`, and there is a new `n` now. -/
theorem gone_in_the_names_of_today (n : ℕ) (x : Fin n) : 0 < n := by
  obtain ⟨n, rfl⟩ : ∃ m : Fin n, m = x := ⟨x, rfl⟩
  exact n.pos

/-- The same with a fact. -/
theorem fact_gone_in_the_names_of_today (k : ℕ) (hk : 2 ≤ k) (h : ∃ m, m + 2 = k) : 0 < k := by
  obtain ⟨k, rfl⟩ := h
  have h2 := hk
  exact k.succ_pos.trans (Nat.lt_succ_self _)

/-- Another thing takes the name of the one it stands for. -/
theorem another_thing (s : Setoid ℕ) : ∀ x : Quotient s, ∃ a, Quotient.mk s a = x := by
  intro x
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  exact ⟨x, rfl⟩

/-- Each case has a fact of its own in the place of the first. -/
theorem fact_of_the_case (n : ℤ) (h : n < 0 ∨ n = 0 ∨ 0 < n) : 0 ≤ n * n := by
  obtain hn | hn := h
  · exact (mul_pos_of_neg_of_neg hn hn).le
  · rcases hn with hn | hn
    · have k := hn
      simp [k]
    · have k := hn
      positivity

/-- `x` and `hx` are the ones from before, for the number that stands in the place of `p` now. -/
theorem of_another_number (p : ℕ) (x : Fin p) (hx : x.val = 0) (h : p = 5 ∨ p = 6) : 0 < p := by
  rcases h with rfl | rfl
  · have k := hx
    exact x.pos
  · have k := hx
    exact x.pos

/-- `rw ... at` takes down what stands behind the fact that it rewrites, and puts it up again: these are the same facts. -/
theorem behind_a_rewrite (a b c d : ℕ) (h : a = b) (h1 : a < c) (h2 : c < d) : b < d ∧ c < d := by
  rw [h] at h1
  constructor
  · have h3 := h1.trans h2
    exact h3
  · have h4 := h2
    exact h4

/-- Lean gives the sum in `h` another letter where there is a `j` already. Nothing about `h` has changed. -/
theorem own_letter (f : ℕ → ℕ → ℕ) (n : ℕ) (h : ∑ j ∈ Finset.range 3, f n j = 0) : ∑ k ∈ Finset.range 3, f n k = 0 := by
  rename' n => j
  have h2 := h
  exact h2

/-- `mul_comm` is another theorem of the same short name, which `simp` is given and does not need. -/
protected theorem Names.mul_comm (a b : ℕ) : a + b = b + a := by
  simp [add_comm, mul_comm]

/-- A proof that comes back to itself, with a word on why it ends. -/
lemma ends_by_itself (p : ℕ → Prop) (h0 : p 0) (h : ∀ n, p n → p (n + 1)) (n : ℕ) : p n := by
  by_cases hn : n = 0
  · exact hn ▸ h0
  have h2 : n - 1 < n := by omega
  have h3 := ends_by_itself p h0 h (n - 1)
  have h4 := h _ h3
  rwa [Nat.sub_add_cancel (by omega)] at h4
termination_by n

lemma ends_with_a_proof (p : ℕ → Prop) (h0 : p 0) (h : ∀ n, p n → p (n + 1)) (n : ℕ) : p n := by
  by_cases hn : n = 0
  · exact hn ▸ h0
  have h3 := ends_with_a_proof p h0 h (n - 1)
  have h4 := h _ h3
  rwa [Nat.sub_add_cancel (by omega)] at h4
termination_by n
decreasing_by omega

/-- There is an `f` already: the note on what a limit is needs another letter. -/
theorem limit_letter (f : ℕ) (u : ℕ → ℝ) (h : Filter.Tendsto u Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => u (n + f)) Filter.atTop (nhds 0) := by
  have k := (Filter.tendsto_add_atTop_iff_nat f).mpr h
  exact k
