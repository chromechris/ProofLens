import Mathlib.Tactic

/-!
Small proofs with steps that the Exact reading once described loosely. Each was met
in a proof from Mathlib that ProofLens had not been tried on before.
-/

/-- `contrapose!` swaps a fact and the claim for each other's negations. -/
theorem pos_of_ne_zero' (x : ℕ) (h : x ≠ 0) : 0 < x := by
  contrapose! h
  omega

/-- `rwa` closes what its rewrites leave with a fact already known. -/
theorem eq_of_add (a b : ℕ) (hab : a + b = b) (hba : b + a = a) : a = b := by
  rwa [← hba, Nat.add_comm]

/-- A pattern that reuses the name of the variable it replaces. -/
theorem two_le_double (n : ℕ) (hn : 2 ≤ n) : 2 ≤ n + n := by
  rcases Nat.exists_eq_add_of_le hn with ⟨n, rfl⟩
  omega

/-- The case of an induction brings in a new `k`, after an `intro k`. -/
theorem le_self_add_all : ∀ k n : ℕ, k ≤ k + n := by
  intro k
  induction k with
  | zero =>
    intro n
    omega
  | succ k ih =>
    intro n
    omega

/-- A calc chain that sets out from a bare term. -/
theorem le_succ_of_le' (a b : ℕ) (h : a ≤ b) : a ≤ b + 1 := by
  calc a
    _ ≤ b := h
    _ ≤ b + 1 := Nat.le_succ b

/-- A calc link whose tactic block proves only an argument of the lemma it uses. -/
theorem lt_add_pos' (a b : ℕ) (h : 0 < b) : a < a + b + 0 := by
  calc a
    _ < a + b := Nat.lt_add_of_pos_right (by omega)
    _ = a + b + 0 := rfl

/-- A definition with a tactic block inside it. -/
def twoPos : { n : ℕ // 0 < n } := ⟨2, by decide⟩

open Nat in
/-- A tactic proof that follows `open ... in`. -/
theorem succ_pos'' (n : ℕ) : 0 < succ n := by
  omega

/-- Integer division, which rounds; and a hypothesis whose name has underscores. -/
theorem int_div_le (a : ℤ) (h_non_neg : 0 ≤ a) : a / 2 ≤ a := by
  have h2 : a / 2 * 2 ≤ a := Int.ediv_mul_le a (by decide)
  omega

/-- `suffices`: the block derives the old claim from the new one. -/
theorem le_of_double (a b : ℕ) (h : a + a ≤ b + b) : a ≤ b := by
  suffices h2 : 2 * a ≤ 2 * b by omega
  omega

/-- A goal that asks for an object, not for a proof: a bijection. -/
def twoToTwo : Fin 2 ≃ Fin 2 := by
  apply Equiv.symm
  exact Equiv.refl _

/-- A step that turns a statement into a request for a bijection. -/
theorem card_eq_card' : Fintype.card (Fin 2) = Fintype.card (Fin 2) := by
  apply Fintype.card_congr
  exact Equiv.refl _

/-- A calc link justified by a term: only the link itself has the subtraction. -/
theorem lt_succ_via_pred (n k : ℕ) (h : k < n) : k < n + 1 := by
  calc k
    _ ≤ n - 1 := Nat.le_sub_one_of_lt h
    _ < n + 1 := by omega

/-- One formula with a division that rounds and one that does not. -/
theorem floor_half (n : ℤ) (h : ⌊(n : ℚ) / 2⌋ = n / 2) : ⌊(n : ℚ) / 2⌋ = n / 2 := by
  exact h

/-- One step on two goals, in which the fact of one name says different things. -/
theorem or_swap' (p q : Prop) (h : p ∨ q) : q ∨ p := by
  rcases h with h | h
  exacts [Or.inr h, Or.inl h]

/-- A step repeated on the goal it left. -/
theorem mem_last (x : ℕ) : x ∈ ({1, 2, 3, x} : Set ℕ) := by
  iterate 3 apply Or.inr
  exact rfl

/-- Lean renumbers its own names when a new variable takes an old one's place. -/
theorem ne_nil_of_length_eq (l1 l2 : List ℕ) (h : l1.length = l2.length) (hl : l1 ≠ []) :
    l2 ≠ [] := by
  cases l1
  · exact absurd rfl hl
  · cases l2
    · simp at h
    · simp

/-- A step whose inner steps prove one piece of its goal. -/
theorem exists_pair (n : ℕ) (h : 0 < n) : ∃ m k : ℕ, m < n ∧ k = m + 0 := by
  exact ⟨0, 0, h, by
    show 0 = 0 + 0
    rfl⟩

/-- `suffices ... from`: the term after `from` names what is known. -/
theorem eq_zero_of_bounds (f : ℕ → ℕ) (hpos : ∀ x, 0 ≤ f x) (hnp : ∀ x, f x ≤ 0) : f 0 = 0 := by
  suffices 0 ≤ f 0 from le_antisymm (hnp 0) this
  exact hpos 0

/-- `conv`: the steps inside rewrite a part of the claim and prove nothing by themselves. -/
theorem conv_lhs_example (a b : ℕ) (h : b = a) : a + 0 = b := by
  conv_lhs => rw [Nat.add_zero]
  exact h.symm

/-- `conv` with a move of the focus before the rewrite. -/
theorem conv_enter_example (a b c : ℕ) (h : b = c) : a + b = a + c := by
  conv =>
    enter [1, 2]
    rw [h]

/-- A fact that binds an `x` of its own is not changed when the free `x` is shadowed. -/
theorem shadow_example (x : ℕ) (hf : ∀ x : ℕ, 0 ≤ x) (h : 0 < x) : ∀ y : ℕ, 0 ≤ y := by
  intro x
  exact hf x

/-- A step run again until it fails: the last run changes nothing. -/
theorem repeat_example (a b : ℕ) (h : a = b) : a + 0 + 0 = b := by
  repeat rw [Nat.add_zero]
  exact h

/-- One direction left open, the other proved inside the step. -/
theorem iff_example (p q : Prop) (hpq : p → q) (hqp : q → p) : p ↔ q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by exact hqp h⟩
  exact hpq h

/-- `intro` with several names is one step, and `case inl h =>` gives a fact its name. -/
theorem case_rename (p q : Prop) : p ∨ q → (p → q) → q := by
  intro hpq hp
  rcases hpq with _ | _
  case inl h => exact hp h
  case inr h => exact h

/-- A block of tactics written inside one of several rules of a rewrite. -/
theorem rw_block_in_a_rule (a b c : ℕ) (h : a = b) (hc : 0 < c) : a * c / c = b := by
  rw [Nat.mul_div_cancel a (by omega), h]

/-- The same in the only rule. -/
theorem rw_block_in_the_only_rule (a b c : ℕ) (h : a = b) (hc : 0 < c) : a * c / c = b := by
  rw [Nat.mul_div_cancel a (by omega)]
  exact h

/-- And in the other tactics that rewrite. -/
theorem rwa_block_in_a_rule (a b c : ℕ) (h : a * c / c = b) (hc : 0 < c) : a = b := by
  rwa [Nat.mul_div_cancel a (by omega)] at h

theorem nth_rw_block_in_a_rule (a b c : ℕ) (h : a = b) (hc : 0 < c) : a * c / c = b := by
  nth_rw 1 [Nat.mul_div_cancel a (by omega)]
  exact h

theorem simp_rw_block_in_a_rule (a b c : ℕ) (h : a = b) (hc : 0 < c) : a * c / c = b := by
  simp_rw [Nat.mul_div_cancel a (by omega : 0 < c)]
  exact h

theorem grw_block_in_a_rule (a b c : ℕ) (h : 0 < c → a ≤ b) (hc : 0 < c) : a + 1 ≤ b + 1 := by
  grw [h (by omega)]

/-- What a rule of `grw` asks for is left as a goal of its own. -/
theorem grw_condition (a b c : ℕ) (h : 0 < c → a ≤ b) (hc : 0 < c) : a + 1 ≤ b + 1 := by
  grw [h]
  exact hc

/-- A rewrite in a part of a known fact. -/
theorem conv_at_example (a b c : ℕ) (h : a * c / c = b) (hc : 0 < c) : b = a := by
  conv_lhs at h => rw [Nat.mul_div_cancel a (by omega)]
  exact h.symm

/-- A step that leaves a place open, which a step on another goal fills. -/
theorem open_place (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  apply le_trans
  swap
  · exact h2
  · have h3 := h1
    exact h3

theorem open_place_in_a_row (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  apply le_trans
  rotate_left
  exact h2
  have h3 := h1
  exact h3

/-- A condition with variables and facts of its own. -/
theorem condition_with_variables (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, f i = g i) :
    ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range n, g i := by
  rw [Finset.sum_congr rfl fun i hi ↦ ?_]
  exact h i (Finset.mem_range.mp hi)

/-- A rewrite whose rule still has to be given a number. -/
theorem still_to_be_given (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, f x = 2) : ∑ x ∈ s, f x = s.card * 2 := by
  rw [Finset.sum_const_nat]
  exact h

/-- Patterns after `intro` and `with` are names, not steps. -/
theorem intro_pattern (p : ℕ → Prop) : ∀ k : ℕ, (∃ u, p u ∧ k < u) → ∃ v, k < v := by
  intro k ⟨u, hu, hk⟩
  exact ⟨u, hk⟩

theorem eventually_pattern (f : ℕ → ℕ) (h : ∀ᶠ x in Filter.atTop, 0 < f x) : ∀ᶠ x in Filter.atTop, f x ≠ 0 := by
  filter_upwards [h] with x (hx : 0 < f x)
  exact hx.ne'

/-- A tactic run on many goals: what it leaves is written out for the first four. -/
theorem many_runs (p : ℕ → ℕ → Prop) (h : ∀ i x, p i x) :
    (∀ x, p 0 x) ∧ (∀ x, p 1 x) ∧ (∀ x, p 2 x) ∧ (∀ x, p 3 x) ∧ (∀ x, p 4 x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals intro x
  · exact h 0 x
  · exact h 1 x
  · exact h 2 x
  · exact h 3 x
  · exact h 4 x
