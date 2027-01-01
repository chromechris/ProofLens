import Mathlib

/-!
Small proofs for each principle that ProofLens names, and beside them proofs that look like one and are
not. Above the steps of each proof stand the headings that ProofLens is to give them: `-- # Proof by cases`,
with a `#` more for one below another. `tests/test_principles.py` compares them with what it does give.
-/

namespace Principles

/-! ### Direct proofs -/

theorem direct_chain (a b c : ℕ) (h : a ≤ b) (hc : b ≤ c) : a ≤ c + 1 := by
  -- # Direct proof
  have h1 : a ≤ c := h.trans hc
  exact Nat.le_succ_of_le h1

theorem direct_calc (a b : ℤ) (h : a = b) : a * 2 + b = 3 * b := by
  -- # Direct proof [by a chain of 2 steps]
  -- # Direct proof
  calc a * 2 + b = b * 2 + b := by rw [h]
    _ = 3 * b := by ring

theorem direct_implication (n : ℤ) : Even n → Even (n * n) := by
  -- # Direct proof [with the witness `k * n`]
  intro h
  obtain ⟨k, hk⟩ := h
  -- # Proof by calculation [by `ring`]
  exact ⟨k * n, by rw [hk]; ring⟩

theorem calc_inside (a b : ℝ) (h : 0 ≤ a) (hb : a ≤ b) : a * a ≤ b * b := by
  -- # Direct proof [it ends in a chain of 2 steps]
  have h1 : a * a ≤ a * b := by
    apply mul_le_mul_of_nonneg_left hb h
  have h2 : a * b ≤ b * b := by
    -- # Direct proof
    apply mul_le_mul_of_nonneg_right hb
    exact h.trans hb
  -- # Direct proof [by a chain of 2 steps]
  calc a * a ≤ a * b := h1
    _ ≤ b * b := h2

theorem chain_of_facts (a b c d : ℕ) (h1 : a = b) (h2 : b < c) (h3 : c ≤ d) : a < d := by
  -- # Direct proof
  have h : a < d := by
    -- # Direct proof [by a chain of 3 steps]
    calc a = b := h1
      _ < c := h2
      _ ≤ d := h3
  exact h

theorem chain_in_a_fact (a b c : ℕ) (h : a = b) (k : b = c) : a = c := by
  -- # Direct proof
  have h1 : a = c := calc
    a = b := h
    _ = c := by
      -- # Direct proof
      rw [k]
  exact h1

theorem chain_exact (a b c : ℕ) (h : a = b) (k : b = c) : a = c := by
  -- # Direct proof
  exact calc
    a = b := h
    _ = c := by rw [k]

theorem in_conv (a b : ℕ) (h : a = b) : ∃ n, n + a = n + b := by
  -- # Existence proof, by construction [the witness is `3`]
  use 3
  conv =>
    lhs
    rw [h]

theorem and_parts (a b : ℕ) (ha : a = 1) (hb : b = 2) : a = 1 ∧ b = 2 := by
  -- # Direct proof
  constructor
  · exact ha
  · exact hb

theorem trans_is_no_case_split (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  -- # Direct proof
  refine _root_.trans (b := b) ?_ ?_
  · exact h1
  · exact h2

-- lattice operations and functions given by recursion argue nothing
theorem lattice (a b : Set ℕ) : a ⊓ b ⊆ a ⊔ b := by
  -- # Direct proof
  have h : a ⊓ b ≤ a := inf_le_left
  exact le_trans h le_sup_left

theorem order_not_lt (a b : ℕ) (h : b ≤ a) : ¬ a < b := by
  -- # Direct proof
  rw [not_lt]
  exact h

-- nobody assumes anything here: that it is not false is a known fact
theorem not_not_known (p : ℕ → Prop) [DecidablePred p] (h : ∃ n, ¬p n) {k : ℕ} (hk : k < Nat.find h) : p k := by
  -- # Direct proof
  apply of_not_not
  exact Nat.find_min h hk

theorem have_without_proof (a b : ℕ) (h : a < b) : a ≤ b + 1 := by
  -- # Direct proof
  have h2 : a ≤ b
  -- # Proof of the fact stated · Direct proof
  · have h3 := h
    exact h3.le
  exact Nat.le_succ_of_le h2

theorem suffices_first (a b : ℕ) (h : a < b) : 2 * a < 2 * b := by
  -- # Direct proof
  suffices h2 : a < b by
    -- # Why that is enough · Automatic proof [`omega` proves what the other steps leave; Lean records no intermediate steps for it]
    have h3 := h2
    omega
  have h4 := h
  exact h4

theorem omega_in_an_argument (a b : ℕ) (h : a < b) (P : ℕ → Prop) (hP : ∀ n, a ≤ n → P n) : P b := by
  -- # Direct proof
  have h2 := h
  exact hP b (by omega)

theorem omega_under_or (a b : ℕ) (h : a < b) : a = 7 ∨ a ≤ b := by
  -- # Direct proof
  have h2 := h
  exact Or.inr (by omega)

theorem cases_unpacking_is_none (p q : Prop) (h : p ∧ q) : p := by
  -- # Direct proof
  cases h with
  | intro hp hq => exact hp

theorem chain_after_a_step (a b c : ℕ) (h : a = b) (k : b = c) : a + 1 = c + 1 := by
  -- # Direct proof [it ends in a chain of 2 steps]
  congr 1
  calc
    -- # Direct proof [by a chain of 2 steps]
    a = b := h
    _ = c := k

theorem by_extensionality (f : ℕ → ℕ) (h : ∀ n, f n = n) : f = id := by
  -- # Direct proof, by extensionality
  funext n
  exact h n

theorem extensionality_and_simp (f : ℕ → ℕ) (h : ∀ n, f n = n) : f = id := by
  -- # Direct proof, by extensionality [`simp` settles what is left]
  ext n
  simp [h]

theorem extensionality_on_the_way (P : (ℕ → ℕ) → Prop) (f g : ℕ → ℕ) (hg : P g) (h : ∀ n, f n = g n) : P f := by
  -- # Direct proof [it comes down to `f = g`, which is shown by extensionality]
  convert hg using 1
  funext n
  exact h n

theorem rewritten_and_settled (a b c : ℕ) (h : a = b) : a + c - c = b := by
  -- # Proof by simplification [by `simp`]
  rw [h]
  simp

theorem rewritten_by_a_lemma (a b c : ℕ) (h : b + a ≤ c) : a + b ≤ c + 1 := by
  -- # Direct proof [by rewriting; `omega` settles what is left]
  rw [Nat.add_comm]
  omega

theorem side_of_a_fact (n : ℕ) (h : 3 ≤ n) : 1 < n := by
  -- # Direct proof
  have h2 := Nat.lt_of_lt_of_le (n := 2) ?_ h
  · exact Nat.lt_of_succ_lt h2
  · decide

theorem side_with_steps (n : ℕ) (h : 3 ≤ n) (h' : n ≠ 0 → 2 < 3) : 1 < n := by
  -- # Direct proof
  have h2 := Nat.lt_of_lt_of_le (h' ?_) h
  · exact Nat.lt_of_succ_lt h2
  -- # Side condition · Direct proof
  · have h3 : 0 < n := Nat.lt_of_lt_of_le (by decide) h
    exact Nat.ne_of_gt h3

theorem side_conditions_together (a b : ℚ) (hb : 0 < b) : a / b = 2 * a / (2 * b) := by
  -- # Direct proof
  rw [div_eq_div_iff]
  · ring
  -- ## Side conditions · Automatic proof [found by `positivity`; Lean records no intermediate steps]
  all_goals positivity

theorem counted_twice (s t : Finset ℕ) (r : ℕ → ℕ → Prop) [∀ a, DecidablePred (r a)] (m n : ℕ)
    (hs : ∀ a ∈ s, (Finset.bipartiteAbove r t a).card = m) (ht : ∀ b ∈ t, (Finset.bipartiteBelow r s b).card = n) :
    s.card * m = t.card * n := by
  -- # Direct proof [it uses double counting]
  exact Finset.card_mul_eq_card_mul r hs ht

def first (p : ℕ → Prop) [DecidablePred p] (h : ∃ n, p n) : ℕ := Nat.find h

-- the least number is there by definition, and the proof takes none
theorem least_by_definition (p : ℕ → Prop) [DecidablePred p] (h : ∃ n, p n) : p (first p h) := by
  -- # Direct proof
  unfold first
  exact Nat.find_spec h

theorem links_with_steps (a b c : ℕ) (h : a = b) (k : b ≤ c) : a + a ≤ 2 * c := by
  -- # Direct proof [by a chain of 3 steps]
  calc
    a + a = 2 * a := by ring
    -- # Direct proof
    _ = 2 * b := by rw [h]
    _ ≤ 2 * c := by
      -- # Automatic proof [`omega` proves what the other steps leave; Lean records no intermediate steps for it]
      have := k
      omega

theorem empty_directly (s t : Set ℕ) (h : s ∩ t = ∅) : t ∩ s ⊆ ∅ := by
  -- # Direct proof
  intro x hx
  rw [← h]
  exact ⟨hx.2, hx.1⟩

theorem assumed_while_introducing (p q r : Prop) (h : p → q → r) : p ∧ q → r := by
  -- # Direct proof
  intro (hpq : p ∧ q)
  exact h hpq.1 hpq.2

theorem rewritten_by_a_rule_with_a_proof (a b : ℕ) (h : a + 1 = b) : (if a < b then a + 1 else 0) = b := by
  -- # Direct proof [by rewriting; `simp` settles what is left]
  rw [if_pos (by omega)]
  simp [h]

/-! ### Found by a tactic -/

theorem automatic (a b : ℕ) (h : a < b) : 2 * a < 2 * b := by
  -- # Automatic proof [found by `omega`; Lean records no intermediate steps]
  omega

theorem omega_shown (a b : ℕ) (h : a < b) : a ≤ b := by
  -- # Automatic proof [`omega` proves what the other steps leave; Lean records no intermediate steps for it]
  have h2 := h
  exact show a ≤ b by omega

theorem headed_by_block (P : ℕ → Prop) (h : ∀ n, 5 < n → P n) (hn : ¬ P 7) : ∀ n : ℕ, n = 3 → n < 5 := by
  -- # Automatic proof [found by `omega`; Lean records no intermediate steps]
  exact fun n hn => by omega

theorem not_trivial {R : Type*} [CommRing R] (x y : R) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by
  -- # Proof by calculation [by `ring`; the case that `R` has at most one element is settled by `nontriviality`]
  nontriviality R
  ring

theorem computation_decide : Nat.gcd 12 18 = 6 := by
  -- # Proof by computation [by `decide`]
  decide

theorem calculation_with_a_side (a : ℤ) (h : a = 2) : (-a) ^ 5 = -32 := by
  -- # Proof by calculation [by `norm_num`]
  norm_num [h, Odd.neg_pow (by decide : Odd 5)]

open CategoryTheory in
theorem by_a_tactic_of_categories {C : Type} [Category.{0} C] {X Y : C} (f : X ⟶ Y) : 𝟙 X ≫ f ≫ 𝟙 Y = f := by
  -- # Automatic proof [found by `cat_disch`; Lean records no intermediate steps]
  cat_disch

theorem an_instance : IsEmpty (Fin 0) := by
  -- # Automatic proof [found by `infer_instance`; Lean records no intermediate steps]
  infer_instance

/-! ### By contradiction -/

theorem contradiction_by_contra (n : ℕ) (h : ¬ n ≤ 3) : 3 < n := by
  -- # Proof by contradiction [assume `hn : ¬3 < n`, and derive a contradiction]
  by_contra hn
  exact h (Nat.le_of_not_lt hn)

theorem contradiction_push (s : Set ℕ) (h : ∀ x ∈ s, x < 5) (h5 : ∀ n, ∃ x ∈ s, n ≤ x) : 1 = 2 := by
  -- # Proof by contradiction [assume `hne : 1 ≠ 2`, and derive a contradiction]
  by_contra! hne
  obtain ⟨x, hx, hle⟩ := h5 5
  have := h x hx
  omega

theorem contradiction_of_negation (n : ℕ) : ¬ (n < n) := by
  -- # Proof by contradiction [the claim denies `h : n < n`: assume it, and derive a contradiction]
  intro h
  exact lt_irrefl n h

theorem contradiction_of_ne (a b : ℕ) (h : a < b) : a ≠ b := by
  -- # Proof by contradiction [the claim denies `a = b`: assume it, and derive a contradiction]
  rintro rfl
  exact lt_irrefl a h

theorem contradiction_no_such : ¬ ∃ n : ℕ, ∀ m : ℕ, m ≤ n := by
  -- # Proof by contradiction [the claim denies `∃ n, ∀ (m : ℕ), m ≤ n`: assume it, and derive a contradiction]
  rintro ⟨n, hn⟩
  have := hn (n + 1)
  omega

theorem contradiction_in_a_term (p : Prop) (h : ¬¬p) : p := by
  -- # Proof by contradiction [assume `¬p`, and derive a contradiction]
  exact by_contra fun hn => h hn

theorem contradiction_by_lemma (p : Prop) (h : ¬¬p) : p := by
  -- # Proof by contradiction [assume `hn : ¬p`, and derive a contradiction]
  apply by_contradiction
  intro hn
  exact h hn

theorem headed_by_contradiction (s : Set ℕ) (h : ∀ x ∈ s, x < 5) : ∀ x ∈ s, x ≠ 7 := by
  -- # Proof by contradiction [the claim comes down to denying `h7 : x = 7`: assume it, and derive a contradiction]
  exact fun x hx => by
    by_contra h7
    have := h x hx
    omega

theorem hidden_negation : Irrational (√2) := by
  -- # Proof by contradiction [the claim denies `h : √2 ∈ Set.range Rat.cast`: assume it, and derive a contradiction]
  intro h
  exact irrational_sqrt_two h

theorem not_exists_form (P : ℕ → Prop) (h : ∀ n, ¬ P n) : ¬ ∃ n, P n := by
  -- # Proof by contradiction [the claim comes down to denying `hn : P n`: assume it, and derive a contradiction]
  push Not
  intro n hn
  exact h n hn

theorem lt_assumed {a b : ℕ} (h : a * 2 < b * 2) : a < b := by
  -- # Proof by contradiction [assume `hba : b ≤ a`, and derive a contradiction]
  apply lt_of_not_ge
  intro hba
  have := Nat.mul_le_mul_right 2 hba
  omega

theorem lt_assumed_in_term {a b : ℕ} (h : a * 2 < b * 2) : a < b := by
  -- # Proof by contradiction [assume `b ≤ a`, and derive a contradiction]
  apply lt_of_not_ge
  exact fun hba => absurd h (Nat.not_lt.mpr (Nat.mul_le_mul_right 2 hba))

theorem becomes_denial (n : ℕ) (h : 0 < n) : (0 : ℕ) < n ∧ n ≠ 0 := by
  -- # Proof by contradiction [the claim comes down to denying `h0 : n = 0`: assume it, and derive a contradiction]
  refine ⟨h, ?_⟩
  intro h0
  omega

-- the claim is first turned into a denial
theorem reduced_denial {n m : ℕ} (h₀ : m ≠ 0) (h : m < n.minFac) : Nat.Coprime n m := by
  -- # Proof by contradiction [the claim comes down to a denial: assume what is denied, and derive a contradiction]
  rw [← not_not (a := n.Coprime m), Nat.Prime.not_coprime_iff_dvd]
  push Not
  exact fun p hp hn hm ↦
    (h.trans_le (Nat.minFac_le_of_dvd hp.two_le hn)).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) hm)

theorem two_denials (n : ℕ) (h : 2 < n) (H : ∀ m, m ≠ 0 → m ≠ 1 → 0 < m) : 0 < n := by
  -- # Proof by contradiction [the claim comes down to 2 denials: assume each time what is denied, and derive a contradiction]
  -- # Proof by contradiction [the claim comes down to 2 denials: assume each time what is denied, and derive a contradiction]
  refine H n ?_ ?_ <;> rintro rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem each_by_contradiction (a b : ℕ) (h : ¬ (b ≤ a ∨ b + 1 ≤ a)) : a < b ∧ a < b + 1 := by
  -- # Proof by contradiction [for each of 2 claims: assume that it is false, and derive a contradiction]
  -- # Proof by contradiction [for each of 2 claims: assume that it is false, and derive a contradiction]
  constructor <;> by_contra hc
  · exact h (.inl (not_lt.mp hc))
  · exact h (.inr (not_lt.mp hc))

theorem long_statement (a b c d e f : ℕ) (h : a = b) (h' : a ≠ b) :
    ¬ (a + b + c + d + e + f = f + e + d + c + b + a ∧ a * b * c * d * e * f = f * e * d * c * b * a ∧ a + b = b + a ∧ c + d = d + c ∧ e = 0) := by
  -- # Proof by contradiction [assume what the claim denies, and derive a contradiction]
  intro _
  exact h' h

theorem preliminaries_first (n : ℕ) (h : n % 2 = 1) : ¬ 2 ∣ n := by
  -- # Direct proof, in preparation
  have h1 : n = 2 * (n / 2) + 1 := by omega
  have h2 : 0 < n := by omega
  -- # Proof by contradiction [the claim denies `hd : 2 ∣ n`: assume it, and derive a contradiction]
  intro hd
  obtain ⟨k, hk⟩ := hd
  omega

theorem two_principles (n : ℕ) : n % 2 = 0 ∨ n % 2 = 1 := by
  -- # Proof by contradiction [assume `h : n % 2 ≠ 0 ∧ n % 2 ≠ 1`, and derive a contradiction]
  by_contra! h
  obtain ⟨h0, h1⟩ := h
  -- ## Proof by cases [`Even n`, or `Odd n`]
  rcases Nat.even_or_odd n with he | ho
  -- ### Case 1 of 2: `Even n` · Derivation of a contradiction
  · exact h0 (Nat.even_iff.mp he)
  -- ### Case 2 of 2: `Odd n` · Derivation of a contradiction
  · exact h1 (Nat.odd_iff.mp ho)

theorem have_by_contradiction (p q : Prop) (h : ¬¬p) (hq : p → q) : q := by
  -- # Direct proof [one step argues by contradiction inside its term]
  have hp : p := by_contra fun hn => h hn
  exact hq hp

theorem inline_negation (a b : ℕ) (h : a < b) (H : a ≠ b → 1 = 2) : 1 = 2 := by
  -- # Direct proof [one step argues by contradiction inside its term]
  have h2 := H
  exact h2 fun he => absurd h (he ▸ lt_irrefl a)

theorem suffices_from (a b : ℕ) (h : a < b) : ¬ b < a := by
  -- # Direct proof [one step argues by contradiction inside its term]
  suffices h2 : a < b from fun h3 => absurd h3 (lt_asymm h2)
  exact h

theorem reduced_first (n : ℕ) (h : ∀ m, m < 5 → m = n → False) : 5 ≤ n := by
  -- # Proof by contradiction [the claim comes down to denying `hn : n < 5`: assume it, and derive a contradiction]
  rw [← not_lt]
  intro hn
  exact h n hn rfl

theorem contradiction_after_a_step (x y : ℝ) (hx : 0 < x) (h : ¬ y ≤ 1) : x < x * y := by
  -- # Proof by contradiction [the claim comes down to `1 < y`: assume `hy : ¬1 < y`, and derive a contradiction]
  refine lt_mul_of_one_lt_right hx ?_
  by_contra hy
  exact h (not_lt.mp hy)

theorem empty_by_contradiction (s t : Set ℕ) (h : ∀ x ∈ s, x ∉ t) : s ∩ t ⊆ ∅ := by
  -- # Proof by contradiction [assume `hx : x ∈ s ∩ t`, and derive a contradiction]
  intro x hx
  exact h x hx.1 hx.2

theorem empty_from_false (s t : Set ℕ) (h : ∀ x ∈ s, x ∉ t) : s ∩ t ⊆ ∅ := by
  -- # Proof by contradiction [assume that the claim is false, and derive a contradiction]
  rintro x ⟨hs, ht⟩
  exact (h x hs ht).elim

theorem empty_as_found (s t : Set ℕ) (h : ∀ x ∈ s, x ∉ t) : s ∩ t ⊆ ∅ := by
  -- # Proof by contradiction [assume that the claim is false, and derive a contradiction]
  rintro x ⟨hs, ht⟩
  simp [h x hs] at ht

theorem empty_by_an_inclusion (s t : Set ℕ) (h : s ∩ t ⊆ ∅) : t ∩ s ⊆ ∅ := by
  -- # Proof by contradiction [assume `hx : x ∈ t ∩ s`, and derive a contradiction]
  intro x hx
  exact h ⟨hx.2, hx.1⟩

/-! ### By contrapositive -/

theorem contrapositive_plain (n : ℤ) : ¬ Even n → ¬ Even (n + 2) := by
  -- # Proof by contrapositive [prove `Even (n + 2) → Even n` instead]
  contrapose
  intro h
  obtain ⟨k, hk⟩ := h
  exact ⟨k - 1, by omega⟩

theorem contrapositive_push (n : ℕ) (h : n * n < 9) : n < 3 := by
  -- # Proof by contrapositive [assume `h : 3 ≤ n`, and prove `9 ≤ n * n`]
  contrapose! h
  nlinarith

theorem contrapositive_after_intro (n : ℤ) : Even (n ^ 2) → Even n := by
  -- # Proof by contrapositive [assume `h : Odd n`, and prove `Odd (n ^ 2)`]
  intro h
  contrapose! h
  exact h.pow

theorem contrapositive_mt (a b : ℕ) (h : a ≤ b → a * a ≤ b * b) : ¬ a * a ≤ b * b → ¬ a ≤ b := by
  -- # Proof by contrapositive [prove `a ≤ b → a * a ≤ b * b` instead]
  refine mt ?_
  exact h

theorem contrapositive_iff (p q : Prop) (h : ¬p ↔ ¬q) : p ↔ q := by
  -- # Proof by contrapositive [prove `¬p ↔ ¬q` instead]
  contrapose
  exact h

theorem odd_square (n : ℕ) : Even (n ^ 2) → Even n := by
  -- # Proof by contrapositive [prove `¬Even n → ¬Even (n ^ 2)` instead]
  contrapose
  simp only [Nat.not_even_iff_odd]
  rintro ⟨k, rfl⟩
  exact ⟨2 * k ^ 2 + 2 * k, by ring⟩

theorem turned_by_rewriting (n : ℕ) : n * n < 9 → n < 3 := by
  -- # Proof by contrapositive [prove `¬n < 3 → ¬n * n < 9` instead]
  rw [← not_imp_not, not_lt, not_lt]
  intro h
  nlinarith

theorem turned_by_a_rule (n : ℕ) : n * n < 9 → n < 3 := by
  -- # Proof by contrapositive [assume `h : ¬n < 3`, and prove `¬n * n < 9`]
  refine not_imp_not.mp fun h => ?_
  rw [not_lt] at h ⊢
  nlinarith

theorem turned_by_a_lemma (n : ℕ) : n * n < 9 → n < 3 := by
  -- # Proof by contrapositive [prove `¬n < 3 → ¬n * n < 9` instead]
  refine Function.mtr ?_
  intro h
  rw [not_lt] at h ⊢
  nlinarith

theorem turned_with_a_denial (a b : ℕ) (h : a = b → a * a = b * b) : a * a ≠ b * b → a ≠ b := by
  -- # Proof by contrapositive [prove `a = b → a * a = b * b` instead]
  rw [ne_eq, ne_eq, not_imp_not]
  exact h

theorem turned_with_a_quantifier (p : ℕ → Prop) (q : Prop) (h : ¬q → ∃ n, ¬p n) : (∀ n, p n) → q := by
  -- # Proof by contrapositive [prove `¬q → ¬∀ (n : ℕ), p n` instead]
  rw [← not_imp_not]
  intro hq
  push Not
  exact h hq

theorem turned_on_both_sides (p q : Prop) (h : ¬p ↔ ¬q) : p ↔ q := by
  -- # Proof by contrapositive [prove `¬p ↔ ¬q` instead]
  rw [← not_iff_not]
  exact h

theorem turned_and_settled (p q : Prop) (h : ¬p ↔ ¬q) : p ↔ q := by
  -- # Direct proof
  rwa [← not_iff_not]

theorem turned_from_side_to_side (p q : Prop) (h : ¬q ↔ p) : ¬p ↔ q := by
  -- # Proof by contrapositive [prove `¬q ↔ p` instead]
  rw [not_iff_comm]
  exact h

theorem contrapositive_of_another (p q r : Prop) (h : ¬ p → r) (hq : q → ¬ r) (hr : ¬ r) : q → p := by
  -- # Proof by contrapositive [the claim comes down to `¬¬p`: assume `hr : ¬p`, and prove `r`]
  intro _
  suffices ¬ ¬ p by exact not_not.mp this
  contrapose hr
  exact h hr

theorem modus_tollens_is_direct (p q : Prop) (h : p → q) (hq : ¬q) : ¬p := by
  -- # Direct proof
  have := h
  exact mt this hq

theorem turned_by_simp (s t : Set ℕ) (f : ℕ → ℕ) (h : ∀ x, f x ∈ t → x ∈ s) (x : ℕ) : x ∈ sᶜ → f x ∈ tᶜ := by
  -- # Proof by contrapositive [prove `f x ∈ t → x ∈ s` instead]
  simp only [Set.mem_compl_iff, not_imp_not]
  exact h x

/-! ### By induction -/

theorem induction_structured (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  -- # Proof by induction on `n`
  induction n with
  -- ## Base case · Proof by simplification [by `simp`]
  | zero => simp
  -- ## Inductive step
  | succ k ih =>
    -- # Inductive step · Proof by calculation [by rewriting, and `ring`]
    rw [Finset.sum_range_succ, ih]
    ring

theorem induction_prime (n : ℕ) : 0 ≤ n * n := by
  -- # Proof by induction on `n`
  induction' n with k ih
  -- ## Base case · Proof by simplification [by `simp`]
  · simp
  -- ## Inductive step
  -- # Inductive step · Automatic proof [`positivity` proves what the other steps leave; Lean records no intermediate steps for it]
  · have := ih
    positivity

theorem induction_after_intro : ∀ n : ℕ, n < 2 ^ n := by
  -- # Proof by induction on `n`
  intro n
  induction n with
  -- # Proof by induction on `n`
  -- ## Base case · Proof by calculation [by `norm_num`]
  | zero => norm_num
  -- ## Inductive step
  | succ k ih =>
    -- # Inductive step · Direct proof [by rewriting; `omega` settles what is left]
    rw [pow_succ]
    omega

theorem induction_strong (n : ℕ) (h : 2 ≤ n) : ∃ p, p.Prime ∧ p ∣ n := by
  -- # Proof by strong induction on `n`
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    -- ## Inductive step · Proof by cases [`Nat.Prime n`, or `¬Nat.Prime n`]
    by_cases hp : n.Prime
    -- ### Case 1 of 2: `Nat.Prime n` · Existence proof, by construction [the witness is `n`]
    · exact ⟨n, hp, dvd_rfl⟩
    -- ### Case 2 of 2: `¬Nat.Prime n`
    -- # Case 2 of 2: `¬Nat.Prime n` · Existence proof [the witness is `p`]
    · obtain ⟨m, hm, h1, hlt⟩ := Nat.exists_dvd_of_not_prime2 h hp
      obtain ⟨p, hpp, hpm⟩ := ih m hlt h1
      exact ⟨p, hpp, hpm.trans hm⟩

theorem strong_applied (P : ℕ → Prop) (h : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n := by
  -- # Proof by strong induction on `n`
  intro n
  refine Nat.strong_induction_on n ?_
  -- ## Inductive step · Direct proof
  intro k hk
  exact h k hk

theorem induction_from (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  -- # Proof by induction on `n` [from `4` on]
  induction n, h using Nat.le_induction with
  -- ## Base case · Proof by calculation [by `norm_num`]
  | base => norm_num
  -- ## Inductive step
  | succ n hn ih =>
    -- # Inductive step · Direct proof [by rewriting; `nlinarith` settles what is left]
    rw [pow_succ 2]
    nlinarith

theorem induction_applied (n : ℕ) : 0 ≤ n := by
  -- # Proof by induction on `n` [the induction hypothesis is never used, so this is in fact a proof by cases]
  refine Nat.rec ?_ ?_ n
  -- ## Base case · Direct proof
  · exact le_rfl
  -- ## Inductive step
  -- # Inductive step · Direct proof
  · intro k hk
    exact Nat.zero_le _

theorem induction_list {α : Type} (xs : List α) : (xs ++ []).length = xs.length := by
  -- # Proof by structural induction on `xs` [the induction hypothesis is never used, so this is in fact a proof by cases]
  induction xs with
  -- ## Base case · Direct proof
  | nil => rfl
  -- ## Inductive step · Proof by simplification [by `simp`]
  | cons x xs ih => simp

inductive Tree where
  | leaf : Tree
  | node : Tree → Tree → Tree

def Tree.leaves : Tree → ℕ
  | leaf => 1
  | node l r => l.leaves + r.leaves

theorem induction_tree (t : Tree) : 0 < t.leaves := by
  -- # Proof by structural induction on `t`
  induction t with
  -- ## Base case · Direct proof
  | leaf => exact Nat.one_pos
  -- ## Inductive step
  | node l r hl hr =>
    -- # Inductive step · Direct proof
    rw [Tree.leaves]
    exact Nat.add_pos_left hl _

inductive Even' : ℕ → Prop where
  | zero : Even' 0
  | add_two (n : ℕ) : Even' n → Even' (n + 2)

theorem induction_rule (n : ℕ) (h : Even' n) : 2 ∣ n := by
  -- # Proof by rule induction [over the ways in which `Even' n` can hold]
  induction h with
  -- ## Base case · Direct proof
  | zero => exact dvd_zero 2
  | add_two n hn ih =>
    -- ## Inductive step · Direct proof
    exact (Nat.dvd_add_right ih).mpr (dvd_refl 2)

theorem induction_finset (s : Finset ℕ) : ∑ x ∈ s, 0 = 0 := by
  -- # Proof by induction on `s` [by the principle `Finset.induction_on`]
  induction s using Finset.induction_on with
  -- ## Base case · Proof by simplification [by `simp`]
  | empty => simp
  | insert a s ha ih =>
    -- ## Inductive step · Direct proof
    rw [Finset.sum_insert ha, ih]

theorem on_the_whole (α : Type) [Fintype α] [DecidableEq α] : (Finset.univ : Finset α).sum (fun _ => 0) = 0 := by
  -- # Proof by induction on `(Finset.univ : Finset α)` [by the principle `Finset.induction_on`; the induction hypothesis is never used, so this is in fact a proof by cases]
  induction (Finset.univ : Finset α) using Finset.induction_on with
  -- ## Base case · Direct proof
  | empty => rfl
  -- ## Inductive step · Proof by simplification [by `simp`]
  | insert a s _ ih => simp

theorem induction_well_founded {α : Type} (r : α → α → Prop) (hr : WellFounded r) (P : α → Prop)
    (h : ∀ x, (∀ y, r y x → P y) → P x) (a : α) : P a := by
  -- # Proof by well-founded induction on `a`
  induction a using hr.induction with
  -- ## Inductive step · Direct proof
  | _ x ih => exact h x ih

theorem induction_recursion : ∀ n : ℕ, 0 ≤ n * n
  -- # Proof by induction [written as a recursion: the proof uses the theorem itself for other values]
  -- ## Proof by simplification [by `simp`]
  | 0 => by simp
  -- ## Direct proof
  | n + 1 => by
    -- # Direct proof
    have := induction_recursion n
    positivity

-- a recursion, and why it ends
theorem halves : ∀ n : ℕ, n / 2 ≤ n
  -- # Proof by induction [written as a recursion: the proof uses the theorem itself for other values]
  -- ## Proof by simplification [by `simp`]
  | 0 => by simp
  -- ## Direct proof
  | n + 1 => by
    -- # Direct proof
    have h := halves ((n + 1) / 2)
    omega
termination_by n => n
-- ## Why the recursion comes to an end · Automatic proof [found by `omega`; Lean records no intermediate steps]
decreasing_by
  omega

theorem witness_in_induction (n : ℕ) : ∃ m, n ≤ 2 * m := by
  -- # Proof by induction on `n`
  induction n with
  -- ## Base case · Existence proof, by construction [the witness is `0`]
  | zero => exact ⟨0, le_rfl⟩
  -- ## Inductive step
  | succ k ih =>
    -- # Inductive step · Existence proof [the witness is `m + 1`]
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, by omega⟩

theorem not_an_induction (n : ℕ) : n = 0 ∨ 0 < n := by
  -- # Proof by induction on `n` [the induction hypothesis is never used, so this is in fact a proof by cases]
  induction n with
  -- ## Base case · Direct proof
  | zero => exact Or.inl rfl
  -- ## Inductive step · Direct proof
  | succ k _ => exact Or.inr (Nat.succ_pos k)

theorem quotient_is_no_induction (s : Setoid ℕ) (q : Quotient s) : ∃ n, Quotient.mk s n = q := by
  -- # Existence proof [the claim comes down to `∃ n_1, ⟦n_1⟧ = ⟦n⟧`: the witness is `n`]
  induction q using Quotient.inductionOn with
  | _ n => exact ⟨n, rfl⟩

theorem induction_transfinite (P : Ordinal → Prop) (h0 : P 0) (hs : ∀ o, P o → P (Order.succ o))
    (hl : ∀ o, Order.IsSuccLimit o → (∀ o' < o, P o') → P o) (o : Ordinal) : P o := by
  -- # Proof by transfinite induction on `o`
  induction o using Ordinal.limitRecOn with
  -- ## Base case · Direct proof
  | zero => exact h0
  -- ## Inductive step `add_one` · Direct proof
  | add_one o ih => exact hs o ih
  -- ## Inductive step `limit` · Direct proof
  | limit o ho ih => exact hl o ho ih

theorem induction_on_tensors (M N : Type) [AddCommGroup M] [AddCommGroup N] (P : TensorProduct ℤ M N → Prop)
    (h : ∀ m n, P (TensorProduct.tmul ℤ m n)) (ha : ∀ x y, P x → P y → P (x + y)) (z : TensorProduct ℤ M N) : P z := by
  -- # Proof by induction on `z` [by the principle `TensorProduct.inductionOn`]
  induction z using TensorProduct.inductionOn with
  -- ## Base case · Direct proof
  | tmul m n => exact h m n
  -- ## Inductive step · Direct proof
  | add x y hx hy => exact ha x y hx hy

theorem induction_twice {p q : ℕ → Prop} (hp : p 0) (hq : q 0) (sp : ∀ n, p n → p (n + 1)) (sq : ∀ n, q n → q (n + 1)) :
    (∀ n, p n) ∧ (∀ n, q n) := by
  -- # Proof by induction [for each of 2 claims]
  -- # Proof by induction [for each of 2 claims]
  constructor <;> apply Nat.rec
  -- ## Base case · Direct proof
  · exact hp
  -- ## Inductive step · Direct proof
  · exact sp
  -- ## Base case · Direct proof
  · exact hq
  -- ## Inductive step · Direct proof
  · exact sq

-- a theorem about one kind of claim, and not about any claim whatever
theorem bound_induction {f : ℕ → ℤ} (h0 : 0 ≤ f 0) (hs : ∀ n, 0 ≤ f n → 0 ≤ f (n + 1)) (n : ℕ) : 0 ≤ f n := by
  -- # Proof by induction on `n`
  induction n with
  -- ## Base case · Direct proof
  | zero => exact h0
  -- ## Inductive step · Direct proof
  | succ n ih => exact hs n ih

theorem induction_built_into_a_theorem (f : ℕ → ℤ) (h : ∀ n, f (n + 1) = f n + 1) (h0 : f 0 = 3) (n : ℕ) : 0 ≤ f n := by
  -- # Proof by induction [by the principle `Principles.bound_induction`]
  apply bound_induction
  -- # Part 1 of 2 · Proof by calculation [by `norm_num`]
  · rw [h0]
    norm_num
  -- # Part 2 of 2 · Automatic proof [`linarith` proves what the other steps leave; Lean records no intermediate steps for it]
  · intro k hk
    rw [h k]
    linarith

-- Mathlib calls it an induction, and it says that a set is compact
theorem compactness {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) (p : Set X → Prop) (h0 : p ∅)
    (hm : ∀ s t, s ⊆ t → p t → p s) (hu : ∀ s t, p s → p t → p (s ∪ t)) (hn : ∀ x ∈ K, ∃ t ∈ nhdsWithin x K, p t) : p K := by
  -- # Proof by compactness [by the principle `IsCompact.induction_on`]
  refine hK.induction_on h0 ?_ ?_ ?_
  -- ## For smaller sets · Direct proof
  · exact fun s t hst ht => hm s t hst ht
  -- ## For unions · Direct proof
  · exact fun s t hs ht => hu s t hs ht
  -- ## Near every point · Direct proof
  · exact hn

theorem induction_in_a_term (f : ℕ → ℕ) (h0 : f 0 = 0) (hs : ∀ k, f (k + 1) = f k) (n : ℕ) : f n = 0 := by
  -- # Proof by induction on `n`
  -- ## Base case · Direct proof
  -- ## Inductive step · Direct proof
  exact Nat.rec (by exact h0) (fun k ih => by rw [hs, ih]) n

-- What the block shows here is no step of the induction.
theorem block_beside_an_induction (P : ℕ → Prop) (h : ∀ n, 0 < n + 1 → (∀ m < n, P m) → P n) (n : ℕ) : P n := by
  -- # Proof by strong induction on `n`
  exact Nat.strong_induction_on n (fun k ih => h k (by omega) ih)

theorem induction_after_a_step (f : ℕ → ℕ) (h0 : f 0 = 0) (hs : ∀ k, f (k + 1) = f k) (n : ℕ) : f n ≤ 0 := by
  -- # Proof by induction on `n` [the claim comes down to `f n = 0`]
  refine Nat.le_of_eq ?_
  induction n with
  -- # Proof by induction on `n`
  -- ## Base case · Direct proof
  | zero => exact h0
  -- ## Inductive step · Direct proof
  | succ k ih => rw [hs, ih]

def double : ℕ → ℕ
  | 0 => 0
  | n + 1 => double n + 2

theorem along_the_definition (n : ℕ) : double n = 2 * n := by
  -- # Proof by induction on `n` [along the recursive definition of `double`]
  fun_induction double n with
  -- ## Base case · Direct proof
  | case1 => rfl
  -- ## Inductive step
  -- # Inductive step · Automatic proof [`omega` proves what the other steps leave; Lean records no intermediate steps for it]
  | case2 n ih => rw [ih]; omega

/-! ### By cases -/

theorem cases_or (p q : Prop) (h : p ∨ q) : q ∨ p := by
  -- # Proof by cases [`p`, or `q`]
  rcases h with hp | hq
  -- ## Case 1 of 2: `p` · Direct proof
  · exact Or.inr hp
  -- ## Case 2 of 2: `q` · Direct proof
  · exact Or.inl hq

theorem cases_em (p : Prop) : p ∨ ¬p := by
  -- # Proof by cases [`p`, or `¬p`]
  by_cases h : p
  -- ## Case 1 of 2: `p` · Direct proof
  · exact Or.inl h
  -- ## Case 2 of 2: `¬p` · Direct proof
  · exact Or.inr h

theorem cases_order (x : ℝ) : 0 ≤ x ^ 2 := by
  -- # Proof by cases [`0 ≤ x`, or `x < 0`]
  rcases le_or_gt 0 x with h | h
  -- ## Case 1 of 2: `0 ≤ x` · Automatic proof [found by `positivity`; Lean records no intermediate steps]
  · positivity
  -- ## Case 2 of 2: `x < 0`
  -- # Case 2 of 2: `x < 0` · Direct proof
  · have hneg : 0 < -x := by linarith
    have : x ^ 2 = (-x) ^ 2 := by ring
    rw [this]
    positivity

theorem three_cases (a b : ℕ) : a < b ∨ a = b ∨ b < a := by
  -- # Proof by cases [`a < b`, or `a = b`, or `b < a`]
  rcases lt_trichotomy a b with h | h | h
  -- ## Case 1 of 3: `a < b` · Direct proof
  · exact Or.inl h
  -- ## Case 2 of 3: `a = b` · Direct proof
  · exact Or.inr (Or.inl h)
  -- ## Case 3 of 3: `b < a` · Direct proof
  · exact Or.inr (Or.inr h)

theorem cases_structured (n : ℕ) (h : n = 1 ∨ n = 2) : n < 3 := by
  -- # Proof by cases [`n = 1`, or `n = 2`]
  cases h with
  -- ## Case 1 of 2: `n = 1` · Automatic proof [found by `omega`; Lean records no intermediate steps]
  | inl h => omega
  -- ## Case 2 of 2: `n = 2` · Automatic proof [found by `omega`; Lean records no intermediate steps]
  | inr h => omega

theorem cases_match (n : ℕ) : n * 0 = 0 := by
  -- # Proof by cases [`n = 0`, or `n = k + 1`]
  match n with
  -- ## Case 1 of 2: `n = 0` · Direct proof
  | 0 => rfl
  -- ## Case 2 of 2: `n = k + 1` · Direct proof
  | k + 1 => exact Nat.mul_zero _

theorem cases_if (n : ℕ) : (if n = 0 then 1 else n) ≠ 0 := by
  -- # Proof by cases [`n = 0`, or `¬n = 0`]
  split_ifs with h
  -- ## Case 1 of 2: `n = 0` · Direct proof
  · exact one_ne_zero
  -- ## Case 2 of 2: `¬n = 0` · Direct proof
  · exact h

theorem if_tactic (p : Prop) [Decidable p] : p ∨ ¬ p := by
  -- # Proof by cases [`p`, or `¬p`]
  if h : p then
    -- ## Case 1 of 2: `p` · Direct proof
    exact Or.inl h
  else
    -- ## Case 2 of 2: `¬p` · Direct proof
    exact Or.inr h

theorem cases_in_a_term (a b : ℕ) : a ≤ b ∨ b ≤ a := by
  -- # Proof by cases [`a ≤ b`, or `b ≤ a`]
  exact (le_total a b).elim Or.inl Or.inr

theorem cases_rintro (p q r : Prop) (hp : p → r) (hq : q → r) : p ∨ q → r := by
  -- # Proof by cases [`p`, or `q`]
  rintro (h | h)
  -- ## Case 1 of 2: `p` · Direct proof
  · exact hp h
  -- ## Case 2 of 2: `q` · Direct proof
  · exact hq h

theorem obtain_cases (p q r : Prop) (h : (p ∨ q) ∧ r) : (p ∧ r) ∨ (q ∧ r) := by
  -- # Proof by cases [`p`, or `q`]
  obtain ⟨hp | hq, hr⟩ := h
  -- ## Case 1 of 2: `p` · Direct proof
  · exact Or.inl ⟨hp, hr⟩
  -- ## Case 2 of 2: `q` · Direct proof
  · exact Or.inr ⟨hq, hr⟩

theorem unstructured_cases (p q : Prop) (h : p ∨ q) (hq : q → p) : p := by
  -- # Proof by cases [`p`, or `q`]
  rcases h with h | h
  -- ## Case 1 of 2: `p` · Direct proof
  exact h
  -- ## Case 2 of 2: `q` · Direct proof
  exact hq h

theorem cases_all_goals (a : Bool) : (a && a) = a := by
  -- # Proof by cases [`a = false`, or `a = true`]
  cases a <;> rfl

theorem cases_each_its_term (p q r : Prop) (h : p ∨ q) (hp : p → r) (hq : ¬ q) : r := by
  -- # Proof by cases [`p`, or `q`]
  rcases h with h | h
  exacts [hp h, absurd h hq]

theorem match_in_a_term (n : ℕ) : n = 0 ∨ 0 < n := by
  -- # Proof by cases [`n = 0`, or `n = k + 1`]
  exact match n with
  | 0 => Or.inl rfl
  | k + 1 => Or.inr (Nat.succ_pos k)

theorem value_split (f : ℕ → Bool) (n : ℕ) : f n = false ∨ f n = true := by
  -- # Proof by cases [`f n = false`, or `f n = true`]
  cases h : f n
  -- ## Case 1 of 2: `f n = false` · Direct proof
  · exact Or.inl rfl
  -- ## Case 2 of 2: `f n = true` · Direct proof
  · exact Or.inr rfl

theorem match_two (a b : Bool) : (a && b) = (b && a) := by
  -- # Proof by cases [4 cases]
  match a, b with
  -- ## Case 1 of 4 · Direct proof
  | true, true => rfl
  -- ## Case 2 of 4 · Direct proof
  | true, false => rfl
  -- ## Case 3 of 4 · Direct proof
  | false, true => rfl
  -- ## Case 4 of 4 · Direct proof
  | false, false => rfl

theorem match_eq (f : ℕ → Option ℕ) (n : ℕ) : f n = none ∨ ∃ m, f n = some m := by
  -- # Proof by cases [`f n = none`, or `f n = some m`]
  match h : f n with
  -- ## Case 1 of 2: `f n = none` · Direct proof
  | none => exact Or.inl rfl
  -- ## Case 2 of 2: `f n = some m` · Direct proof
  | some m => exact Or.inr ⟨m, rfl⟩

theorem fin_cases_rule (p : Fin 3 → Prop) (h0 : p 0) (hs : ∀ i : Fin 2, p i.succ) (i : Fin 3) : p i := by
  -- # Proof by cases [`i = 0`, or `i = j.succ`]
  induction i using Fin.cases with
  -- ## Case 1 of 2: `i = 0` · Direct proof
  | zero => exact h0
  -- ## Case 2 of 2: `i = j.succ` · Direct proof
  | succ j => exact hs j

theorem option_split (x : Option ℕ) : x = none ∨ ∃ n, x = some n := by
  -- # Proof by cases [`x = none`, or `x = some n`]
  rcases x with _ | n
  -- ## Case 1 of 2: `x = none` · Direct proof
  · exact Or.inl rfl
  -- ## Case 2 of 2: `x = some n` · Direct proof
  · exact Or.inr ⟨n, rfl⟩

theorem rel_split {a b : ℕ} (h : a ≤ b) : a = b ∨ a < b := by
  -- # Proof by cases [2 cases]
  cases h with
  -- ## Case 1 of 2 · Direct proof
  | refl => exact Or.inl rfl
  -- ## Case 2 of 2 · Direct proof
  | step h => exact Or.inr (Nat.lt_succ_of_le h)

theorem four {p q : Prop} (h : p ∨ q) (k : p ∨ q) : p ∨ q := by
  -- # Proof by cases [4 cases]
  -- # Proof by cases [`p`, or `q`]
  -- ## Proof by cases [2 cases each time]
  rcases h with h | h <;> rcases k with k | k
  -- ## Case 1 of 4 · Direct proof
  · exact Or.inl h
  -- ## Case 2 of 4 · Direct proof
  · exact Or.inl h
  -- ## Case 3 of 4 · Direct proof
  · exact Or.inl k
  -- ## Case 4 of 4 · Direct proof
  · exact Or.inr h

theorem four_rintro {p q : Prop} : p ∨ q → p ∨ q → p ∨ q := by
  -- # Proof by cases [4 cases]
  rintro (h | h) (k | k)
  -- ## Case 1 of 4: `p` and `p` · Direct proof
  · exact Or.inl h
  -- ## Case 2 of 4: `p` and `q` · Direct proof
  · exact Or.inl h
  -- ## Case 3 of 4: `q` and `p` · Direct proof
  · exact Or.inl k
  -- ## Case 4 of 4: `q` and `q` · Direct proof
  · exact Or.inr h

theorem dite_term (n : ℕ) : n = 0 ∨ 0 < n := by
  -- # Proof by cases [`n = 0`, or `¬n = 0`]
  exact if h : n = 0 then Or.inl h else Or.inr (Nat.pos_of_ne_zero h)

theorem dite_blocks (n : ℕ) : n = 0 ∨ 0 < n := by
  -- # Proof by cases [`n = 0`, or `¬n = 0`]
  exact if h : n = 0 then by
    -- ## Case 1 of 2: `n = 0` · Direct proof
    exact Or.inl h
  else by
    -- ## Case 2 of 2: `¬n = 0` · Direct proof
    exact Or.inr (Nat.pos_of_ne_zero h)

theorem elim_blocks {p q r : Prop} (h : p ∨ q) (hp : p → r) (hq : q → r) : r := by
  -- # Proof by cases [`p`, or `q`]
  -- ## Case 1 of 2: `p` · Direct proof
  exact Or.elim h (fun a => by exact hp a) (fun b => hq b)

theorem elim_open {p q r : Prop} (h : p ∨ q) (hp : p → r) (hq : q → r) : r := by
  -- # Proof by cases [`p`, or `q`]
  refine h.elim ?_ ?_
  -- ## Case 1 of 2: `p` · Direct proof
  · exact hp
  -- ## Case 2 of 2: `q` · Direct proof
  · exact hq

-- a known fact is handed on to each case: the cases are the values of `n`
theorem with_fact {n : ℕ} : n ≤ 3 → n < 4 := by
  -- # Proof by cases [`n = 0`, or `n = 1`, or `n = 2`, or `n = 3`]
  intro h
  match n with
  | 0 | 1 | 2 | 3 => decide

theorem shadow (n : ℕ) : n = 0 ∨ 1 ≤ n := by
  -- # Proof by cases [`n = 0`, or `n ≥ 1`]
  match n with
  -- ## Case 1 of 2: `n = 0` · Direct proof
  | 0 => exact Or.inl rfl
  -- ## Case 2 of 2: `n ≥ 1`, now written `n + 1` · Direct proof
  | n + 1 => exact Or.inr (Nat.le_add_left 1 n)

theorem shadow3 (n : ℕ) : n < 3 ∨ 3 ≤ n := by
  -- # Proof by cases [`n = 0`, or `n = 1`, or `n = 2`, or `n ≥ 3`]
  match n with
  -- ## Case 1 of 4: `n = 0`
  -- # Case 1 of 4: `n = 0` · Direct proof
  | 0 => left; decide
  -- ## Case 2 of 4: `n = 1`
  -- # Case 2 of 4: `n = 1` · Direct proof
  | 1 => left; decide
  -- ## Case 3 of 4: `n = 2`
  -- # Case 3 of 4: `n = 2` · Direct proof
  | 2 => left; decide
  -- ## Case 4 of 4: `n ≥ 3`, now written `n + 3`
  -- # Case 4 of 4: `n ≥ 3`, now written `n + 3` · Direct proof
  | n + 3 => right; exact Nat.le_add_left 3 n

theorem rshadow (n : ℕ) : n = 0 ∨ 1 ≤ n := by
  -- # Proof by cases [`n = 0`, or `n ≥ 1`]
  rcases n with _ | n
  -- ## Case 1 of 2: `n = 0`
  -- # Case 1 of 2: `n = 0` · Direct proof
  · left; rfl
  -- ## Case 2 of 2: `n ≥ 1`, now written `n + 1`
  -- # Case 2 of 2: `n ≥ 1`, now written `n + 1` · Direct proof
  · right; exact Nat.le_add_left 1 n

theorem unnamed (n : ℕ) : n = 0 ∨ 1 ≤ n := by
  -- # Proof by cases [`n = 0`, or `n ≥ 1`]
  cases n
  -- ## Case 1 of 2: `n = 0`
  -- # Case 1 of 2: `n = 0` · Direct proof
  · left; rfl
  -- ## Case 2 of 2: `n ≥ 1`
  -- # Case 2 of 2: `n ≥ 1` · Direct proof
  · right; exact Nat.le_add_left 1 _

theorem listy (l : List ℕ) : l = [] ∨ l.length ≠ 0 := by
  -- # Proof by cases [`l = []`, or `l ≠ []`]
  cases l
  -- ## Case 1 of 2: `l = []`
  -- # Case 1 of 2: `l = []` · Direct proof
  · left; rfl
  -- ## Case 2 of 2: `l ≠ []`
  -- # Case 2 of 2: `l ≠ []` · Direct proof
  · right; simp

theorem listy'' (l : List ℕ) : l = [] ∨ l.length ≠ 0 := by
  -- # Proof by cases [`l = []`, or `l = a :: t`]
  rcases l with _ | ⟨a, t⟩
  -- ## Case 1 of 2: `l = []`
  -- # Case 1 of 2: `l = []` · Direct proof
  · left; rfl
  -- ## Case 2 of 2: `l = a :: t`
  -- # Case 2 of 2: `l = a :: t` · Direct proof
  · right; simp

theorem wild (n : ℕ) : n = 0 ∨ n ≠ 0 := by
  -- # Proof by cases [2 cases]
  match n with
  -- ## Case 1 of 2: `n = 0`
  -- # Case 1 of 2: `n = 0` · Direct proof
  | 0 => left; rfl
  -- ## Case 2 of 2 · Direct proof
  | m => exact eq_or_ne m 0

theorem opt' (o : Option ℕ) : o = none ∨ o.isSome := by
  -- # Proof by cases [`o = none`, or `o = some x`]
  match o with
  -- ## Case 1 of 2: `o = none`
  -- # Case 1 of 2: `o = none` · Direct proof
  | none => left; rfl
  -- ## Case 2 of 2: `o = some x`
  -- # Case 2 of 2: `o = some x` · Direct proof
  | some x => right; rfl

theorem or_match (p q : Prop) (h : p ∨ q) : q ∨ p := by
  -- # Proof by cases [`p`, or `q`]
  match h with
  -- ## Case 1 of 2: `p` · Direct proof
  | .inl hp => exact Or.inr hp
  -- ## Case 2 of 2: `q` · Direct proof
  | .inr hq => exact Or.inl hq

theorem int_split (z : ℤ) : 0 ≤ z * z := by
  -- # Proof by cases [2 cases]
  cases z
  -- ## Case 1 of 2: `z ≥ 0` · Direct proof
  · exact mul_self_nonneg _
  -- ## Case 2 of 2: `z < 0` · Direct proof
  · exact mul_self_nonneg _

theorem exists_split (h : ∃ n : ℕ, n = 1 ∨ n = 2) : ∃ n : ℕ, 0 < n := by
  -- # Proof by cases [`n = 1`, or `n = 2`]
  obtain ⟨n, h | h⟩ := h
  -- ## Case 1 of 2: `n = 1` · Existence proof [the witness is `n`]
  · exact ⟨n, by omega⟩
  -- ## Case 2 of 2: `n = 2` · Existence proof [the witness is `n`]
  · exact ⟨n, by omega⟩

theorem deep_nat (n : ℕ) : n = 0 ∨ n = 1 ∨ 2 ≤ n := by
  -- # Proof by cases [3 cases]
  rcases n with _ | _ | n
  -- ## Case 1 of 3: `n = 0`
  -- # Case 1 of 3: `n = 0` · Direct proof
  · left; rfl
  -- ## Case 2 of 3: `n = 1`
  -- # Case 2 of 3: `n = 1` · Direct proof
  · right; left; rfl
  -- ## Case 3 of 3: `n ≥ 2`
  -- # Case 3 of 3: `n ≥ 2` · Direct proof
  · right; right; exact Nat.le_add_left 2 n

theorem in_value (n : ℕ) (l : List ℕ) (h : l.length = n) : n = 0 ∨ l ≠ [] := by
  -- # Proof by cases [`n = 0`, or `n = k + 1`]
  cases n with
  -- ## Case 1 of 2: `n = 0`
  -- # Case 1 of 2: `n = 0` · Direct proof
  | zero => left; rfl
  -- ## Case 2 of 2: `n = k + 1`
  -- # Case 2 of 2: `n = k + 1` · Proof by contradiction [the claim comes down to denying `l = []`: assume it, and derive a contradiction]
  | succ k => right; rintro rfl; simp at h

theorem three_ifs (n : ℕ) : (if n = 0 then 1 else if n = 1 then 2 else 3) ≤ 3 := by
  -- # Proof by cases [3 cases]
  split_ifs
  -- ## Case 1 of 3: `n = 0` · Proof by computation [by `decide`]
  · decide
  -- ## Case 2 of 3: `¬n = 0` and `n = 1` · Proof by computation [by `decide`]
  · decide
  -- ## Case 3 of 3: `¬n = 0` and `¬n = 1` · Proof by computation [by `decide`]
  · decide

theorem extensionality_in_cases (f g : Option ℕ → ℕ) (h0 : f none = g none) (h : ∀ n, f (some n) = g (some n)) : f = g := by
  -- # Proof by cases [after extensionality: 2 cases]
  ext (_ | n)
  -- ## Case 1 of 2 · Direct proof
  · exact h0
  -- ## Case 2 of 2 · Direct proof
  · exact h n

theorem name_used_anew (n : ℕ) : n * (n + 1) * (n + 2) ≠ 1 := by
  -- # Proof by cases [`n = 0`, or `n ≥ 1`]
  cases n with
  -- ## Case 1 of 2: `n = 0` · Proof by simplification [by `simp`]
  | zero => simp
  -- ## Case 2 of 2: `n ≥ 1`, now written `n + 1`
  | succ n =>
    -- # Case 2 of 2: `n ≥ 1`, now written `n + 1` · Proof by cases [`n = 0`, or `n ≥ 1`]
    rcases n with - | n
    -- ## Case 1 of 2: `n = 0` · Proof by calculation [by `norm_num`]
    · norm_num
    -- ## Case 2 of 2: `n ≥ 1`, now written `n + 1`
    -- # Case 2 of 2: `n ≥ 1`, now written `n + 1` · Direct proof
    · have h : 0 < (n + 1 + 1) * (n + 1 + 1 + 1) := by positivity
      nlinarith

theorem name_used_anew_in_a_match (n : ℕ) (h : n ≠ 0) (h' : n ≠ 1) : ∃ m, n = m + 2 := by
  -- # Proof by cases [`n = 0`, or `n = 1`, or `n ≥ 2`]
  match n with
  -- ## Case 1 of 3: `n = 0` · This case cannot arise [what is assumed contradicts itself]
  | 0 => exact absurd rfl h
  -- ## Case 2 of 3: `n = 1` · This case cannot arise [what is assumed contradicts itself]
  | 1 => exact absurd rfl h'
  -- ## Case 3 of 3: `n ≥ 2`, now written `n + 2` · Existence proof, by construction [the witness is `n`]
  | n + 2 => exact ⟨n, rfl⟩

theorem name_used_anew_of_a_list (l : List ℕ) (h : l ≠ []) : 0 < l.length := by
  -- # Proof by cases [`l = []`, or `l ≠ []`]
  cases l with
  -- ## Case 1 of 2: `l = []` · This case cannot arise [what is assumed contradicts itself]
  | nil => exact absurd rfl h
  -- ## Case 2 of 2: `l ≠ []` for the old `l` · Direct proof
  | cons a l => exact Nat.succ_pos l.length

theorem another_name (n : ℕ) : n ≤ n * n := by
  -- # Proof by cases [`n = 0`, or `n = m + 1`]
  cases n with
  -- ## Case 1 of 2: `n = 0` · Direct proof
  | zero => exact Nat.le_refl 0
  -- ## Case 2 of 2: `n = m + 1` · Direct proof
  | succ m => exact Nat.le_mul_of_pos_left (m + 1) (Nat.succ_pos m)

theorem value_kept (n : ℕ) : n = 0 ∨ 0 < n := by
  -- # Proof by cases [`n = 0`, or `n = n✝ + 1`]
  rcases hn : n with _ | _
  -- ## Case 1 of 2: `n = 0` · Direct proof
  · exact Or.inl rfl
  -- ## Case 2 of 2: `n = n✝ + 1` · Direct proof
  · exact Or.inr (Nat.succ_pos _)

theorem value_kept_by_name (n : ℕ) : n = 0 ∨ 0 < n := by
  -- # Proof by cases [`n = 0`, or `n✝ = n + 1`]
  cases hn : n with
  -- ## Case 1 of 2: `n = 0` · Direct proof
  | zero => exact Or.inl rfl
  -- ## Case 2 of 2: `n✝ = n + 1` · Direct proof
  | succ n => exact Or.inr (Nat.succ_pos n)

theorem pair_matched (n m : ℕ) (h : n ≠ 0) : n ≤ n * m + n := by
  -- # Proof by cases [3 cases]
  match n, m, h with
  -- ## Case 1 of 3 · This case cannot arise [what is assumed contradicts itself]
  | 0, _, h => exact absurd rfl h
  -- ## Case 2 of 3 · Proof by simplification [by `simp`]
  | n + 1, 0, _ => simp
  -- ## Case 3 of 3 · Direct proof
  | n + 1, m + 1, _ => exact Nat.le_add_left _ _

theorem one_link_by_cases (a b : ℕ) (h : a = b ∨ a + 1 = b) : a + 0 ≤ b := by
  -- # Direct proof [by a chain of 2 steps]
  calc
    a + 0 = a := by simp
    _ ≤ b := by
      -- # Proof by cases [`a = b`, or `a + 1 = b`]
      rcases h with h | h
      -- ## Case 1 of 2: `a = b` · Direct proof
      · exact Nat.le_of_eq h
      -- ## Case 2 of 2: `a + 1 = b` · Direct proof
      · exact Nat.le_of_succ_le (Nat.le_of_eq h)

theorem splits_in_a_row (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
  -- # Proof by cases [4 cases]
  -- # Proof by cases [`a = 1`, or `a = -1`]
  -- ## Proof by cases [2 cases each time]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

theorem splits_then_all (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
  -- # Direct proof, in preparation
  have h : a * b = a * b := rfl
  -- # Proof by cases [4 cases]
  -- # Proof by cases [`a = 1`, or `a = -1`]
  -- ## Proof by cases [2 cases each time]
  rcases ha with ha | ha <;> rcases hb with hb | hb
  all_goals simp [ha, hb]

theorem splits_then_some (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
  -- # Proof by cases [4 cases]
  -- # Proof by cases [`a = 1`, or `a = -1`]
  -- ## Proof by cases [2 cases each time]
  rcases ha with ha | ha <;> rcases hb with hb | hb
  -- ## Case 1 of 4 · Direct proof
  -- # Direct proof
  · exact Or.inl (by rw [ha, hb]; rfl)
  -- ## Case 2 of 4
  -- # Case 2 of 4 · Direct proof
  -- # Direct proof
  · have : a * b = -1 := by rw [ha, hb]; rfl
    exact Or.inr this
  -- # Proof by cases, continued
  all_goals simp [ha, hb]

theorem cases_of_the_definition (n : ℕ) : double n % 2 = 0 ∨ 0 < double n := by
  -- # Proof by cases [2 cases, those in the definition of `double`]
  fun_cases double n with
  -- ## Case 1 of 2 · Direct proof
  | case1 => exact Or.inl rfl
  -- ## Case 2 of 2 · Direct proof
  | case2 n => exact Or.inr (Nat.succ_pos _)

theorem cases_of_two_claims (s t u : Set ℕ) (h : s ∪ t ⊆ u) (x : ℕ) : (x ∈ s ∨ x ∈ t → x ∈ u) ∧ (x ∈ t ∨ x ∈ s → x ∈ u) := by
  -- # Proof by cases [2 cases each time]
  -- # Proof by cases [2 cases each time]
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> rcases k with k | k
  · exact h (Or.inl k)
  · exact h (Or.inr k)
  -- # Part 3 of 4 · Direct proof
  · have : x ∈ s ∪ t := Or.inr k
    exact h this
  · exact h (Or.inl k)

/-! ### Cases that cannot arise, and other vacuous proofs -/

theorem cases_unnamed (n : ℕ) (h : n ≠ 0) : 0 < n := by
  -- # Proof by cases [`n = 0`, or `n ≥ 1`]
  cases n
  -- ## Case 1 of 2: `n = 0` · This case cannot arise [what is assumed contradicts itself]
  · exact absurd rfl h
  -- ## Case 2 of 2: `n ≥ 1` · Direct proof
  · exact Nat.succ_pos _

-- what a case is, and not what happens to be assumed in it
theorem pos_split (n : ℕ) (hn : 1 ≤ n) : 0 < n := by
  -- # Proof by cases [`n = 0`, or `n = k + 1`]
  obtain _ | k := n
  -- ## Case 1 of 2: `n = 0` · This case cannot arise [what is assumed contradicts itself, as `simp` finds]
  · simp at hn
  -- ## Case 2 of 2: `n = k + 1` · Direct proof
  · exact Nat.succ_pos k

theorem rintro_split : ∀ n : ℕ, 1 ≤ n → 0 < n := by
  -- # Proof by cases [2 cases]
  rintro (_ | k) hn
  -- ## Case 1 of 2: the number is 0 · This case cannot arise [what is assumed contradicts itself]
  · exact absurd hn (by decide)
  -- ## Case 2 of 2: the number is at least 1 · Direct proof
  · exact Nat.succ_pos k

-- The case is what the block assumes once more.
theorem case_assumed_again (i j : ℕ) (h : j ≠ i) (hj : j = i ∨ j < i) : j < i := by
  -- # Proof by cases [`j = i`, or `j < i`]
  apply hj.elim
  -- ## Case 1 of 2: `j = i`
  -- # Case 1 of 2: `j = i` · This case cannot arise [what is assumed contradicts itself]
  · intro hji
    exact False.elim (h hji)
  -- ## Case 2 of 2: `j < i`
  -- # Case 2 of 2: `j < i` · Direct proof
  · intro hlt
    exact hlt

-- A case that is settled after something known has been taken apart.
theorem case_taken_apart (n : ℕ) (h : (∃ k, n = 2 * k ∧ k < 0) ∨ n = 1) : n = 1 := by
  -- # Proof by cases [`∃ k, n = 2 * k ∧ k < 0`, or `n = 1`]
  rcases h with h | h
  -- ## Case 1 of 2: `∃ k, n = 2 * k ∧ k < 0`
  -- # Case 1 of 2: `∃ k, n = 2 * k ∧ k < 0` · This case cannot arise [what is assumed contradicts itself]
  · obtain ⟨k, _, hk⟩ := h
    exact absurd hk (Nat.not_lt_zero k)
  -- ## Case 2 of 2: `n = 1` · Direct proof
  · exact h

-- The case does arise: it is proved by the left side, and the contradiction is only for its second half.
theorem case_does_arise (p q r : Prop) (h : p ∨ q) (hq : ¬ q) (hr : p → ¬ r) : (p ∧ ∀ _ : r, q) ∨ q := by
  -- # Proof by cases [`p`, or `q`]
  rcases h with hp | hq'
  -- ## Case 1 of 2: `p`
  -- # Case 1 of 2: `p` · Vacuous proof [the claim comes down to `r → q`, and what is assumed there contradicts itself]
  · refine .inl ⟨hp, ?_⟩
    intro hr'
    exact absurd hr' (hr hp)
  -- ## Case 2 of 2: `q` · This case cannot arise [what is assumed contradicts itself]
  · exact absurd hq' hq

-- Vacuous under an assumption of the claim's own.
theorem base_vacuous (n : ℕ) : 0 < n → 0 < 2 * n := by
  -- # Proof by cases [`n = 0`, or `n = k + 1`]
  cases n with
  -- ## Case 1 of 2: `n = 0`
  -- # Case 1 of 2: `n = 0` · Vacuous proof [what is assumed contradicts itself]
  | zero => intro h; exact absurd h (Nat.lt_irrefl 0)
  -- ## Case 2 of 2: `n = k + 1`
  -- # Case 2 of 2: `n = k + 1` · Automatic proof [found by `omega`; Lean records no intermediate steps]
  | succ k => intro _; omega

theorem vacuous (n : ℕ) (h : n < 0) : n = 37 := by
  -- # Vacuous proof [what is assumed contradicts itself]
  exfalso
  exact Nat.not_lt_zero n h

theorem vacuous_absurd (p q : Prop) (hp : p) (hn : ¬p) : q := by
  -- # Vacuous proof [what is assumed contradicts itself]
  have h := hp
  exact absurd h hn

theorem vacuous_cases (n : ℕ) (h : n + 1 = 0) : n = 37 := by
  -- # Vacuous proof [what is assumed contradicts itself]
  cases h

theorem elim_vacuous (n : ℕ) (h : n < 0) : n = 5 := by
  -- # Vacuous proof [what is assumed contradicts itself]
  have h2 := h
  exact (Nat.not_lt_zero n h2).elim

theorem contradiction_not_lt (a b : ℕ) (h : ∀ c, c < a → c < b) (hb : b < a) : 1 = 2 := by
  -- # Vacuous proof [what is assumed contradicts itself]
  exact absurd (h b hb) (lt_irrefl b)

theorem each_its_term (n : ℕ) (hn : 0 < n) (i : ℕ) (hi : 1 ≤ i) (h : (0 : ℕ) ^ i ∣ n) : n = 7 := by
  -- # Vacuous proof [what is assumed contradicts itself]
  rw [zero_pow, zero_dvd_iff] at h
  exacts [(hn.ne' h).elim, Nat.one_le_iff_ne_zero.1 hi]

theorem absurd_of_lt (a b : ℕ) (h : a < b) (h' : b ≤ a) : a = 5 ∧ b = 7 := by
  -- # Vacuous proof [what is assumed contradicts itself]
  constructor <;> exact absurd h (not_lt.mpr h')

-- the trivial ring in passing
theorem trivial_ring {R : Type*} [Ring R] (x : R) (h : (1 : R) = 0) : x = 0 := by
  -- # Vacuous proof [what is assumed contradicts itself, except in the case that `R` has at most one element, which is settled by `nontriviality`]
  nontriviality R
  exact absurd h one_ne_zero

theorem impossible_as_found (n : ℕ) (h : n = 0 ∨ 0 < n) (hn : n ≠ 0) : 0 < n := by
  -- # Proof by cases [`n = 0`, or `0 < n`]
  rcases h with h | h
  -- ## Case 1 of 2: `n = 0` · This case cannot arise [what is assumed contradicts itself, as `simp_all` finds]
  · simp_all
  -- ## Case 2 of 2: `0 < n` · Direct proof
  · exact h

theorem empty_in_a_case (s t : Set ℕ) (x : ℕ) (h : x ∈ s ∨ x ∈ t) (hs : x ∉ s) : x ∈ t := by
  -- # Proof by cases [`x ∈ s`, or `x ∈ t`]
  rcases h with h | h
  -- ## Case 1 of 2: `x ∈ s` · This case cannot arise [what is assumed contradicts itself]
  · exact absurd h hs
  -- ## Case 2 of 2: `x ∈ t` · Direct proof
  · exact h

-- a step may prove some of the cases by a contradiction and leave the others to the next: then no principle is that of all of them
theorem some_of_the_cases_cannot_arise (x y z : Bool) (hy : x ≠ y) (hz : x ≠ z) : (y = true → z = true) ∧ (y = false → z = false) := by
  -- # Proof by cases [8 cases]
  -- # Proof by cases [8 cases]
  -- ## Proof by cases [2 cases each time]
  -- # Proof by cases [`x = false`, or `x = true`]
  -- ## Proof by cases [2 cases each time]
  cases x <;> cases y <;> cases z
  -- # Proof by cases, continued
  all_goals solve | simp | simpa using hy | simpa using hz

/-! ### By exhaustion -/

theorem exhaustion_interval (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 3) : n * n ≤ 9 := by
  -- # Proof by exhaustion [3 possible values of `n`, each checked]
  interval_cases n
  -- ## Case 1 of 3 · Proof by calculation [by `norm_num`]
  · norm_num
  -- ## Case 2 of 3 · Proof by calculation [by `norm_num`]
  · norm_num
  -- ## Case 3 of 3 · Proof by calculation [by `norm_num`]
  · norm_num

theorem exhaustion_fin (i : Fin 3) : i.val < 3 := by
  -- # Proof by exhaustion [3 possible values of `i`, each checked]
  fin_cases i
  -- ## Case 1 of 3 · Proof by computation [by `decide`]
  · decide
  -- ## Case 2 of 3 · Proof by computation [by `decide`]
  · decide
  -- ## Case 3 of 3 · Proof by computation [by `decide`]
  · decide

theorem fin_cases_of_membership (x : ℕ) (h : x ∈ ({1, 2, 3} : Finset ℕ)) : x < 4 := by
  -- # Proof by exhaustion [3 possible values of `x`, each checked]
  fin_cases h
  -- ## Case 1 of 3 · Proof by calculation [by `norm_num`]
  · norm_num
  -- ## Case 2 of 3 · Proof by calculation [by `norm_num`]
  · norm_num
  -- ## Case 3 of 3 · Proof by calculation [by `norm_num`]
  · norm_num

theorem exhaustion_decide : ∀ i : Fin 4, i.val * i.val ≤ 9 := by
  -- # Proof by exhaustion [`decide` goes through every value]
  decide

/-! ### Existence, and constructions -/

theorem existence_use : ∃ n : ℕ, n * n = 49 := by
  -- # Existence proof, by construction [the witness is `7`]
  use 7

theorem existence_witness (a : ℤ) : ∃ b : ℤ, b + b = a + a ∧ b ≤ a := by
  -- # Existence proof, by construction [the witness is `a`]
  refine ⟨a, ?_, ?_⟩
  · rfl
  · exact le_refl a

theorem exists_two (a : ℤ) : ∃ x y : ℤ, x + y = a ∧ x = 1 := by
  -- # Existence proof, by construction [the witnesses are `1` and `a - 1`]
  use 1
  use a - 1
  constructor
  · ring
  · rfl

theorem witness_function (a : ℕ) : ∃ f : ℕ → ℕ, ∀ x, f x = x + a := by
  -- # Existence proof, by construction [the witness is `fun x => x + a`]
  exact ⟨fun x => x + a, fun x => rfl⟩

theorem if_defined : ∃ f : ℕ → ℕ, f 0 = 1 := by
  -- # Existence proof, by construction [the witness is `fun n => if n = 0 then 1 else 0`]
  exact ⟨fun n => if n = 0 then 1 else 0, by simp⟩

theorem by_recursion_defined : ∃ f : ℕ → ℕ, ∀ n, f (n + 1) = f n + 2 := by
  -- # Existence proof [the witness is `f`]
  let f : ℕ → ℕ := fun n => Nat.rec 0 (fun _ m => m + 2) n
  exact ⟨f, fun n => rfl⟩

theorem existence_from_another (P : ℕ → Prop) (h : ∃ n, P (n + 1)) : ∃ n, P n := by
  -- # Existence proof [the witness is `n + 1`]
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, hn⟩

theorem witness_by_choice (f : ℕ → ℕ) (hf : Function.Surjective f) : ∃ g : ℕ → ℕ, ∀ y, f (g y) = y := by
  -- # Existence proof [the witness is `Function.surjInv hf`]
  exact ⟨Function.surjInv hf, Function.surjInv_eq hf⟩

theorem witness_chosen (P : ℕ → ℕ → Prop) (h : ∀ x, ∃ y, P x y) : ∃ f : ℕ → ℕ, ∀ x, P x (f x) := by
  -- # Existence proof [the witness is `f`]
  choose f hf using h
  exact ⟨f, hf⟩

theorem witness_given_by_cases (n : ℕ) : ∃ m, m < n + 1 := by
  -- # Proof by cases [`n = 0`, or `n = k + 1`]
  cases n with
  -- ## Case 1 of 2: `n = 0` · Existence proof, by construction [the witness is `0`]
  | zero => exact ⟨0, Nat.one_pos⟩
  -- ## Case 2 of 2: `n = k + 1` · Existence proof, by construction [the witness is `k`]
  | succ k => exact ⟨k, by omega⟩

theorem existence_cited (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime := by
  -- # Existence proof [from what is already known]
  exact Nat.exists_infinite_primes n

theorem existence_nonconstructive (P : ℕ → Prop) (h : ¬ ∀ n, ¬ P n) : ∃ n, P n := by
  -- # Proof by contradiction [assume `hne : ¬∃ n, P n`, and derive a contradiction]
  by_contra hne
  push Not at hne
  exact h hne

theorem existence_nonempty : ({n : ℕ | 5 < n}).Nonempty := by
  -- # Existence proof, by construction [the witness is `6`]
  exact ⟨6, by simp⟩

theorem set_nonempty (s : Set ℕ) (h : 3 ∈ s) : s.Nonempty := by
  -- # Existence proof, by construction [the witness is `3`]
  use 3

theorem nonempty_type : Nonempty (Fin 3) := by
  -- # Existence proof
  exact ⟨0⟩

-- a proof is no witness
theorem no_witness : ∃ n : ℕ, ∃ (_ : 3 < n), n < 5 := by
  -- # Existence proof, by construction [the witness is `4`]
  have h : 3 < 4 := by norm_num
  use 4, h
  norm_num

theorem only_a_proof (n : ℕ) (h : 3 < n) : ∃ (_ : 3 < n), 2 < n := by
  -- # Direct proof
  exact ⟨h, by omega⟩

-- the claim becomes one of existence, or a denial, only on the way
theorem becomes_existence (n : ℕ) : 5 ≤ n + 5 ∧ (∃ m, m = n) := by
  -- # Direct proof, by reduction [it comes down to `∃ m, m = n`]
  -- ## Why that is enough · Direct proof
  suffices h : ∃ m, m = n by exact ⟨by omega, h⟩
  -- # Existence proof, by construction [the witness is `n`]
  use n

theorem infinite_primes : ∀ N : ℕ, ∃ p, N ≤ p ∧ p.Prime := by
  -- # Existence proof [the witness is `p`]
  intro N
  let p := Nat.minFac (Nat.factorial N + 1)
  -- # Direct proof
  have hp : p.Prime := Nat.minFac_prime (by have := Nat.factorial_pos N; omega)
  refine ⟨p, ?_, hp⟩
  -- ## Proof by contradiction [assume `h : p < N`, and derive a contradiction]
  by_contra! h
  have h1 : p ∣ Nat.factorial N := (Nat.Prime.dvd_factorial hp).mpr h.le
  have h2 : p ∣ Nat.factorial N + 1 := Nat.minFac_dvd _
  have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

theorem least_element (P : ℕ → Prop) [DecidablePred P] (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m < n, ¬ P m := by
  -- # Existence proof [the witness is `Nat.find h`; it uses the well-ordering principle]
  exact ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min h hm⟩

theorem takes_least (p : ℕ → Prop) (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m < n, ¬ p m := by
  -- # Existence proof [the witness is `Nat.find h`; it uses the well-ordering principle]
  classical
  refine ⟨Nat.find h, Nat.find_spec h, fun m hm => ?_⟩
  exact Nat.find_min h hm

-- a statement about the least number, and a proof that takes the least one
theorem about_least {p : ℕ → Prop} [DecidablePred p] (h : ∃ n, p n) {m : ℕ} (hm : p m) : Nat.find h ≤ m := by
  -- # Direct proof
  have := Nat.find_min' h hm
  exact this

theorem pigeonhole (f : Fin 5 → Fin 4) : ∃ x y, x ≠ y ∧ f x = f y := by
  -- # Existence proof [the witnesses are `x` and `y`; it uses the pigeonhole principle]
  obtain ⟨x, y, hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  exact ⟨x, y, hne, h⟩

theorem zorn_used (α : Type) [PartialOrder α] (h : ∀ c : Set α, IsChain (· ≤ ·) c → BddAbove c) : ∃ m : α, IsMax m := by
  -- # Existence proof [from what is already known; it uses Zorn's lemma]
  exact zorn_le h

theorem counterexample : ¬ ∀ n : ℕ, n < 5 := by
  -- # Proof by counterexample [the example is `5`]
  push Not
  exact ⟨5, le_rfl⟩

theorem counterexample_direct : ¬ ∀ n : ℕ, n < 5 := by
  -- # Proof by contradiction [the claim denies `h : ∀ (n : ℕ), n < 5`: assume it, and derive a contradiction]
  intro h
  have := h 5
  omega

def construction_equiv : Bool ≃ Bool := by
  -- # Construction [an object is to be given here, not a proof]
  refine ⟨not, not, ?_, ?_⟩
  -- # Part 1 of 2 · Proof by cases [`b = false`, or `b = true`]
  · intro b
    -- # Part 1 of 2 · Proof by cases [`b = false`, or `b = true`]
    cases b <;> rfl
  -- # Part 2 of 2 · Proof by cases [`b = false`, or `b = true`]
  · intro b
    -- # Part 2 of 2 · Proof by cases [`b = false`, or `b = true`]
    cases b <;> rfl

theorem in_a_sum_of_sets (A B : Set ℕ) (n : ℕ) (h0 : 0 ∈ A) (hn : n ∈ B) : n ∈ {k | ∃ a ∈ A, ∃ b ∈ B, a + b = k} := by
  -- # Existence proof, by construction [the witnesses are `0` and `n`]
  exact ⟨0, h0, n, hn, zero_add n⟩

theorem two_objects_with_facts (p q : ℕ → Prop) (hp : p 3) (hq : q 4) : ∃ a, p a ∧ ∃ b, q b := by
  -- # Existence proof, by construction [the witnesses are `3` and `4`]
  exact ⟨3, hp, 4, hq⟩

theorem restated_as_existence : 2 ∣ 6 := by
  -- # Existence proof, by construction [the claim comes down to `∃ c, 6 = 2 * c`: the witness is `3`]
  rw [dvd_def]
  exact ⟨3, rfl⟩

theorem object_among_the_parts (h : ∃ f : ℕ → ℕ, StrictMono f) : ∃ f : ℕ → ℕ, StrictMono f ∧ 0 = 0 := by
  -- # Existence proof
  refine ⟨?_, ?_, ?_⟩
  -- ## Part 1 of 3 · Construction [an object is to be given here, not a proof]
  · exact id
  -- ## Part 2 of 3 · Direct proof
  · exact strictMono_id
  -- ## Part 3 of 3 · Direct proof
  · rfl

/-! ### Uniqueness -/

theorem uniqueness_exists_unique (a : ℤ) : ∃! x : ℤ, x + a = 0 := by
  -- # Existence and uniqueness proof [the witness is `-a`]
  refine ⟨-a, ?_, ?_⟩
  -- ## Existence proof, direct
  · exact neg_add_cancel a
  -- ## Uniqueness proof
  -- # Uniqueness proof, direct
  · intro y hy
    exact eq_neg_of_add_eq_zero_left hy

theorem uniqueness_use (a : ℤ) : ∃! x : ℤ, x = a := by
  -- # Existence and uniqueness proof [the witness is `a`]
  use a
  constructor
  -- ## Existence proof, direct
  · rfl
  -- ## Uniqueness proof
  -- # Uniqueness proof, direct
  · intro y hy
    exact hy

theorem exists_unique_intro (a : ℤ) : ∃! x : ℤ, x + a = 0 := by
  -- # Existence and uniqueness proof
  refine ExistsUnique.intro (-a) ?_ ?_
  -- ## Existence proof, by simplification [by `simp`]
  · simp
  -- ## Uniqueness proof
  -- # Uniqueness proof, automatic [found by `linarith`; Lean records no intermediate steps]
  · intro y hy
    linarith

theorem exists_unique_two_parts (a : ℤ) : ∃! x : ℤ, x + a = 0 := by
  -- # Existence and uniqueness proof
  apply existsUnique_of_exists_of_unique
  -- ## Existence proof, by construction [the witness is `-a`]
  · exact ⟨-a, by simp⟩
  -- ## Uniqueness proof
  -- # Uniqueness proof, automatic [found by `linarith`; Lean records no intermediate steps]
  · intro x y hx hy
    linarith

theorem exists_unique_in_a_term (a : ℤ) : ∃! x : ℤ, x = a := by
  -- # Existence and uniqueness proof [the witness is `a`]
  exact ⟨a, rfl, fun y hy => hy⟩

-- uniqueness, as a statement about two objects
theorem uniqueness_two (P : ℕ → Prop) (h : ∀ x, P x → x = 3) : ∀ x y, P x → P y → x = y := by
  -- # Uniqueness proof, direct
  intro x y hx hy
  rw [h x hx, h y hy]

theorem uniqueness_by_contradiction (P : ℕ → Prop) (h : ∀ x y, P x → P y → ¬ x < y) (x y : ℕ) (hx : P x) (hy : P y) : x = y := by
  -- # Uniqueness proof, by contradiction [assume `hne : ¬x = y`, and derive a contradiction]
  by_contra hne
  -- ## Proof by cases [`x < y`, or `y < x`]
  rcases lt_or_gt_of_ne hne with h1 | h1
  -- ### Case 1 of 2: `x < y` · Derivation of a contradiction
  · exact h x y hx hy h1
  -- ### Case 2 of 2: `y < x` · Derivation of a contradiction
  · exact h y x hy hx h1

theorem subsingleton (s : Set ℕ) (h : ∀ x ∈ s, x = 0) : s.Subsingleton := by
  -- # Uniqueness proof, direct
  intro x hx y hy
  rw [h x hx, h y hy]

-- not a uniqueness proof: something is known of both together
theorem injectivity : Function.Injective (fun n : ℕ => 2 * n) := by
  -- # Automatic proof [`omega` proves what the other steps leave; Lean records no intermediate steps for it]
  intro x y hxy
  have h2 : 2 * x = 2 * y := hxy
  omega

theorem bijective (a : ℤ) : Function.Bijective (fun x : ℤ => x + a) := by
  -- # Direct proof
  constructor
  -- # Part 1 of 2, injectivity · Automatic proof [`omega` proves what the other steps leave; Lean records no intermediate steps for it]
  · intro x y hxy
    have : x + a = y + a := hxy
    omega
  -- # Part 2 of 2, surjectivity · Existence proof, by construction [the witness is `y - a`]
  · intro y
    exact ⟨y - a, by simp⟩

theorem unique_in_a_term : ∃! n : ℕ, n + 2 = 5 := by
  -- # Existence and uniqueness proof [the witness is `3`]
  -- ## Existence proof, by calculation [by `norm_num`]
  -- ## Uniqueness proof, automatic [found by `omega`; Lean records no intermediate steps]
  exact ⟨3, by norm_num, fun m hm => by omega⟩

/-! ### In two directions, from both sides, and more -/

theorem iff_both (p q : Prop) (hpq : p → q) (hqp : q → p) : p ↔ q := by
  -- # Proof in two directions
  constructor
  -- ## Forward direction
  -- # Forward direction · Direct proof
  · intro h
    exact hpq h
  -- ## Backward direction
  -- # Backward direction · Direct proof
  · intro h
    exact hqp h

theorem iff_at_the_end (p q : Prop) (h1 : p → q) (h2 : ¬ p → ¬ q) : p ↔ q := by
  -- # Proof in two directions
  have h3 : q → p := by
    -- # Proof by contradiction [assume `hp : ¬p`, and derive a contradiction]
    intro hq
    by_contra hp
    exact h2 hp hq
  exact ⟨h1, h3⟩

theorem direction_by_contradiction (s t : Set ℕ) (H : ∀ x ∈ s, x < 5) (H' : ∀ x ∈ t, 5 ≤ x) :
    (∀ n ∈ s, n ∈ t) ↔ (∀ n ∈ s, n ∈ t) ∧ Disjoint s t := by
  -- # Proof in two directions
  refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  -- ## Forward direction · Proof by contradiction [assume `hx : x ∈ s` and `hx' : x ∈ t`, and derive a contradiction]
  refine Set.disjoint_left.mpr fun x hx hx' => ?_
  exact absurd (H x hx) (not_lt.mpr (H' x hx'))

theorem direction_in_one (s t : Set ℕ) (H : ∀ x ∈ s, x < 5) (H' : ∀ x ∈ t, 5 ≤ x) : s ⊆ s ↔ Disjoint s t := by
  -- # Proof in two directions
  refine ⟨fun h => Set.disjoint_left.mpr fun x hx hx' => ?_, fun _ => subset_rfl⟩
  -- ## Forward direction · Proof by contradiction [assume `hx : x ∈ s` and `hx' : x ∈ t`, and derive a contradiction]
  exact absurd (H x hx) (not_lt.mpr (H' x hx'))

theorem direction_not_not (p q : Prop) (h : ¬¬q) : p ↔ p ∧ q := by
  -- # Proof in two directions
  refine ⟨fun hp => ⟨hp, ?_⟩, fun h => h.1⟩
  -- ## Forward direction · Proof by contradiction [assume `¬q`, and derive a contradiction]
  exact of_not_not fun hq => h hq

theorem to_false_as_claimed (n : ℕ) : n < 0 ↔ False := by
  -- # Proof in two directions
  refine ⟨fun h => ?_, fun h => h.elim⟩
  -- ## Forward direction · Derivation of a contradiction
  exact Nat.not_lt_zero n h

theorem set_ext (A B : Set ℕ) : A ∩ B = B ∩ A := by
  -- # Proof in two directions [after extensionality]
  ext x
  constructor
  -- ## Forward direction
  -- # Forward direction · Direct proof
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1⟩
  -- ## Backward direction
  -- # Backward direction · Direct proof
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1⟩

theorem set_antisymm (A B : Set ℕ) (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B := by
  -- # Proof by double inclusion
  apply Set.Subset.antisymm
  -- ## First inclusion · Direct proof
  · exact h1
  -- ## Second inclusion · Direct proof
  · exact h2

theorem two_inclusions (s t : Set ℕ) (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  -- # Proof by double inclusion
  refine Set.Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  -- ## First inclusion · Direct proof
  · exact (h x).1 hx
  -- ## Second inclusion · Direct proof
  · exact (h x).2 hx

theorem le_antisymm' (a b : ℕ) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  -- # Proof by two inequalities
  apply le_antisymm
  -- ## First inequality · Direct proof
  · exact h1
  -- ## Second inequality · Direct proof
  · exact h2

theorem two_inequalities_at_the_end (a b : ℕ) (h1 : a < b + 1) (h2 : b < a + 1) : a = b := by
  -- # Proof by two inequalities
  have h3 : a ≤ b := by omega
  have h4 : b ≤ a := by omega
  exact le_antisymm h3 h4

theorem one_inequality_left (a b : ℕ) (h1 : a ≤ b) (h2 : b < a + 1) : a = b := by
  -- # Proof by two inequalities
  refine le_antisymm h1 ?_
  have := h2
  omega

theorem not_two_inclusions (s t : Finset ℕ) (h : s ⊆ t) (h' : t ⊆ s) : s.card = t.card := by
  -- # Proof by two inequalities
  apply le_antisymm (Finset.card_le_card ?_) (Finset.card_le_card ?_)
  -- ## First inequality · Direct proof
  · exact h
  -- ## Second inequality · Direct proof
  · exact h'

-- divisibility both ways
theorem dvd_both {a b : ℕ} (h : a ∣ b) (h' : b ∣ a) : a = b := by
  -- # Proof by divisibility both ways
  apply Nat.dvd_antisymm
  -- ## First divisibility · Direct proof
  · exact h
  -- ## Second divisibility · Direct proof
  · exact h'

theorem tfae_cycle (p q r : Prop) (h1 : p → q) (h2 : q → r) (h3 : r → p) : [p, q, r].TFAE := by
  -- # Equivalence proof [by implications that lead from each statement to every other]
  tfae_have 1 → 2 := h1
  tfae_have 2 → 3 := h2
  tfae_have 3 → 1 := h3
  tfae_finish

theorem wlog_order (a b : ℕ) : a * b = b * a ∧ (a ≤ b ∨ b ≤ a) := by
  -- # Proof without loss of generality [assume `a ≤ b`]
  wlog h : a ≤ b with H
  -- ## Why that case is enough
  -- # Why that case is enough · Direct proof
  · have := H b a (by omega)
    omega
  -- ## The case assumed · Direct proof
  · exact ⟨mul_comm a b, Or.inl h⟩

theorem directions_in_a_term (a b : ℕ) : a = b ↔ b = a :=
  -- # Forward direction
  ⟨by
    -- # Forward direction · Direct proof
    intro h
    -- # Backward direction
    exact h.symm, by
    -- # Backward direction · Direct proof
    intro h
    exact h.symm⟩

theorem directions_by_name (a b : ℕ) : a = b ↔ b = a where
  -- # Forward direction
  mp := by
    -- # Forward direction · Direct proof
    intro h
    exact h.symm
  -- # Backward direction
  mpr := by
    -- # Backward direction · Direct proof
    intro h
    exact h.symm

theorem one_direction_in_steps (a b : ℕ) : a = b ↔ b = a :=
  ⟨fun h => h.symm, by
    -- # Backward direction · Direct proof
    intro h
    exact h.symm⟩

-- The block proves something on the way, and neither of the two directions.
theorem no_direction_of_the_claim (a b : ℕ) (h : a < b) : a + 1 ≤ b ↔ 0 < b :=
  -- # Direct proof
  ⟨fun _ => Nat.lt_of_le_of_lt (by exact Nat.zero_le a) h, fun _ => h⟩

theorem inclusions_after_rewriting (A B : Set ℕ) (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  -- # Proof by double inclusion
  rw [Set.Subset.antisymm_iff]
  constructor
  -- ## First inclusion · Direct proof
  · exact fun x hx => (h x).1 hx
  -- ## Second inclusion · Direct proof
  · exact fun x hx => (h x).2 hx

theorem sides_in_a_term (a b : ℕ) (h : a ≤ b) (k : b ≤ a) : a = b := by
  -- # Proof by two inequalities
  -- ## First inequality · Automatic proof [found by `omega`; Lean records no intermediate steps]
  -- ## Second inequality · Direct proof
  exact le_antisymm (by omega) (by exact k)

theorem sides_turned_in_a_term (a b : ℕ) (h : a ≤ b) (k : b ≤ a) : a = b := by
  -- # Proof by two inequalities
  -- ## First inequality · Direct proof
  -- ## Second inequality · Direct proof
  exact ge_antisymm (by exact k) (by exact h)

theorem inclusions_after_a_step (A B : Set ℕ) (P : Set ℕ → Prop) (hA : P A) (h : ∀ x, x ∈ A ↔ x ∈ B) : P B := by
  -- # Proof by double inclusion [the claim comes down to `B = A`]
  convert hA using 1
  apply Set.Subset.antisymm
  -- ## First inclusion · Direct proof
  · exact fun x hx => (h x).2 hx
  -- ## Second inclusion · Direct proof
  · exact fun x hx => (h x).1 hx

theorem directions_after_a_step (p q : ℕ → Prop) (h : ∀ n, p n ↔ q n) : p = q := by
  -- # Proof in two directions [after extensionality: the claim comes down to `p n ↔ q n`]
  refine funext fun n => propext ?_
  constructor
  -- ## Forward direction · Direct proof
  · exact (h n).1
  -- ## Backward direction · Direct proof
  · exact (h n).2

theorem two_names_for_values (f : ℕ → ℕ) (x y : ℕ) (hx : 0 < f x) (hy : 0 < f y) (h : f x ≤ f y) (h' : f y ≤ f x) : f x = f y := by
  -- # Proof by two inequalities
  set a := f x
  set b := f y
  have ha : 0 < a := hx
  have hb : 0 < b := hy
  exact Nat.le_antisymm h h'

theorem cases_in_each_direction (p q : Prop) (h : p ↔ q) : p ∨ q ↔ q ∨ p := by
  -- # Proof in two directions
  -- # Proof in two directions
  -- ## Proof by cases [2 cases each time]
  constructor <;> rintro (k | k)
  · exact Or.inr k
  · exact Or.inl k
  · exact Or.inr k
  · exact Or.inl k

theorem extensionality_after_a_step (s t : Set ℕ) (h : ∀ x, x ∈ s ↔ x ∈ t) : sᶜ = tᶜ := by
  -- # Direct proof, by reduction [it comes down to `s = t`, and by extensionality to `x ∈ s ↔ x ∈ t`]
  refine congrArg _ ?_
  apply Set.ext
  intro x
  have k := h x
  -- # Proof in two directions
  constructor
  -- ## Forward direction · Direct proof
  · exact k.1
  -- ## Backward direction · Direct proof
  · exact k.2

/-! ### Definitions and terms with several blocks of tactics -/

def object_with_two_facts (n : ℕ) : {m : ℕ // n ≤ m ∧ 0 < m} :=
  -- # Proof by simplification [by `simp`]
  -- # Proof by simplification [by `simp`]
  ⟨n + 1, by simp, by simp⟩

def object_with_facts_in_steps (n : ℕ) : {m : ℕ // n ≤ m ∧ 0 < m} :=
  -- # Proof by simplification [by `simp`]
  -- # Proof by cases [`n = 0`, or `n > 0`]
  ⟨n + 1, by simp, by
    -- # Proof by cases [`n = 0`, or `n > 0`]
    rcases Nat.eq_zero_or_pos n with h | h
    -- ## Case 1 of 2: `n = 0` · Proof by simplification [by `simp`]
    · simp
    -- ## Case 2 of 2: `n > 0` · Direct proof
    · exact Nat.succ_pos n⟩

theorem blocks_in_a_term (a b : ℕ) (h : a ≤ b) : a ≤ b + 1 ∧ ¬ b < a ∧ ∃ c, a ≤ c ∧ b ≤ c :=
  -- # Automatic proof [found by `omega`; Lean records no intermediate steps]
  -- # Proof by contradiction [the claim denies `hba : b < a`: assume it, and derive a contradiction]
  ⟨by omega, by
    -- # Proof by contradiction [the claim denies `hba : b < a`: assume it, and derive a contradiction]
    intro hba
    -- # Existence proof [the witness is `b`]
    exact absurd h (Nat.not_le.mpr hba), by
    -- # Existence proof [the witness is `b`]
    have k : b ≤ b := Nat.le_refl b
    exact ⟨b, h, k⟩⟩

theorem blocks_that_reduce (p : ℕ → Prop) (h : p 2) : (∃ n, p n) ∧ (True ∧ ∃ n, p (n + 1)) :=
  -- # Existence proof, by construction [the witness is `2`]
  -- # Existence proof, by construction [the claim comes down to `∃ n, p (n + 1)`: the witness is `1`]
  ⟨by exact ⟨2, h⟩, by
    -- # Direct proof, by reduction [it comes down to `∃ n, p (n + 1)`]
    refine ⟨trivial, ?_⟩
    -- # Existence proof, by construction [the witness is `1`]
    exact ⟨1, h⟩⟩

/-! ### Side conditions, other orders, and what is enough -/

-- what a rule of a rewrite asks for is set apart from the claim that the rewrite leaves
theorem conditions_of_a_rewrite (a b c : ℝ) (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  -- # Direct proof
  rw [div_le_iff₀]
  -- # Direct proof, continued
  · have k : a ≤ b * c := h
    exact k
  -- # Side condition · Direct proof
  · have k : 0 < c := hc
    exact k

-- where the rewrite itself closes the claim, all that is left are conditions
theorem only_a_condition (a c : ℝ) (hc : 0 < c) : a * c / c = a := by
  -- # Direct proof
  rw [mul_div_cancel_right₀]
  -- ## Side condition · Direct proof
  have k : 0 < c := hc
  exact k.ne'

theorem only_conditions (a b c : ℝ) (hc : 0 < c) (hb : 0 < b) : a * c / c = a * b / b := by
  -- # Direct proof
  rw [mul_div_cancel_right₀, mul_div_cancel_right₀]
  -- # Side condition · Direct proof
  · have k : 0 < b := hb
    exact k.ne'
  -- # Side condition · Direct proof
  · have k : 0 < c := hc
    exact k.ne'

-- a step that only puts the goals in another order is no part of either argument
theorem arranged (a b : ℕ) (h : a ≤ b) : a ≤ b + 1 ∧ 0 < b + 1 := by
  -- # Direct proof
  constructor
  swap
  -- # Part 2 of 2 · Direct proof
  · have k : 0 < b + 1 := Nat.succ_pos b
    exact k
  -- # Part 1 of 2 · Direct proof
  · have k : a ≤ b + 1 := Nat.le_succ_of_le h
    exact k

theorem arranged_first (a b : ℕ) (h : a ≤ b) : a ≤ b + 1 ∧ 0 < b + 1 := by
  -- # Direct proof
  apply And.intro
  swap
  -- ## Part 2 of 2 · Direct proof
  exact Nat.succ_pos b
  -- ## Part 1 of 2 · Direct proof
  have k : a ≤ b + 1 := Nat.le_succ_of_le h
  exact k

theorem classical_first (p : Prop) (h : ¬¬p) : p := by
  -- # Proof by contradiction [assume `k : ¬p`, and derive a contradiction]
  classical
  by_contra k
  exact h k

-- why the new claim is enough comes first, and the proof goes on with the new claim
theorem enough_first (a b : ℕ) (h : a < b) : a ≤ b + 1 := by
  -- # Direct proof
  suffices k : a ≤ b by
    -- # Why that is enough · Direct proof
    have k' : a ≤ b + 1 := Nat.le_succ_of_le k
    exact k'
  have k : a ≤ b := h.le
  exact k

theorem enough_by_contradiction (a b : ℕ) (h : a < b) : a ≤ b + 1 := by
  -- # Direct proof
  suffices k : a ≤ b by
    -- # Why that is enough · Proof by contradiction [assume `k' : ¬a ≤ b + 1`, and derive a contradiction]
    by_contra k'
    omega
  exact h.le

-- two distinctions in one step: the cases in all, and further down what each of them goes through
theorem cases_in_all (a b : Fin 2) : a + b = b + a := by
  -- # Proof by exhaustion [4 cases in all, each checked]
  -- # Proof by exhaustion [2 possible values of `a`, each checked]
  -- ## Proof by exhaustion [2 possible values each time, each checked]
  fin_cases a <;> fin_cases b <;> rfl

theorem cases_in_all_set_out (a b : Fin 2) : (a + b).val = (b + a).val := by
  -- # Proof by exhaustion [4 cases in all, each checked]
  -- # Proof by exhaustion [2 possible values of `a`, each checked]
  -- ## Proof by exhaustion [2 possible values each time, each checked]
  fin_cases a <;> fin_cases b
  -- ## Case 1 of 4 · Direct proof
  · rfl
  -- ## Case 2 of 4 · Direct proof
  · rfl
  -- ## Case 3 of 4 · Direct proof
  · rfl
  -- ## Case 4 of 4 · Direct proof
  · rfl

-- what Lean finds itself is no witness that the proof gives
theorem found_by_lean : ∃ n : ℕ, ∃ _ : Decidable (n = 0), n = 0 := by
  -- # Existence proof, by construction [the witness is `0`]
  have h : 0 = 0 := rfl
  exact ⟨0, inferInstance, h⟩

-- what is denied is taken apart at once: no single fact is the one assumed
theorem denial_of_a_pair (s : Set ℕ) (h : ∀ x ∈ s, x < 3) : ∀ x, ¬(x ∈ s ∧ 3 ≤ x) := by
  -- # Proof by contradiction [assume what the claim denies, and derive a contradiction]
  intro x ⟨h1, h2⟩
  have k : x < 3 := h x h1
  exact absurd k (not_lt.mpr h2)

theorem denial_with_facts (s : Set ℕ) (h : ∀ x ∈ s, x < 3) : ∀ x ∈ s, x ≠ 3 := by
  -- # Proof by contradiction [the claim denies `hx' : x = 3`: assume it, and derive a contradiction]
  intro x hx hx'
  have k : x < 3 := h x hx
  omega

-- the first part is taken up again after the second
theorem in_turns (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  -- # Direct proof
  constructor
  -- ## Part 1 of 2 · Direct proof
  have h1 : p ∧ p := ⟨hp, hp⟩
  swap
  -- ## Part 2 of 2 · Direct proof
  have h2 : q ∧ q := ⟨hq, hq⟩
  exact h2.1
  -- ## Direct proof, continued
  exact h1.1

-- the object is given for another statement than the claim
theorem from_another_existence (p : ℕ → Prop) (h : ∃ n, p (n + 1)) : ∃ m, p m := by
  -- # Existence proof [the claim comes down to `∃ n, p (n + 1)`: the witness is `n`]
  suffices k : ∃ n, p (n + 1) by
    -- # Why that is enough · Existence proof [the witness is `n + 1`]
    obtain ⟨n, hn⟩ := k
    exact ⟨n + 1, hn⟩
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hn⟩

theorem another_order (p : ℕ → ℕ → Prop) (h : p 1 2) : ∃ m n, p m n := by
  -- # Existence proof, by construction [the claim comes down to `∃ b a, p a b`: the witnesses are `2` and `1`]
  rw [exists_comm]
  exact ⟨2, 1, h⟩

-- what is enough comes in two cases, and they have goals of their own
theorem enough_in_either_case (p : ℕ → Prop) (h : ∃ n, p n ∨ p (n + 1)) : ∃ n, p n := by
  -- # Existence proof [the claim comes down to `∃ n, p n ∨ p (n + 1)`: the witness is `n`]
  rsuffices ⟨n, hn | hn⟩ : ∃ n, p n ∨ p (n + 1)
  -- ## Why that is enough, part 1 of 2 · Existence proof [the witness is `n`]
  · exact ⟨n, hn⟩
  -- ## Why that is enough, part 2 of 2 · Existence proof [the witness is `n + 1`]
  · exact ⟨n + 1, hn⟩
  -- # Existence proof, continued
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hn⟩

-- the start and the assumption are written as one step
theorem an_argument_after_a_start (p q : ℕ → Prop) (h : ∀ n, ¬q n → ¬p n) (h0 : ∀ n, p n) : ∀ n, q n := by
  -- # Direct proof, in preparation
  have k1 : p 0 := h0 0
  have k2 : p 1 := h0 1
  -- # Proof by contradiction [assume `x : ¬q n`, and derive a contradiction]
  -- # Direct proof, in preparation, continued
  -- # Proof by contradiction [assume `x : ¬q n`, and derive a contradiction]
  intro n <;> by_contra x
  exact h n x (h0 n)

-- the split and the assumption are one step
theorem split_before_an_argument (p q r : Prop) (hr : ¬r) (h : p ∨ q → r) : ¬p ∧ ¬q := by
  -- # Proof by contradiction [the claim comes down to 2 denials: assume each time what is denied, and derive a contradiction]
  -- # Proof by contradiction [the claim comes down to 2 denials: assume each time what is denied, and derive a contradiction]
  constructor <;> intro k
  · exact hr (h (Or.inl k))
  · exact hr (h (Or.inr k))

/-! ### Where nothing is said -/

/-- `constructor`, under a name of one's own -/
macro "both" : tactic => `(tactic| constructor)

/-- `cases`, under a name of one's own -/
macro "either " h:ident : tactic => `(tactic| cases $h:ident)

-- what a tactic of one's own does is read from the proof Lean built: here it is more than a direct step, and nothing is said
theorem by_a_tactic_of_ones_own (p q : Prop) (h : p ∨ q) : q ∨ p := by
  either h
  · exact Or.inr ‹p›
  · exact Or.inl ‹q›

-- and here it is not
theorem and_by_a_tactic_of_ones_own (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  both
  · exact hp
  · exact hq

-- without steps there is nothing to name
theorem as_a_term (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

macro "obvious" : tactic => `(tactic| exact Nat.le_refl _)

theorem by_an_unknown_tactic (n : ℕ) : n ≤ n := by
  obvious

-- a proof that Lean does not accept is not named either
theorem unfinished (n : ℕ) : n < n + 1 := by
  by_contra h
  sorry

end Principles
