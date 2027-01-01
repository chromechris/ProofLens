import Mathlib
/-! What `prooflens/conventions.py` tells a reader about the values Lean gives where a formula on paper
has none. Each is proved here from Mathlib: `lake env lean` on this file, in a project with Mathlib, must
report nothing. -/
open MeasureTheory

-- division
example (x : ℝ) : x / 0 = 0 := div_zero x
example {K : Type*} [Field K] : (0 : K)⁻¹ = 0 := inv_zero
example (x : ENNReal) (h : x ≠ 0) : x / 0 = ⊤ := ENNReal.div_zero h
example {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K] (A : Matrix n n K) (h : A.det = 0) : A⁻¹ = 0 := by
  apply Matrix.nonsing_inv_apply_not_isUnit; simp [h]
-- derivatives
example (f : ℝ → ℝ) (x : ℝ) (h : ¬DifferentiableAt ℝ f x) : deriv f x = 0 := deriv_zero_of_not_differentiableAt h
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E)
    (h : ¬DifferentiableAt ℝ f x) : fderiv ℝ f x = 0 := fderiv_zero_of_not_differentiableAt h
example (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) (h : ¬DifferentiableWithinAt ℝ f s x) : derivWithin f s x = 0 :=
  derivWithin_zero_of_not_differentiableWithinAt h
example (f : ℝ → ℝ) (n : ℕ) : iteratedDeriv (n + 1) f = deriv (iteratedDeriv n f) := iteratedDeriv_succ
-- sums and products
example (f : ℕ → ℝ) (h : ¬Summable f) : ∑' n, f n = 0 := tsum_eq_zero_of_not_summable h
example (f : ℕ → ℝ) (h : ¬Multipliable f) : ∏' n, f n = 1 := tprod_eq_one_of_not_multipliable h
example (f : ℕ → ℝ) : Summable f ↔ Summable (fun n => |f n|) := summable_abs_iff.symm
example (f : ℕ → ℝ) (h : (Function.support f).Infinite) : ∑ᶠ n, f n = 0 := finsum_of_infinite_support h
-- integrals
example (f : ℝ → ℝ) (μ : Measure ℝ) (h : ¬Integrable f μ) : ∫ x, f x ∂μ = 0 := integral_undef h
example (f : ℝ → ℝ) (a b : ℝ) (h : ¬IntervalIntegrable f volume a b) : ∫ x in a..b, f x = 0 := intervalIntegral.integral_undef h
example (f : ℝ → ℝ) (μ : Measure ℝ) (h : Integrable f μ) : Integrable (fun x => |f x|) μ := h.abs
-- averages: the integral divided by the measure of all that they are taken over, 0 where that is 0 or infinite
example {α : Type*} [MeasurableSpace α] (f : α → ENNReal) (μ : Measure α) : ⨍⁻ x, f x ∂μ = (∫⁻ x, f x ∂μ) / μ Set.univ := laverage_eq μ f
example {α : Type*} [MeasurableSpace α] (f : α → ENNReal) (s : Set α) (μ : Measure α) : ⨍⁻ x in s, f x ∂μ = (∫⁻ x in s, f x ∂μ) / μ s :=
  setLAverage_eq μ f s
example {α : Type*} [MeasurableSpace α] (f : α → ℝ) (μ : Measure α) : ⨍ x, f x ∂μ = (μ.real Set.univ)⁻¹ * ∫ x, f x ∂μ := by simp [average_eq]
example {α : Type*} [MeasurableSpace α] (f : α → ℝ) (s : Set α) (μ : Measure α) : ⨍ x in s, f x ∂μ = (μ.real s)⁻¹ * ∫ x in s, f x ∂μ := by
  simp [setAverage_eq]
example (f : ℝ → ℝ) (a b : ℝ) : ⨍ x in a..b, f x = (b - a)⁻¹ * ∫ x in a..b, f x := by simp [interval_average_eq]
example {α : Type*} [MeasurableSpace α] (f : α → ENNReal) (μ : Measure α) (h : μ Set.univ = 0 ∨ μ Set.univ = ⊤) : ⨍⁻ x, f x ∂μ = 0 := by
  rcases h with h | h
  · simp [laverage_eq, Measure.measure_univ_eq_zero.1 h]
  · simp [laverage, h]
example {α : Type*} [MeasurableSpace α] (f : α → ℝ) (μ : Measure α) (h : μ Set.univ = 0 ∨ μ Set.univ = ⊤) : ⨍ x, f x ∂μ = 0 := by
  rcases h with h | h <;> simp [average_eq, Measure.real, h]
example (f : ℝ → ℝ) (μ : Measure ℝ) (h : ¬Integrable f μ) : ⨍ x, f x ∂μ = 0 := by simp [average_eq, integral_undef h]
-- functions of a real number
example (x : ℝ) (h : x < 0) : √x = 0 := Real.sqrt_eq_zero_of_nonpos h.le
example (x : ℝ) : Real.log x = Real.log |x| := (Real.log_abs x).symm
example : Real.log 0 = 0 := Real.log_zero
example : Complex.log 0 = 0 := Complex.log_zero
example (x : ℝ) (h : 1 ≤ x) : Real.arcsin x = Real.pi / 2 := Real.arcsin_of_one_le h
example (x : ℝ) (h : x ≤ -1) : Real.arcsin x = -(Real.pi / 2) := Real.arcsin_of_le_neg_one h
example (x : ℝ) (h : 1 ≤ x) : Real.arccos x = 0 := Real.arccos_of_one_le h
example (x : ℝ) (h : x ≤ -1) : Real.arccos x = Real.pi := Real.arccos_of_le_neg_one h
-- bounds
example (s : Set ℝ) (h : ¬BddAbove s) : sSup s = 0 := Real.sSup_of_not_bddAbove h
example (s : Set ℝ) (h : ¬BddBelow s) : sInf s = 0 := Real.sInf_of_not_bddBelow h
example : sSup (∅ : Set ℝ) = 0 := Real.sSup_empty
example : sInf (∅ : Set ℝ) = 0 := Real.sInf_empty
example (s : Set ℕ) (h : ¬BddAbove s) : sSup s = 0 := Nat.sSup_of_not_bddAbove h
example : sInf (∅ : Set ℕ) = 0 := Nat.sInf_empty
example (f : ℕ → ℝ) (h : ¬BddAbove (Set.range f)) : ⨆ n, f n = 0 := Real.iSup_of_not_bddAbove h
-- numbers of elements and the like
example (α : Type*) [Infinite α] : Nat.card α = 0 := Nat.card_eq_zero_of_infinite
example (s : Set ℕ) (h : s.Infinite) : s.ncard = 0 := h.ncard
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (h : ¬FiniteDimensional K V) : Module.finrank K V = 0 :=
  Module.finrank_of_not_finite h
example {G : Type*} [Group G] (x : G) (h : ¬IsOfFinOrder x) : orderOf x = 0 := orderOf_eq_zero h
example {G : Type*} [Group G] (H : Subgroup G) (h : ¬H.FiniteIndex) : H.index = 0 := by
  by_contra h'; exact h ⟨h'⟩
-- infinity as a number, whole numbers, polynomials
example : (⊤ : ENNReal).toReal = 0 := ENNReal.toReal_top
example : (⊤ : EReal).toReal = 0 := EReal.toReal_top
example : (⊥ : EReal).toReal = 0 := EReal.toReal_bot
example (μ : Measure ℝ) (s : Set ℝ) (h : μ s = ⊤) : μ.real s = 0 := by simp [Measure.real, h]
example (n : ℤ) (h : n < 0) : n.toNat = 0 := Int.toNat_of_nonpos h.le
example {R : Type*} [Semiring R] : (0 : Polynomial R).natDegree = 0 := Polynomial.natDegree_zero
example {R : Type*} [Semiring R] : (0 : Polynomial R).degree = ⊥ := Polynomial.degree_zero
example (p : ℕ) : padicValNat p 0 = 0 := by simp [padicValNat]
example {A B : Type*} [Field A] [Ring B] [Algebra A B] (x : B) (h : ¬IsIntegral A x) : minpoly A x = 0 := minpoly.eq_zero h
-- arithmetic in Fin n goes round
example (n : ℕ) (i j : Fin n) : (i + j).val = (i.val + j.val) % n := Fin.val_add i j
example (n : ℕ) (i j : Fin n) : ((i - j).val : ℤ) = ((i.val : ℤ) - j.val) % n := Fin.coe_int_sub_eq_mod i j
example (n : ℕ) : Fin.last n + 1 = 0 := Fin.last_add_one n
-- more
example : (0 : ENNReal) / 0 = 0 := by simp
example : (⊤ : ENNReal) / ⊤ = 0 := by simp
example (f : ℕ → ℝ) (s : Set ℕ) (n : ℕ) (h : n ∉ s) : ⨆ (_ : n ∈ s), f n = 0 := by simp [h]
example (f : ℕ → ℝ) (s : Set ℕ) (n : ℕ) (h : n ∉ s) : ⨅ (_ : n ∈ s), f n = 0 := by simp [h]
example (u : ℕ → ℝ) : Filter.limsup u Filter.atTop = sInf {a | ∀ᶠ n in Filter.atTop, u n ≤ a} := Filter.limsup_eq
example (u : ℕ → ℝ) : Filter.liminf u Filter.atTop = sSup {a | ∀ᶠ n in Filter.atTop, a ≤ u n} := Filter.liminf_eq
example {R : Type*} [CommRing R] [IsDomain R] : (0 : Polynomial R).roots = 0 := Polynomial.roots_zero
example (s : Set ℝ) (h : ¬Bornology.IsBounded s) : Metric.diam s = 0 := Metric.diam_eq_zero_of_unbounded h
example (x : ℝ) : Metric.infDist x (∅ : Set ℝ) = 0 := Metric.infDist_empty
example : Real.tan (Real.pi / 2) = 0 := Real.tan_pi_div_two
example (n : ℕ) : Real.Gamma (-n) = 0 := Real.Gamma_neg_nat_eq_zero n
example (n : ℕ) : Complex.Gamma (-n) = 0 := Complex.Gamma_neg_nat_eq_zero n
example {K : Type*} [Field K] (x : K) : x⁻¹ ^ 1 = 1 / x := by simp
example (f : ℕ → ℝ) (h : (Function.mulSupport f).Infinite) : ∏ᶠ n, f n = 1 := finprod_of_infinite_mulSupport h
example (y : ℝ) (h : y ≠ 0) : (0 : ℝ) ^ y = 0 := Real.zero_rpow h
example {Ω : Type*} {m m0 : MeasurableSpace Ω} (μ : Measure Ω) (f : Ω → ℝ) (h : ¬Integrable f μ) : μ[f | m] = 0 := condExp_of_not_integrable h
example (x y : ENNReal) (h : x ≤ y) : x - y = 0 := tsub_eq_zero_of_le h
example (x y : NNReal) (h : x ≤ y) : x - y = 0 := tsub_eq_zero_of_le h
example : (⊤ : ENNReal) - ⊤ = 0 := by simp
example : (⊤ : EReal) + ⊥ = ⊥ := EReal.add_bot ⊤
example : (⊤ : EReal) - ⊤ = ⊥ := by simp [sub_eq_add_neg]
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] (f : X → Y) (a : X) (b : Y)
    (h : Filter.Tendsto f (nhds a) (nhds b)) : f a = b := eq_of_tendsto_nhds h
example : (0 : ℕ) ∈ (Set.univ : Set ℕ) := trivial
example (p q : Polynomial ℝ) : q * (p / q) + p % q = p := EuclideanDomain.div_add_mod p q
example {R : Type*} [CommRing R] (p q : Polynomial R) (h : ¬q.Monic) : p /ₘ q = 0 := Polynomial.divByMonic_eq_of_not_monic p h
example {R : Type*} [CommRing R] (p q : Polynomial R) (h : ¬q.Monic) : p %ₘ q = p := Polynomial.modByMonic_eq_of_not_monic p h
example (x : ℝ) (h : x < 0) : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos h.le
example (x : ℝ) (h : x < 0) : ⌈x⌉₊ = 0 := Nat.ceil_eq_zero.2 h.le
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) (c : ℂ) : inner ℂ x (c • y) = c * inner ℂ x y :=
  inner_smul_right x y c
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) (c : ℂ) :
    inner ℂ (c • x) y = (starRingEnd ℂ) c * inner ℂ x y := inner_smul_left x y c
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) : InnerProductGeometry.angle 0 x = Real.pi / 2 :=
  InnerProductGeometry.angle_zero_left x
example : ∏' _n : Unit, (0 : ℝ) = 0 := by simp
example : ⨆ x ∈ ({1} : Set ℝ), (-x : ℝ) = 0 := by
  have h : ∀ x : ℝ, (⨆ _ : x ∈ ({1} : Set ℝ), (-x : ℝ)) = if x = 1 then -1 else 0 := by
    intro x; by_cases hx : x = 1 <;> simp [hx]
  simp only [h]
  apply le_antisymm
  · exact Real.iSup_le (fun x => by split_ifs <;> norm_num) le_rfl
  · have hb : BddAbove (Set.range fun x : ℝ => if x = 1 then (-1 : ℝ) else 0) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; dsimp only; split_ifs <;> norm_num⟩
    simpa using le_ciSup hb 2
example : ⨆ x : ({1} : Set ℝ), (-(x : ℝ)) = -1 := by simp
example {Ω : Type*} {m m0 : MeasurableSpace Ω} (μ : Measure Ω) (f : Ω → ℝ) (h : ¬m ≤ m0) : μ[f | m] = 0 := condExp_of_not_le h
example {Ω : Type*} {m m0 : MeasurableSpace Ω} (μ : Measure Ω) (f : Ω → ℝ) (hm : m ≤ m0) (h : ¬SigmaFinite (μ.trim hm)) :
    μ[f | m] = 0 := condExp_of_not_sigmaFinite hm h
example {Ω : Type*} {m m0 : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → ENNReal) (h : ¬m ≤ m0) : P⁻[X | m] = 0 := condLExp_of_not_le h
example {Ω : Type*} {m m0 : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → ENNReal) (hm : m ≤ m0) (h : ¬SigmaFinite (P.trim hm)) :
    P⁻[X | m] = 0 := condLExp_of_not_sigmaFinite hm h
example {α : Type*} [ConditionallyCompleteLinearOrder α] (s : Set α) (h : ¬BddAbove s) : sSup s = sSup ∅ := csSup_of_not_bddAbove h
example {α : Type*} [ConditionallyCompleteLinearOrder α] (s : Set α) (h : ¬BddBelow s) : sInf s = sInf ∅ := csInf_of_not_bddBelow h
-- the three signs of a norm
example {E : Type*} [SeminormedAddCommGroup E] (x : E) : ((‖x‖₊ : NNReal) : ℝ) = ‖x‖ := coe_nnNorm x
example {E : Type*} [SeminormedAddCommGroup E] (x : E) : ‖x‖ₑ = ENNReal.ofReal ‖x‖ := (ofReal_norm x).symm
example {E : Type*} [SeminormedAddCommGroup E] (x : E) : ‖x‖ₑ.toReal = ‖x‖ := toReal_eNorm x
-- topologies and complex numbers
open Topology in example {X : Type*} (s t : TopologicalSpace X) : s ≤ t ↔ ∀ u, IsOpen[t] u → IsOpen[s] u := Iff.rfl
open ComplexOrder in example (z w : ℂ) : z ≤ w ↔ z.re ≤ w.re ∧ z.im = w.im := Complex.le_def
open ComplexOrder in example (z w : ℂ) : z < w ↔ z.re < w.re ∧ z.im = w.im := Complex.lt_def
example {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) : f 1 = 1 := map_one f
-- the wordings of structures that are easily made too weak
example (α : Type*) [CommMonoidWithZero α] [UniqueFactorizationMonoid α] : IsCancelMulZero α := inferInstance
example (α : Type*) [Preorder α] [SuccOrder α] (a b : α) (h : a < b) : a < Order.succ a ∧ Order.succ a ≤ b :=
  ⟨Order.lt_succ_of_not_isMax h.not_isMax, Order.succ_le_of_lt h⟩
example (α : Type*) [Add α] [LE α] [CanonicallyOrderedAdd α] (a b : α) : a ≤ b + a := le_add_self
example (R : Type*) [CommRing R] (I J : Ideal R) : IsCoprime I J ↔ I ⊔ J = ⊤ := Ideal.isCoprime_iff_sup_eq
example (A : Type*) [Ring A] (S T : Subring A) : Disjoint S T ↔ S ⊓ T = ⊥ := disjoint_iff
example (f : ℝ → ℝ) : (fun x => f x)⁻¹ = fun x => (f x)⁻¹ := rfl
-- real powers
example (x y : ℝ) (h : x < 0) : x ^ y = Real.exp (Real.log x * y) * Real.cos (y * Real.pi) := Real.rpow_def_of_neg h y
example : (0 : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero 0
example (x : ℝ) (h : Real.cos x = 0) : Real.tan x = 0 := by simp [Real.tan_eq_sin_div_cos, h]
example (x y : ℝ) (h : x < 0) : x ^ y = Real.exp (y * Real.log |x|) * Real.cos (Real.pi * y) := by
  rw [Real.rpow_def_of_neg h, Real.log_abs, mul_comm y, mul_comm y]
example (p : ℕ) : padicValInt p 0 = 0 := by simp [padicValInt]
example (p : ℕ) : padicValRat p 0 = 0 := by simp [padicValRat, padicValInt]
example (y : ℝ) (h : y ≠ 0) : (0 : NNReal) ^ y = 0 := NNReal.zero_rpow h
example (y : ℝ) (h : y < 0) : (0 : ENNReal) ^ y = ⊤ := ENNReal.zero_rpow_of_neg h
example (y : ℝ) (h : y < 0) : (⊤ : ENNReal) ^ y = 0 := ENNReal.top_rpow_of_neg h
example : (0 : ENNReal) ^ (0 : ℝ) = 1 := ENNReal.rpow_zero
-- complex powers
example (x y : ℂ) (h : x ≠ 0) : x ^ y = Complex.exp (y * Complex.log x) := by rw [Complex.cpow_def_of_ne_zero h, mul_comm]
example (x : ℂ) : (Complex.log x).im ∈ Set.Ioc (-Real.pi) Real.pi := ⟨Complex.neg_pi_lt_log_im x, Complex.log_im_le_pi x⟩
example (x : ℂ) (h : x ≠ 0) : Complex.exp (Complex.log x) = x := Complex.exp_log h
example : (0 : ℂ) ^ (0 : ℂ) = 1 := Complex.cpow_zero 0
example (y : ℂ) (h : y ≠ 0) : (0 : ℂ) ^ y = 0 := Complex.zero_cpow h
-- products are read from the left, and there are multiplications for which that matters
example {A : Type*} [NonUnitalNonAssocSemiring A] (a b c : A) : a * b * c = (a * b) * c := rfl
example : ∃ (M : Type) (_ : Mul M) (a b c : M), a * b * c ≠ a * (b * c) := ⟨ℤ, ⟨fun a b => a - b⟩, 0, 0, 1, by decide⟩
