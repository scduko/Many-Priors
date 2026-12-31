/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.EqualValues.Interaction
public import EveryPrior.ForMathlib.Laplace
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-!
# Recovering likelihoods

The analytic core of the proof of Theorem 1. Let `F` be a function of state weights that is
homogeneous of degree one, depends only on the coordinates in a set `S` of at least two states,
vanishes if one of them is zero, and is not identically zero. If two finite measures on beliefs
give `F(y ⊙ b)` the same integral for every `y ≥ 0`, then, on the beliefs that are positive on `S`,
they give the same measure on the log ratios `log (b_i / b_k)` after weighting by `b_k`.

## Main definitions

* `IsJointKernel F S β`: the conditions on `F`, with the growth condition
  `|F(y)| ≤ C (max y)^(1-β) (min y)^β`. The Lipschitz case is `β = 1`. Proposition S1 uses `β < 1`.
* `ratioLaw S k μ`: the `b_k`-weighted distribution of the log ratios on the beliefs that are
  positive on `S`.

## Main statements

* `recover_ratioLaw`: **Lemma 2**, for `β > 1 - 1/|S|`.
* `integral_prod_rpow_eq`: **eq. (A.2)**, the equality of the moments.

## Implementation notes

Lemma 2 is about a signed measure `D`. Here `D = μ - ν` for two finite measures `μ` and `ν`, and the
conclusion is that they have the same distribution of log ratios. Exponentiating gives the last
statement of Lemma 2, and integrating exponentials of the log ratios gives eq. (A.2).

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Lemma 2.
-/

@[expose] public section

open MeasureTheory Filter Topology MathEconLib.Probability
open scoped ENNReal

namespace MathEconLib.Information

/-! ### An integrability fact -/

private lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable fun x : ℝ => Real.exp (-a * |x|) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic ha 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    simp only [abs_of_nonpos (Set.mem_Iic.1 hx)]; ring_nf
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 ha) 0).congr_fun (fun x hx => ?_)
      measurableSet_Ioi
    simp only [abs_of_pos (Set.mem_Ioi.1 hx)]

private lemma integrable_exp_neg_mul_norm_pi {J : Type*} [Fintype J] {c : ℝ} (hc : 0 < c) :
    Integrable fun z : J → ℝ => Real.exp (-c * ‖z‖) := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have : (fun z : J → ℝ => Real.exp (-c * ‖z‖)) = fun _ => 1 := by
      ext z; simp [Subsingleton.elim z 0]
    rw [this]
    have : IsFiniteMeasure (volume : Measure (J → ℝ)) := by
      constructor
      rw [volume_pi, Measure.pi_of_empty]
      simp
    exact integrable_const _
  have hJ0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have h1 : Integrable fun z : J → ℝ => ∏ j, Real.exp (-(c / Fintype.card J) * |z j|) :=
    Integrable.fintype_prod (f := fun _ x => Real.exp (-(c / Fintype.card J) * |x|))
      fun _ => integrable_exp_neg_mul_abs (div_pos hc hJ0)
  refine h1.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum, Real.exp_le_exp,
    ← Finset.mul_sum]
  have h2 : ∑ j, |z j| ≤ Fintype.card J * ‖z‖ := by
    refine (Finset.sum_le_sum fun j _ => (norm_le_pi_norm z j : |z j| ≤ ‖z‖)).trans ?_
    simp
  have h3 : c / Fintype.card J * ∑ j, |z j| ≤ c * ‖z‖ := by
    refine (mul_le_mul_of_nonneg_left h2 (div_pos hc hJ0).le).trans_eq ?_
    field_simp
  linarith

variable {Ω : Type*}

section Belief

variable [Fintype Ω]

/-- Beliefs that leave all the states in `S` possible. -/
def positiveOn (S : Finset Ω) : Set (FinDist Ω) := {b | ∀ i ∈ S, 0 < b i}

/-- The set of beliefs that are positive on `S` is measurable. -/
lemma measurableSet_positiveOn (S : Finset Ω) : MeasurableSet (positiveOn S) := by
  have : positiveOn S = ⋂ i ∈ S, {b : FinDist Ω | 0 < b i} := by ext; simp [positiveOn]
  rw [this]
  exact S.measurableSet_biInter fun i _ =>
    measurableSet_lt measurable_const (FinDist.measurable_apply i)

end Belief

/-! ### State weights as functions of their log ratios -/

variable [DecidableEq Ω]

/-- The states of `S` other than the reference state `k`. -/
abbrev OtherStates (S : Finset Ω) (k : Ω) : Type _ := {i // i ∈ S.erase k}

/-- The state weights with log ratios `z` to a unit weight on `k`, and zero outside `S`. -/
noncomputable def expWeight (S : Finset Ω) (k : Ω) (z : OtherStates S k → ℝ) : Ω → ℝ :=
  fun i => if h : i ∈ S.erase k then Real.exp (z ⟨i, h⟩) else if i = k then 1 else 0

variable {S : Finset Ω} {k : Ω}

/-- The weights `y(z)` are continuous in `z`. -/
lemma continuous_expWeight : Continuous (expWeight S k) := by
  refine continuous_pi fun i => ?_
  unfold expWeight
  split_ifs <;> fun_prop

/-- The weights `y(z)` are nonnegative. -/
lemma expWeight_nonneg (z : OtherStates S k → ℝ) (i : Ω) : 0 ≤ expWeight S k z i := by
  unfold expWeight
  split_ifs
  exacts [(Real.exp_pos _).le, zero_le_one, le_rfl]

/-- The log weights on `S`, extended by zero. -/
noncomputable def extendByZero (S : Finset Ω) (k : Ω) (z : OtherStates S k → ℝ) : Ω → ℝ :=
  fun i => if h : i ∈ S.erase k then z ⟨i, h⟩ else 0

private lemma extendByZero_self (z : OtherStates S k → ℝ) : extendByZero S k z k = 0 := by
  simp [extendByZero]

/-- The entries of `y(z)` in `S`. -/
lemma expWeight_of_mem (z : OtherStates S k → ℝ) {i : Ω} (hi : i ∈ S) :
    expWeight S k z i = Real.exp (extendByZero S k z i) := by
  by_cases h : i = k
  · subst h; simp [expWeight, extendByZero]
  · simp [expWeight, extendByZero, h, hi]

/-- The exponents `α_i` on `S` that belong to a functional `L`: `α_i = -L(e_i)` for `i ≠ k`, and
the exponents add up to one. -/
private noncomputable def exponent (S : Finset Ω) (k : Ω) (L : StrongDual ℝ (OtherStates S k → ℝ)) :
    Ω → ℝ :=
  fun i => if h : i ∈ S.erase k then -L (Pi.single ⟨i, h⟩ 1)
    else if i = k then 1 + ∑ j, L (Pi.single j 1) else 0

private lemma sum_exponent (hk : k ∈ S) (L : StrongDual ℝ (OtherStates S k → ℝ)) :
    ∑ i ∈ S, exponent S k L i = 1 := by
  rw [← Finset.add_sum_erase S _ hk]
  have h1 : exponent S k L k = 1 + ∑ j, L (Pi.single j 1) := by simp [exponent]
  have h2 : ∑ i ∈ S.erase k, exponent S k L i = ∑ j : OtherStates S k, -L (Pi.single j 1) := by
    rw [← Finset.sum_coe_sort (S.erase k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [exponent, j.2, dite_true]
  rw [h1, h2, Finset.sum_neg_distrib]; ring

private lemma continuous_exponent (i : Ω) : Continuous fun L => exponent S k L i := by
  unfold exponent
  split_ifs <;> fun_prop

/-- The functional in terms of its exponents. -/
private lemma apply_eq_neg_sum_exponent (hk : k ∈ S) (L : StrongDual ℝ (OtherStates S k → ℝ))
    (z : OtherStates S k → ℝ) : L z = -∑ i ∈ S, exponent S k L i * extendByZero S k z i := by
  rw [← Finset.add_sum_erase S _ hk, extendByZero_self, mul_zero, zero_add]
  have h1 : ∑ i ∈ S.erase k, exponent S k L i * extendByZero S k z i
      = ∑ j : OtherStates S k, -L (Pi.single j 1) * z j := by
    rw [← Finset.sum_coe_sort (S.erase k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [exponent, extendByZero, j.2, dite_true]
  rw [h1]
  have h2 : z = ∑ j, z j • (Pi.single j (1 : ℝ) : OtherStates S k → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h2, map_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]; ring

/-- The functionals all of whose exponents on `S` exceed `τ`. -/
private def exponentRegion (S : Finset Ω) (k : Ω) (τ : ℝ) : Set
    (StrongDual ℝ (OtherStates S k → ℝ)) :=
  {L | ∀ i ∈ S, τ < exponent S k L i}

private lemma isOpen_exponentRegion (τ : ℝ) : IsOpen (exponentRegion S k τ) := by
  have : exponentRegion S k τ = ⋂ i ∈ S, {L | τ < exponent S k L i} := by ext; simp [exponentRegion]
  rw [this]
  exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (continuous_exponent i)

private lemma exponentRegion_nonempty (hk : k ∈ S) {τ : ℝ} (hτ : τ < 1 / S.card) :
    (exponentRegion S k τ).Nonempty := by
  let L : StrongDual ℝ (OtherStates S k → ℝ) :=
    ∑ j, (-(1 / (S.card : ℝ))) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j
  have hL : ∀ j, L (Pi.single j 1) = -(1 / (S.card : ℝ)) := fun j => by
    simp [L, Pi.single_apply]
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨k, hk⟩
  refine ⟨L, fun i hi => ?_⟩
  unfold exponent
  by_cases h : i = k
  · subst h
    simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, dite_false, ite_true, hL,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem hk,
      nsmul_eq_mul]
    rw [Nat.cast_sub (Finset.card_pos.2 ⟨i, hk⟩)]
    convert hτ using 1
    field_simp; push_cast; ring
  · simp only [Finset.mem_erase, ne_eq, h, not_false_eq_true, hi, and_self, dite_true, hL]
    simpa using hτ

/-- The assumptions on the function `F` in Lemma 2. -/
structure IsJointKernel (F : (Ω → ℝ) → ℝ) (S : Finset Ω) (β : ℝ) : Prop where
  continuousOn : ContinuousOn F (Set.Ici 0)
  homogeneousOn : HomogeneousOn F
  eq_zero : ∀ y ∈ Set.Ici 0, ∀ i ∈ S, y i = 0 → F y = 0
  indicator : ∀ y ∈ Set.Ici 0, F (Set.indicator ↑S y) = F y
  growth : ∃ C, 0 ≤ C ∧ ∀ y ∈ Set.Ici 0, ∀ i ∈ S, ∀ j ∈ S, 0 < y j → (∀ l ∈ S, y l ≤ y i) →
    (∀ l ∈ S, y j ≤ y l) → |F y| ≤ C * (y i ^ (1 - β) * y j ^ β)

section Kernel

variable {F : (Ω → ℝ) → ℝ} {β : ℝ}

/-- Exponential decay of the tilted kernel. -/
private lemma IsJointKernel.decay (hF : IsJointKernel F S β) (hβ : β ≤ 1) (hk : k ∈ S)
    {L : StrongDual ℝ (OtherStates S k → ℝ)} (hL : L ∈ exponentRegion S k (1 - β)) :
    ∃ C c : ℝ, 0 < c ∧ ∀ z, |F (expWeight S k z) * Real.exp (L z)| ≤ C * Real.exp (-c * ‖z‖) := by
  obtain ⟨C, hC0, hC⟩ := hF.growth
  obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image (exponent S k L) ⟨k, hk⟩
  refine ⟨C, exponent S k L i₀ - (1 - β), sub_pos.2 (hL i₀ hi₀), fun z => ?_⟩
  set c := exponent S k L i₀ - (1 - β)
  have hc : 0 < c := sub_pos.2 (hL i₀ hi₀)
  set x := extendByZero S k z with hx
  obtain ⟨i, hi, himax⟩ := S.exists_max_image x ⟨k, hk⟩
  obtain ⟨j, hj, hjmin⟩ := S.exists_min_image x ⟨k, hk⟩
  have hw : ∀ l ∈ S, expWeight S k z l = Real.exp (x l) := fun l hl => expWeight_of_mem z hl
  have h1 := hC (expWeight S k z) (expWeight_nonneg z) i hi j hj
    (by rw [hw j hj]; exact Real.exp_pos _)
    (fun l hl => by rw [hw l hl, hw i hi]; exact Real.exp_le_exp.2 (himax l hl))
    (fun l hl => by rw [hw l hl, hw j hj]; exact Real.exp_le_exp.2 (hjmin l hl))
  rw [hw i hi, hw j hj, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at h1
  have hM : 0 ≤ x i := by have := himax k hk; rwa [hx, extendByZero_self] at this
  have hm : x j ≤ 0 := by have := hjmin k hk; rwa [hx, extendByZero_self] at this
  -- the norm of `z` is at most `max - min`
  have hnorm : ‖z‖ ≤ x i - x j := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun l => ?_
    have hl : l.1 ∈ S := Finset.mem_of_mem_erase l.2
    have hxl : x l.1 = z l := by simp only [hx, extendByZero, l.2, dite_true]
    rw [Real.norm_eq_abs, abs_le, ← hxl]
    exact ⟨by linarith [hjmin _ hl], by linarith [himax _ hl]⟩
  -- the linear functional
  have hLz : L z ≤ -(exponent S k L i * x i + (1 - exponent S k L i) * x j) := by
    rw [apply_eq_neg_sum_exponent hk, neg_le_neg_iff, ← Finset.add_sum_erase S _ hi]
    refine add_le_add_right ?_ _
    have hs : ∑ l ∈ S.erase i, exponent S k L l = 1 - exponent S k L i := by
      have := sum_exponent hk L
      rw [← Finset.add_sum_erase S _ hi] at this; linarith
    rw [← hs, Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl => ?_
    have hlS := Finset.mem_of_mem_erase hl
    exact mul_le_mul_of_nonneg_left (hjmin l hlS) (by linarith [hL l hlS])
  have hexp : x i * (1 - β) + x j * β + L z ≤ -c * ‖z‖ := by
    have h2 : c ≤ exponent S k L i - (1 - β) := sub_le_sub_right (hmin i hi) _
    have h3 : 0 ≤ x i - x j := by linarith
    calc x i * (1 - β) + x j * β + L z
        ≤ -((exponent S k L i - (1 - β)) * (x i - x j)) := by linarith
      _ ≤ -(c * (x i - x j)) := neg_le_neg (mul_le_mul_of_nonneg_right h2 h3)
      _ ≤ -c * ‖z‖ := by nlinarith [mul_le_mul_of_nonneg_left hnorm hc.le]
  rw [abs_mul, abs_of_pos (Real.exp_pos (L z))]
  calc |F (expWeight S k z)| * Real.exp (L z)
      ≤ C * Real.exp (x i * (1 - β) + x j * β) * Real.exp (L z) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = C * Real.exp (x i * (1 - β) + x j * β + L z) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ C * Real.exp (-c * ‖z‖) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hC0

private lemma IsJointKernel.continuous_comp (hF : IsJointKernel F S β) :
    Continuous fun z => F (expWeight S k z) := by
  exact hF.continuousOn.comp_continuous continuous_expWeight expWeight_nonneg

private lemma IsJointKernel.integrable_tilt (hF : IsJointKernel F S β) (hβ : β ≤ 1) (hk : k ∈ S)
    {L : StrongDual ℝ (OtherStates S k → ℝ)} (hL : L ∈ exponentRegion S k (1 - β)) :
    Integrable fun z => F (expWeight S k z) * Real.exp (L z) := by
  obtain ⟨C, c, hc, h⟩ := hF.decay hβ hk hL
  refine ((integrable_exp_neg_mul_norm_pi hc).const_mul C).mono'
    (hF.continuous_comp.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall h)

private lemma IsJointKernel.exists_comp_ne_zero (hF : IsJointKernel F S β) (hk : k ∈ S)
    (h0 : ∃ y, (∀ i, 0 ≤ y i) ∧ F y ≠ 0) : (fun z => F (expWeight S k z)) ≠ 0 := by
  obtain ⟨y, hy, hFy⟩ := h0
  have hpos : ∀ i ∈ S, 0 < y i := fun i hi =>
    (hy i).lt_of_ne fun h => hFy (hF.eq_zero y hy i hi h.symm)
  intro h
  have h1 := congrFun h fun j => Real.log (y j.1 / y k)
  apply hFy
  rw [← hF.indicator y hy]
  have h2 : Set.indicator ↑S y = y k • expWeight S k fun j => Real.log (y j.1 / y k) := by
    ext i
    simp only [Set.indicator, Finset.mem_coe, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, expWeight_of_mem _ hi]
      by_cases hik : i = k
      · subst hik; simp [extendByZero]
      · have hm : i ∈ S.erase k := Finset.mem_erase.2 ⟨hik, hi⟩
        simp only [extendByZero, hm, dite_true]
        rw [Real.exp_log (div_pos (hpos i hi) (hpos k hk))]
        have := hpos k hk
        field_simp
    · have h3 : i ≠ k := fun h => hi (h ▸ hk)
      simp [expWeight, hi, h3]
  rw [h2, hF.homogeneousOn _ (hpos k hk).le _ (expWeight_nonneg _)]
  simpa using Or.inr h1

/-! ### Beliefs and their log likelihood ratios -/

variable [Fintype Ω]

/-- The log likelihood ratios `log (b_i / b_k)`, `i ∈ S \ {k}`. -/
noncomputable def logRatio (S : Finset Ω) (k : Ω) (b : FinDist Ω) : OtherStates S k → ℝ :=
  fun i => Real.log (b i / b k)

/-- The log ratios are measurable in the belief. -/
lemma measurable_logRatio : Measurable (logRatio S k) :=
  measurable_pi_iff.2 fun i =>
    ((FinDist.measurable_apply i.1).div (FinDist.measurable_apply k)).log

/-- A signal shifts the log weights by the log likelihood ratios. -/
lemma expWeight_mul_belief (hk : k ∈ S) {b : FinDist Ω} (hb : b ∈ positiveOn S)
    (z : OtherStates S k → ℝ) :
    (fun i => expWeight S k z i * b i) = b k • expWeight S k (logRatio S k b + z) := by
  have hbk := hb k hk
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, expWeight]
  split_ifs with h1 h2
  · have hbi := hb i (Finset.mem_of_mem_erase h1)
    rw [Pi.add_apply, Real.exp_add, logRatio, Real.exp_log (div_pos hbi hbk)]
    field_simp
  · rw [h2]; ring
  · simp

/-- The distribution of the log likelihood ratios, on the beliefs that are positive on `S`,
weighted by the probability of the reference state. -/
noncomputable def ratioLaw (S : Finset Ω) (k : Ω) (μ : Measure (FinDist Ω)) :
    Measure (OtherStates S k → ℝ) :=
  ((μ.restrict (positiveOn S)).withDensity fun b => ENNReal.ofReal (b k)).map (logRatio S k)

instance (μ : Measure (FinDist Ω)) [IsFiniteMeasure μ] : IsFiniteMeasure (ratioLaw S k μ) := by
  have : IsFiniteMeasure
      ((μ.restrict (positiveOn S)).withDensity fun b => ENNReal.ofReal (b k)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top μ Set.univ) ?_)
    calc ∫⁻ b in positiveOn S, ENNReal.ofReal (b k) ∂μ ≤ ∫⁻ _ in positiveOn S, 1 ∂μ :=
          lintegral_mono fun b => by
            simp
      _ ≤ μ Set.univ := by simpa using measure_mono (Set.subset_univ _)
  unfold ratioLaw; infer_instance

/-- Integrals over `ratioLaw` as integrals over beliefs. -/
lemma integral_ratioLaw (μ : Measure (FinDist Ω)) {f : (OtherStates S k → ℝ) → ℝ}
    (hf : Measurable f) :
    ∫ r, f r ∂ratioLaw S k μ = ∫ b in positiveOn S, b k * f (logRatio S k b) ∂μ := by
  rw [ratioLaw, integral_map measurable_logRatio.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (FinDist.measurable_apply k).ennreal_ofReal (by simp)]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  change (ENNReal.ofReal (b k)).toReal * _ = _
  rw [ENNReal.toReal_ofReal (show 0 ≤ b k from b.2.1 k)]

private lemma integrable_ratioLaw_iff (μ : Measure (FinDist Ω)) {f : (OtherStates S k → ℝ) → ℝ}
    (hf : Measurable f) : Integrable f (ratioLaw S k μ) ↔
      Integrable (fun b => b k * f (logRatio S k b)) (μ.restrict (positiveOn S)) := by
  rw [ratioLaw, integrable_map_measure hf.aestronglyMeasurable measurable_logRatio.aemeasurable,
    integrable_withDensity_iff_integrable_smul' (FinDist.measurable_apply k).ennreal_ofReal
      (by simp)]
  refine integrable_congr (Eventually.of_forall fun b => ?_)
  change (ENNReal.ofReal (b k)).toReal * _ = _
  rw [ENNReal.toReal_ofReal (show 0 ≤ b k from b.2.1 k), Function.comp]

/-- The Laplace transform of the log likelihood ratios is bounded by one. -/
private lemma exp_neg_logRatio_mem (hk : k ∈ S) {L : StrongDual ℝ (OtherStates S k → ℝ)}
    (hL : L ∈ exponentRegion S k 0) {b : FinDist Ω} (hb : b ∈ positiveOn S) :
    |b k * Real.exp (-L (logRatio S k b))| ≤ 1 := by
  have hbk := hb k hk
  rw [abs_of_nonneg (mul_nonneg hbk.le (Real.exp_pos _).le), apply_eq_neg_sum_exponent hk, neg_neg]
  have h1 : ∀ i ∈ S, extendByZero S k (logRatio S k b) i = Real.log (b i) - Real.log (b k) := by
    intro i hi
    by_cases hik : i = k
    · subst hik; simp [extendByZero]
    · have hm : i ∈ S.erase k := Finset.mem_erase.2 ⟨hik, hi⟩
      simp only [extendByZero, hm, dite_true, logRatio]
      exact Real.log_div (hb i hi).ne' hbk.ne'
  have h2 : ∑ i ∈ S, exponent S k L i * extendByZero S k (logRatio S k b) i
      = ∑ i ∈ S, exponent S k L i * Real.log (b i) - Real.log (b k) := by
    rw [Finset.sum_congr rfl fun i hi => by rw [h1 i hi, mul_sub], Finset.sum_sub_distrib,
      ← Finset.sum_mul, sum_exponent hk, one_mul]
  rw [h2, Real.exp_sub, Real.exp_log hbk, mul_div_cancel₀ _ hbk.ne', Real.exp_le_one_iff]
  exact Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hL i hi).le
    (Real.log_nonpos (hb i hi).le (b.pmf_le_one i))

/-- **Lemma 2 (Recovering likelihoods).** If two finite measures on beliefs give `F(y ⊙ b)` the
same integral for all nonnegative weights, their `b_k`-weighted measures on the log ratios agree
after restriction to the beliefs positive on `S`. -/
theorem recover_ratioLaw (hF : IsJointKernel F S β) (hβ : β ≤ 1)
    (hβS : 1 - 1 / (S.card : ℝ) < β) (hk : k ∈ S) (h0 : ∃ y, (∀ i, 0 ≤ y i) ∧ F y ≠ 0)
    {μ ν : Measure (FinDist Ω)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ y : Ω → ℝ, (∀ i, 0 ≤ y i) →
      ∫ b, F (fun i => y i * b i) ∂μ = ∫ b, F (fun i => y i * b i) ∂ν) :
    ratioLaw S k μ = ratioLaw S k ν := by
  have hgood : ∀ L ∈ exponentRegion S k (1 - β), L ∈ exponentRegion S k 0 := fun L hL i hi =>
    (sub_nonneg.2 hβ).trans_lt (hL i hi)
  have hexp : ∀ L : StrongDual ℝ (OtherStates S k → ℝ), Measurable fun r => Real.exp (-L r) :=
    fun L => by fun_prop
  have hbd : ∀ (κ : Measure (FinDist Ω)), ∀ L ∈ exponentRegion S k (1 - β),
      ∀ᵐ b ∂κ.restrict (positiveOn S), ‖b k * Real.exp (-L (logRatio S k b))‖ ≤ 1 := fun κ L hL =>
    (ae_restrict_iff' (measurableSet_positiveOn S)).2
      (Eventually.of_forall fun b hb => exp_neg_logRatio_mem hk (hgood L hL) hb)
  have hmeas : ∀ L : StrongDual ℝ (OtherStates S k → ℝ),
      Measurable fun b : FinDist Ω => b k * Real.exp (-L (logRatio S k b)) := fun L =>
    (FinDist.measurable_apply k).mul ((hexp L).comp measurable_logRatio)
  have hintg : ∀ (κ : Measure (FinDist Ω)) [IsFiniteMeasure κ], ∀ L ∈ exponentRegion S k (1 - β),
      Integrable (fun r => Real.exp (-L r)) (ratioLaw S k κ) := fun κ _ L hL => by
    rw [integrable_ratioLaw_iff κ (hexp L)]
    exact (integrable_const (1 : ℝ)).mono' (hmeas L).aestronglyMeasurable (hbd κ L hL)
  have hcont : ∀ (κ : Measure (FinDist Ω)) [IsFiniteMeasure κ],
      ContinuousOn (fun L : StrongDual ℝ (OtherStates S k → ℝ) =>
        ∫ r, Real.exp (-L r) ∂ratioLaw S k κ) (exponentRegion S k (1 - β)) := fun κ _ => by
    simp_rw [fun L => integral_ratioLaw κ (hexp L)]
    refine continuousOn_of_dominated (bound := fun _ => 1)
      (fun L _ => (hmeas L).aestronglyMeasurable) (hbd κ) (integrable_const _)
      (Eventually.of_forall fun b => ?_)
    fun_prop
  have hconv : ∀ (κ : Measure (FinDist Ω)) (z : OtherStates S k → ℝ),
      ∫ r, F (expWeight S k (r + z)) ∂ratioLaw S k κ
        = ∫ b, F (fun i => expWeight S k z i * b i) ∂κ := fun κ z => by
    rw [integral_ratioLaw κ
      (f := fun r => F (expWeight S k (r + z)))
      (hF.continuous_comp.comp (continuous_id.add continuous_const)).measurable]
    have hz : ∀ b ∉ positiveOn S, F (fun i => expWeight S k z i * b i) = 0 := by
      intro b hb
      simp only [positiveOn, Set.mem_ofPred_eq, not_forall, not_lt] at hb
      obtain ⟨i, hi, hbi⟩ := hb
      have : b i = 0 := le_antisymm hbi (b.2.1 i)
      exact hF.eq_zero _ (fun j => mul_nonneg (expWeight_nonneg z j) (b.2.1 j)) i hi
        (by simp [this])
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine setIntegral_congr_fun (measurableSet_positiveOn S) fun b hb => ?_
    rw [expWeight_mul_belief hk hb, hF.homogeneousOn _ (hb k hk).le _ (expWeight_nonneg _)]
  exact Measure.ext_of_integral_translate_eq hF.continuous_comp (hF.exists_comp_ne_zero hk h0)
    (isOpen_exponentRegion (1 - β)) (exponentRegion_nonempty hk (by linarith))
    (fun L hL => hF.integrable_tilt hβ hk hL) (hintg μ) (hintg ν) (hcont μ) (hcont ν)
    (fun z => by rw [hconv, hconv, h _ (expWeight_nonneg z)])

/-- A product of powers of the beliefs on `S`, with positive exponents that sum to one, is an
exponential integral over the log ratios. -/
private lemma integral_prod_rpow (hk : k ∈ S) (μ : Measure (FinDist Ω)) {α : Ω → ℝ}
    (hα : ∀ i ∈ S, 0 < α i) (hα1 : ∑ i ∈ S, α i = 1) :
    ∫ b, ∏ i ∈ S, b i ^ α i ∂μ
      = ∫ r, Real.exp (∑ i : OtherStates S k, α i * r i) ∂ratioLaw S k μ := by
  have hz : ∀ b ∉ positiveOn S, ∏ i ∈ S, b i ^ α i = 0 := by
    intro b hb
    simp only [positiveOn, Set.mem_ofPred_eq, not_forall, not_lt] at hb
    obtain ⟨i, hi, hbi⟩ := hb
    exact Finset.prod_eq_zero hi (by
      rw [le_antisymm hbi (b.2.1 i), Real.zero_rpow (hα i hi).ne'])
  rw [integral_ratioLaw μ (by fun_prop), ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine setIntegral_congr_fun (measurableSet_positiveOn S) fun b hb => ?_
  have hbk : 0 < b k := hb k hk
  have hsum : ∑ i : OtherStates S k, α i * logRatio S k b i
      = ∑ i ∈ S.erase k, α i * Real.log (b i / b k) :=
    Finset.sum_coe_sort (S.erase k) fun i => α i * Real.log (b i / b k)
  have hprod : ∀ i ∈ S, b i ^ α i = b k ^ α i * Real.exp (α i * Real.log (b i / b k)) := by
    intro i hi
    rw [mul_comm (α i), ← Real.rpow_def_of_pos (div_pos (hb i hi) hbk),
      ← Real.mul_rpow hbk.le (div_pos (hb i hi) hbk).le, mul_div_cancel₀ _ hbk.ne']
  rw [hsum, Finset.prod_congr rfl hprod, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hbk, hα1,
    Real.rpow_one, ← Real.exp_sum, ← Finset.add_sum_erase S _ hk, div_self hbk.ne', Real.log_one,
    mul_zero, zero_add]

omit [DecidableEq Ω] in
/-- **Lemma 2, eq. (A.2).** Under the assumptions of `recover_ratioLaw`, the two measures give the
same integral to every product of powers `∏ i ∈ S, b i ^ α i` with positive exponents that sum to
one. -/
theorem integral_prod_rpow_eq (hF : IsJointKernel F S β) (hβ : β ≤ 1)
    (hβS : 1 - 1 / (S.card : ℝ) < β) (h0 : ∃ y, (∀ i, 0 ≤ y i) ∧ F y ≠ 0)
    {μ ν : Measure (FinDist Ω)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ y : Ω → ℝ, (∀ i, 0 ≤ y i) →
      ∫ b, F (fun i => y i * b i) ∂μ = ∫ b, F (fun i => y i * b i) ∂ν)
    {α : Ω → ℝ} (hα : ∀ i ∈ S, 0 < α i) (hα1 : ∑ i ∈ S, α i = 1) :
    ∫ b, ∏ i ∈ S, b i ^ α i ∂μ = ∫ b, ∏ i ∈ S, b i ^ α i ∂ν := by
  classical
  obtain ⟨k, hk⟩ : S.Nonempty := Finset.nonempty_of_sum_ne_zero (hα1 ▸ one_ne_zero)
  rw [integral_prod_rpow hk μ hα hα1, integral_prod_rpow hk ν hα hα1,
    recover_ratioLaw hF hβ hβS hk h0 h]

end Kernel

end MathEconLib.Information
