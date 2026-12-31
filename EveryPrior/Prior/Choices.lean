/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Value
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Aggregate choices in a binary decision

Let `d` have the two actions `a₀` and `a₁`, and let the payoff gain `η_i = u(a₁, i) - u(a₀, i)` be
nonzero in each state.

## Main definitions

* `payoffGain d a₀ a₁ i`: the payoff gain `η_i`.
* `choiceProb d a₀ a₁ P p`: the probability at prior `p` that action `a₁` is chosen, with ties
  resolved in favor of `a₀`.
* `pathPrior η π t`: the prior proportional to `π_i e^{t/η_i}`. Value is differentiated along
  this path.

## Main statements

* `value_sub_eq_integral_choiceProb`: eq. (S3), the gain in value over always taking `a₀` as an
  integral of choice probabilities.
* `hasDerivWithinAt_value_pathPrior`: the choice probability is a left derivative of value.
* `choiceProb_eq_iff_sameValue`: **Proposition S6** on the set of full-support priors.
* `choiceProb_eq_iff_value_eq`: Proposition S6 on the full simplex, including its boundary.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section S.4.1 and Proposition S6.
-/

open MeasureTheory Filter Topology TopologicalSpace MathEconLib.Probability

namespace MathEconLib.Information

variable {Ω A X Y : Type*} [Fintype Ω] [MeasurableSpace X] [MeasurableSpace Y]

namespace PriorPath

/-! ### One signal -/

/-- The gain from action `1` along the path `t ↦ w_i e^{t/η_i}` of state weights. -/
noncomputable def gain (η w : Ω → ℝ) (t : ℝ) : ℝ := ∑ i, w i * Real.exp (t / η i) * η i

/-- The total weight along the path, which is the derivative of the gain. -/
noncomputable def mass (η w : Ω → ℝ) (t : ℝ) : ℝ := ∑ i, w i * Real.exp (t / η i)

variable {η w : Ω → ℝ}

lemma hasDerivAt_gain (hη : ∀ i, η i ≠ 0) (t : ℝ) : HasDerivAt (gain η w) (mass η w t) t :=
    by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h1 := (((hasDerivAt_id t).div_const (η i)).exp.const_mul (w i)).mul_const (η i)
  refine h1.congr_deriv ?_
  have := hη i
  simp only [id]
  field_simp

lemma mass_nonneg (hw : ∀ i, 0 ≤ w i) (t : ℝ) : 0 ≤ mass η w t :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.exp_nonneg _)

lemma mass_pos (hw : ∀ i, 0 ≤ w i) (h : ∃ i, 0 < w i) (t : ℝ) : 0 < mass η w t := by
  obtain ⟨i, hi⟩ := h
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (Real.exp_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos hi (Real.exp_pos _)⟩

lemma continuous_gain (hη : ∀ i, η i ≠ 0) : Continuous (gain η w) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_gain hη t).continuousAt

lemma continuous_mass : Continuous (mass η w) := by
  unfold mass; fun_prop

lemma monotone_gain (hη : ∀ i, η i ≠ 0) (hw : ∀ i, 0 ≤ w i) : Monotone (gain η w) :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_gain hη t).differentiableAt) fun t => by
    rw [(hasDerivAt_gain hη t).deriv]; exact mass_nonneg hw t

/-- Unless all weights are zero, the gain is zero at most once. -/
lemma countable_gain_eq_zero (hη : ∀ i, η i ≠ 0) (hw : ∀ i, 0 ≤ w i) (h : ∃ i, 0 < w i) :
    {t | gain η w t = 0}.Countable := by
  have hmono : StrictMono (gain η w) := strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_gain hη t).deriv]; exact mass_pos hw h t
  refine Set.Subsingleton.countable fun s hs t ht => hmono.injective ?_
  exact (show gain η w s = 0 from hs).trans (show gain η w t = 0 from ht).symm

/-- The positive part of the gain vanishes at `-∞`, since every positive term does. -/
lemma tendsto_max_gain (hw : ∀ i, 0 ≤ w i) :
    Tendsto (fun t => max (gain η w t) 0) atBot (𝓝 0) := by
  have h1 : ∀ i, Tendsto (fun t => max (w i * Real.exp (t / η i) * η i) 0) atBot (𝓝 0) := by
    intro i
    rcases le_or_gt (η i) 0 with h | h
    · refine tendsto_const_nhds.congr fun t => ?_
      exact (max_eq_right (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (hw i) (Real.exp_nonneg _)) h)).symm
    · have h2 : Tendsto (fun t => Real.exp (t / η i)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const h)
      have h3 := ((h2.const_mul (w i)).mul_const (η i)).max
        (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using h3
  have h2 := tendsto_finsetSum Finset.univ fun i _ => h1 i
  rw [Finset.sum_const_zero] at h2
  refine squeeze_zero (fun t => le_max_right _ _) (fun t => ?_) h2
  exact max_le (Finset.sum_le_sum fun i _ => le_max_left _ _)
    (Finset.sum_nonneg fun i _ => le_max_right _ _)

open Classical in
/-- The derivative of the positive part of the gain. -/
noncomputable def activeMass (η w : Ω → ℝ) (t : ℝ) : ℝ :=
  if 0 < gain η w t then mass η w t else 0

lemma activeMass_of_pos {t : ℝ} (h : 0 < gain η w t) : activeMass η w t = mass η w t :=
  ite_eq_left h

lemma activeMass_of_not_pos {t : ℝ} (h : ¬ 0 < gain η w t) : activeMass η w t = 0 :=
  ite_eq_right h

lemma activeMass_nonneg (hw : ∀ i, 0 ≤ w i) (t : ℝ) : 0 ≤ activeMass η w t := by
  unfold activeMass; split_ifs
  exacts [mass_nonneg hw t, le_rfl]

lemma activeMass_le (hw : ∀ i, 0 ≤ w i) (t : ℝ) : activeMass η w t ≤ mass η w t := by
  unfold activeMass; split_ifs
  exacts [le_rfl, mass_nonneg hw t]

lemma measurable_activeMass (hη : ∀ i, η i ≠ 0) : Measurable (activeMass η w) :=
  Measurable.ite (measurableSet_lt measurable_const (continuous_gain hη).measurable)
    continuous_mass.measurable measurable_const

lemma hasDerivAt_max_gain (hη : ∀ i, η i ≠ 0) {t : ℝ} (ht : gain η w t ≠ 0) :
    HasDerivAt (fun t => max (gain η w t) 0) (activeMass η w t) t := by
  rcases lt_or_gt_of_ne ht with h | h
  · rw [activeMass, ite_eq_right h.not_gt]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_gain hη).continuousAt.eventually (gt_mem_nhds h)] with s hs
    exact max_eq_right hs.le
  · rw [activeMass, ite_eq_left h]
    refine (hasDerivAt_gain hη t).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_gain hη).continuousAt.eventually (lt_mem_nhds h)] with s hs
    exact max_eq_left hs.le

lemma integrableOn_activeMass_Ioc (hη : ∀ i, η i ≠ 0) (hw : ∀ i, 0 ≤ w i) (a b : ℝ) :
    IntegrableOn (activeMass η w) (Set.Ioc a b) := by
  have h1 : IntegrableOn (mass η w) (Set.Ioc a b) :=
    (continuous_mass.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine Integrable.mono' h1 (measurable_activeMass hη).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg (activeMass_nonneg hw t)]; exact activeMass_le hw t

/-- The fundamental theorem of calculus along the path, on a bounded interval. -/
lemma intervalIntegral_activeMass (hη : ∀ i, η i ≠ 0) (hw : ∀ i, 0 ≤ w i) {a b : ℝ}
    (hab : a ≤ b) : ∫ t in a..b, activeMass η w t = max (gain η w b) 0 - max (gain η w a) 0 := by
  by_cases h : ∃ i, 0 < w i
  · refine integral_eq_of_hasDerivAt_off_countable_of_le _ _ hab (countable_gain_eq_zero hη hw h)
      ((continuous_gain hη).max continuous_const).continuousOn
      (fun t ht => hasDerivAt_max_gain hη ht.2) ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact integrableOn_activeMass_Ioc hη hw a b
  · have h0 : w = 0 := funext fun i => le_antisymm (not_lt.1 fun hi => h ⟨i, hi⟩) (hw i)
    simp [activeMass, gain, h0]

/-- The derivative of the positive part of the gain integrates to its value at `0`. -/
lemma integral_activeMass (hη : ∀ i, η i ≠ 0) (hw : ∀ i, 0 ≤ w i) :
    IntegrableOn (activeMass η w) (Set.Iic 0) ∧
      ∫ t in Set.Iic 0, activeMass η w t = max (gain η w 0) 0 := by
  have hint : IntegrableOn (activeMass η w) (Set.Iic 0) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded (a := id) (l := atBot)
      (max (gain η w 0) 0) 0 (fun a => integrableOn_activeMass_Ioc hη hw _ _) tendsto_id ?_
    filter_upwards [eventually_le_atBot 0] with a ha
    simp only [Real.norm_of_nonneg (activeMass_nonneg hw _), id]
    rw [intervalIntegral_activeMass hη hw ha]
    exact sub_le_self _ (le_max_right _ _)
  refine ⟨hint, ?_⟩
  refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Iic 0 hint tendsto_id) ?_
  have h1 := (tendsto_const_nhds (x := max (gain η w 0) 0)).sub (tendsto_max_gain (η := η) hw)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_le_atBot 0] with a ha
  exact (intervalIntegral_activeMass hη hw ha).symm

/-- The left derivative at `0` of the positive part of the gain. Ties count as zero. -/
lemma tendsto_slope_max_gain (hη : ∀ i, η i ≠ 0) (hw : ∀ i, 0 ≤ w i) :
    Tendsto (slope (fun t => max (gain η w t) 0) 0) (𝓝[<] 0) (𝓝 (activeMass η w 0)) := by
  by_cases h : 0 < gain η w 0
  · have h1 := (hasDerivAt_max_gain hη h.ne').hasDerivWithinAt (s := Set.Iio 0)
    exact (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h1
  · rw [activeMass, ite_eq_right h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 := monotone_gain hη hw (le_of_lt ht)
    rw [slope_def_field, max_eq_right (h1.trans (not_lt.1 h)), max_eq_right (not_lt.1 h)]
    simp

/-- The slopes are bounded near `0`. -/
lemma abs_slope_max_gain_le (hη : ∀ i, η i ≠ 0) (hw : ∀ i, 0 ≤ w i) {t : ℝ} (ht : t < 0)
    (ht1 : -1 ≤ t) :
    |slope (fun t => max (gain η w t) 0) 0 t| ≤ ∑ i, Real.exp (1 / |η i|) * w i := by
  have h1 : ∀ s ∈ Set.Icc t 0, activeMass η w s ≤ ∑ i, Real.exp (1 / |η i|) * w i := by
    intro s hs
    refine (activeMass_le hw s).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hw i)
    refine (le_abs_self _).trans ?_
    rw [abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h2 := intervalIntegral_activeMass hη hw ht.le
  have h3 : ∫ s in t..0, activeMass η w s ≤ ∫ _s in t..0, ∑ i, Real.exp (1 / |η i|) * w i :=
    intervalIntegral.integral_mono_on ht.le
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2
        (integrableOn_activeMass_Ioc hη hw _ _)) (by simp) h1
  have h4 : 0 ≤ ∫ s in t..0, activeMass η w s :=
    intervalIntegral.integral_nonneg ht.le fun s _ => activeMass_nonneg hw s
  rw [intervalIntegral.integral_const, smul_eq_mul] at h3
  have h5 : slope (fun t => max (gain η w t) 0) 0 t
      = (∫ s in t..0, activeMass η w s) / (0 - t) := by
    rw [slope_def_field, h2, ← neg_sub, ← neg_sub (0 : ℝ) t, neg_div_neg_eq]
  have h6 : 0 < 0 - t := by linarith
  rw [h5, abs_of_nonneg (div_nonneg h4 h6.le), div_le_iff₀ h6]
  linarith

end PriorPath

@[expose] public section

open PriorPath

/-! ### Choice probabilities -/

/-- The payoff gain `η_i = u(a₁, i) - u(a₀, i)`. -/
def payoffGain (d : DecisionProblem Ω A) (a₀ a₁ : A) (i : Ω) : ℝ :=
  d.payoff a₁ i - d.payoff a₀ i

/-- The ex ante probability `s_P(p)` of choosing `a₁` from the pair `a₀`, `a₁` at prior `p`.
Ties favor `a₀`. The comparison ignores any other actions in `d`. The weighted payoffs
`∑ i, p_i b_i(x) u(a, i)` are proportional to the expected payoffs given the signal `x`. -/
noncomputable def choiceProb [Nonempty Ω] (d : DecisionProblem Ω A) (a₀ a₁ : A)
    (P : Experiment Ω X) (p : FinDist Ω) : ℝ :=
  ∑ i, p i * (P.law i).real {x | d.score (fun i => p i * P.posterior x i) a₀
    < d.score (fun i => p i * P.posterior x i) a₁}

/-- The probability of a strict preference for the second action lies in the unit interval. -/
lemma choiceProb_mem_Icc [Nonempty Ω] (d : DecisionProblem Ω A) (a₀ a₁ : A)
    (P : Experiment Ω X) (p : FinDist Ω) : choiceProb d a₀ a₁ P p ∈ Set.Icc (0 : ℝ) 1 := by
  unfold choiceProb
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (p.2.1 i) ENNReal.toReal_nonneg
  · refine le_trans ?_ (le_of_eq (show ∑ i, p i = 1 from p.2.2))
    refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (p.2.1 i) ?_
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp)

private lemma mass_prior_pos (η : Ω → ℝ) (π : FinDist Ω) (t : ℝ) : 0 < mass η π t :=
  mass_pos (fun i => π.2.1 i) π.exists_pmf_pos t

/-- The prior `p(t)`, proportional to `π_i e^{t/η_i}`. -/
noncomputable def pathPrior (η : Ω → ℝ) (π : FinDist Ω) (t : ℝ) : FinDist Ω :=
  ⟨fun i => π i * Real.exp (t / η i) / ∑ j, π j * Real.exp (t / η j), fun i => by
    exact div_nonneg (mul_nonneg (π.2.1 i) (Real.exp_nonneg _)) (mass_prior_pos η π t).le, by
    rw [← Finset.sum_div]
    exact div_self (mass_prior_pos η π t).ne'⟩

/-- The exponential path preserves the support of its initial prior, including at the boundary. -/
lemma pathPrior_pos_iff (η : Ω → ℝ) (π : FinDist Ω) (t : ℝ) (i : Ω) :
    0 < pathPrior η π t i ↔ 0 < π i := by
  change 0 < π i * Real.exp (t / η i) / mass η π t ↔ _
  rw [lt_div_iff₀ (mass_prior_pos η π t), zero_mul, mul_pos_iff_of_pos_right (Real.exp_pos _)]

private lemma mass_mul_pathPrior (η : Ω → ℝ) (π : FinDist Ω) (t : ℝ) (i : Ω) :
    mass η π t * pathPrior η π t i = π i * Real.exp (t / η i) := by
  change mass η π t * (π i * Real.exp (t / η i) / mass η π t) = _
  exact mul_div_cancel₀ _ (mass_prior_pos η π t).ne'

private lemma fullSupport_pathPrior (η : Ω → ℝ) {π : FinDist Ω} (hπ : FullSupport π) (t : ℝ) :
    FullSupport (pathPrior η π t) := fun i =>
  (pathPrior_pos_iff η π t i).2 (hπ i)

private lemma mass_zero (η : Ω → ℝ) (π : FinDist Ω) : mass η π 0 = 1 := by
  have h1 : ∑ i, π i = 1 := π.2.2
  simp [mass, h1]

private lemma pathPrior_zero (η : Ω → ℝ) (π : FinDist Ω) : pathPrior η π 0 = π := by
  refine Subtype.ext (funext fun i => ?_)
  have h1 := mass_mul_pathPrior η π 0 i
  rw [mass_zero, one_mul, zero_div, Real.exp_zero, mul_one] at h1
  exact h1

section

variable [Nonempty Ω] [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  (d : DecisionProblem Ω A) [d.Continuous] {a₀ a₁ : A} (P : Experiment Ω X)

/-- The weights `π_i b_i(x)` of the states after signal `x`. -/
private noncomputable def bayesWeights (π : FinDist Ω) (x : X) (i : Ω) : ℝ := π i * P.posterior x i

private lemma bayesWeights_nonneg (π : FinDist Ω) (x : X) (i : Ω) : 0 ≤ bayesWeights P π x i :=
  mul_nonneg (π.2.1 i) ((P.posterior x).2.1 i)

private lemma measurable_bayesWeights (π : FinDist Ω) (i : Ω) : Measurable fun x => bayesWeights P π
    x i :=
  (P.hasDensity_posterior.measurable i).const_mul _

private lemma measurable_gain_bayesWeights (η : Ω → ℝ) (π : FinDist Ω) :
    Measurable fun z : X × ℝ => gain η (bayesWeights P π z.1) z.2 := by
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 : Measurable fun z : X × ℝ => bayesWeights P π z.1 i :=
    (measurable_bayesWeights P π i).comp measurable_fst
  exact (h1.mul (measurable_snd.div_const _).exp).mul_const _

private lemma measurable_gain_bayesWeights_left (η : Ω → ℝ) (π : FinDist Ω) (t : ℝ) :
    Measurable fun x : X => gain η (bayesWeights P π x) t :=
  Finset.measurable_sum _ fun i _ => ((measurable_bayesWeights P π i).mul_const _).mul_const _

private lemma measurable_activeMass_bayesWeights (η : Ω → ℝ) (π : FinDist Ω) :
    Measurable fun z : X × ℝ => activeMass η (bayesWeights P π z.1) z.2 := by
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_gain_bayesWeights P η π)) ?_
    measurable_const
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 : Measurable fun z : X × ℝ => bayesWeights P π z.1 i :=
    (measurable_bayesWeights P π i).comp measurable_fst
  exact h1.mul (measurable_snd.div_const _).exp

omit [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
  [Nonempty A] [d.Continuous] in
/-- The gain along the path is a positive multiple of the payoff difference at the prior `p(t)`. -/
private lemma gain_bayesWeights (π : FinDist Ω) (x : X) (t : ℝ) :
    gain (payoffGain d a₀ a₁) (bayesWeights P π x) t = mass (payoffGain d a₀ a₁) π t *
      (d.score (fun i => pathPrior (payoffGain d a₀ a₁) π t i * P.posterior x i) a₁
        - d.score (fun i => pathPrior (payoffGain d a₀ a₁) π t i * P.posterior x i) a₀) := by
  rw [DecisionProblem.score, DecisionProblem.score, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := mass_mul_pathPrior (payoffGain d a₀ a₁) π t i
  rw [bayesWeights, mul_right_comm (π i), ← h1, payoffGain]
  ring

omit [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
  [Nonempty A] [d.Continuous] in
/-- The integral over signals of the derivative is `Z(t) s_P(p(t))`. -/
private lemma integral_activeMass_bayesWeights (π : FinDist Ω) (t : ℝ) :
    ∫ x, activeMass (payoffGain d a₀ a₁) (bayesWeights P π x) t ∂P.sumLaw
      = mass (payoffGain d a₀ a₁) π t *
        choiceProb d a₀ a₁ P (pathPrior (payoffGain d a₀ a₁) π t) := by
  classical
  have hg := fun x => gain_bayesWeights d P (a₀ := a₀) (a₁ := a₁) π x t
  obtain ⟨η, hηdef⟩ : ∃ η, η = payoffGain d a₀ a₁ := ⟨_, rfl⟩
  rw [← hηdef] at hg ⊢
  obtain ⟨S, hS⟩ : ∃ S : Set X, S = {x | d.score (fun i => pathPrior η π t i *
    P.posterior x i) a₀ < d.score (fun i => pathPrior η π t i * P.posterior x i) a₁} := ⟨_, rfl⟩
  have hmem : ∀ x, 0 < gain η (bayesWeights P π x) t ↔ x ∈ S := fun x => by
    rw [hg, mul_pos_iff_of_pos_left (mass_prior_pos _ π t), sub_pos, hS]; rfl
  have hSm : MeasurableSet S := by
    have h1 := measurableSet_lt (measurable_const (a := (0 : ℝ)))
      (measurable_gain_bayesWeights_left P η π t)
    exact (Set.ext hmem : {x | 0 < gain η (bayesWeights P π x) t} = S) ▸ h1
  have h1 : ∀ x, activeMass η (bayesWeights P π x) t
      = ∑ i, π i * Real.exp (t / η i) * (P.posterior x i * S.indicator 1 x) := fun x => by
    by_cases hx : x ∈ S
    · rw [activeMass_of_pos ((hmem x).2 hx), mass]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem hx, bayesWeights, Pi.one_apply]; ring
    · rw [activeMass_of_not_pos fun h => hx ((hmem x).1 h)]
      simp [Set.indicator_of_notMem hx]
  have hint : ∀ i, Integrable (fun x => P.posterior x i * S.indicator (1 : X → ℝ) x) P.sumLaw :=
    fun i => by
      refine (P.hasDensity_posterior.integrable i).mul_bdd (c := 1)
        (measurable_const.indicator hSm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ S <;> simp [hx]
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => (hint i).const_mul _, choiceProb, ← hS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, ← mul_assoc, mass_mul_pathPrior, ← P.hasDensity_posterior.integral_law,
    integral_indicator_one hSm]

/-- The gain in value over always taking `a₀` is the expected positive part of the gain. -/
private lemma value_sub_eq_integral_max (h2 : ∀ a, a = a₀ ∨ a = a₁) (π : FinDist Ω) :
    value d P π - ∑ i, π i * d.payoff a₀ i
      = ∫ x, max (gain (payoffGain d a₀ a₁) (bayesWeights P π x) 0) 0 ∂P.sumLaw := by
  have h3 := rulePayoff_eq d P.hasDensity_posterior π (δ := fun _ => a₀) measurable_const
  have h4 : ∑ i, π i * d.payoff a₀ i = ∑ i, π i * rulePayoff d P (fun _ => a₀) i := by
    simp [rulePayoff]
  rw [value_eq_integral d P.hasDensity_posterior, h4, h3.1,
    ← integral_sub (integrable_maxScore d P.hasDensity_posterior π) h3.2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [gain_bayesWeights, mass_zero, one_mul, pathPrior_zero]
  set y : Ω → ℝ := fun i => π i * P.posterior x i
  have h5 : d.maxScore y = max (d.score y a₁) (d.score y a₀) := by
    refine le_antisymm (d.maxScore_le fun a => ?_)
      (max_le (d.score_le_maxScore _ _) (d.score_le_maxScore _ _))
    rcases h2 a with rfl | rfl
    exacts [le_max_right _ _, le_max_left _ _]
  rw [h5, ← max_sub_sub_right, sub_self]

omit [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
  [Nonempty A] [d.Continuous] in
private lemma integrable_max_gain (a₀ a₁ : A) (π : FinDist Ω) :
    Integrable (fun x => max (gain (payoffGain d a₀ a₁) (bayesWeights P π x) 0) 0) P.sumLaw := by
  have h1 : ∀ i, Integrable (fun x => bayesWeights P π x i) P.sumLaw := fun i =>
    (P.hasDensity_posterior.integrable i).const_mul _
  have h3 : Integrable (fun x => gain (payoffGain d a₀ a₁) (bayesWeights P π x) 0) P.sumLaw :=
    integrable_finsetSum _ fun i _ => ((h1 i).mul_const _).mul_const _
  exact h3.pos_part

/-- **Equation (S3).** The gain in value over always taking action `a₀` is an integral of choice
probabilities along a path of priors: `V_d(P, π) - ∑ i, π_i u(a₀, i) = ∫_{-∞}^0 Z(t) s_P(p(t)) dt`,
where `Z(t) = ∑ i, π_i e^{t/η_i}` and `p(t)_i = π_i e^{t/η_i} / Z(t)`. -/
theorem value_sub_eq_integral_choiceProb (h2 : ∀ a, a = a₀ ∨ a = a₁)
    (hη : ∀ i, payoffGain d a₀ a₁ i ≠ 0) (π : FinDist Ω) :
    value d P π - ∑ i, π i * d.payoff a₀ i
      = ∫ t in Set.Iic 0, (∑ i, π i * Real.exp (t / payoffGain d a₀ a₁ i)) *
          choiceProb d a₀ a₁ P (pathPrior (payoffGain d a₀ a₁) π t) := by
  set η := payoffGain d a₀ a₁ with hηdef
  have hw := bayesWeights_nonneg P π
  have hint : Integrable (Function.uncurry fun (x : X) (t : ℝ) =>
      activeMass η (bayesWeights P π x) t) (P.sumLaw.prod (volume.restrict (Set.Iic 0))) := by
    refine (integrable_prod_iff (measurable_activeMass_bayesWeights P η π).aestronglyMeasurable).2
      ⟨Eventually.of_forall fun x => (integral_activeMass hη (hw x)).1, ?_⟩
    refine (integrable_max_gain d P a₀ a₁ π).congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [← hηdef, ← (integral_activeMass hη (hw x)).2]
    exact integral_congr_ae (Eventually.of_forall fun t =>
      (Real.norm_of_nonneg (activeMass_nonneg (hw x) t)).symm)
  rw [value_sub_eq_integral_max d P h2 π, ← hηdef]
  calc ∫ x, max (gain η (bayesWeights P π x) 0) 0 ∂P.sumLaw
      = ∫ x, (∫ t in Set.Iic 0, activeMass η (bayesWeights P π x) t) ∂P.sumLaw :=
        integral_congr_ae (Eventually.of_forall fun x => (integral_activeMass hη (hw x)).2.symm)
    _ = ∫ t in Set.Iic 0, ∫ x, activeMass η (bayesWeights P π x) t ∂P.sumLaw :=
        integral_integral_swap hint
    _ = _ := integral_congr_ae (Eventually.of_forall fun t =>
        integral_activeMass_bayesWeights d P π t)

/-- The gain in value along the path of priors is the expected positive part of the gain. -/
private lemma mass_mul_value_sub (h2 : ∀ a, a = a₀ ∨ a = a₁) (π : FinDist Ω) (t : ℝ) :
    mass (payoffGain d a₀ a₁) π t * (value d P (pathPrior (payoffGain d a₀ a₁) π t)
        - ∑ i, pathPrior (payoffGain d a₀ a₁) π t i * d.payoff a₀ i)
      = ∫ x, max (gain (payoffGain d a₀ a₁) (bayesWeights P π x) t) 0 ∂P.sumLaw := by
  rw [value_sub_eq_integral_max d P h2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [mul_max_of_nonneg _ _ (mass_prior_pos _ π t).le, mul_zero, gain_bayesWeights,
    gain_bayesWeights,
    mass_zero, one_mul, pathPrior_zero]

/-- **Choice probabilities from values.** The choice probability at `π` is the left derivative at
`t = 0` of `Z(t) (V_d(P, p(t)) - ∑ i, p(t)_i u(a₀, i))`, with `Z` and `p` as above. The left
derivative implements the rule that ties are resolved in favor of `a₀`. -/
theorem hasDerivWithinAt_value_pathPrior (h2 : ∀ a, a = a₀ ∨ a = a₁)
    (hη : ∀ i, payoffGain d a₀ a₁ i ≠ 0) (π : FinDist Ω) :
    HasDerivWithinAt (fun t => (∑ i, π i * Real.exp (t / payoffGain d a₀ a₁ i)) *
        (value d P (pathPrior (payoffGain d a₀ a₁) π t)
          - ∑ i, pathPrior (payoffGain d a₀ a₁) π t i * d.payoff a₀ i))
      (choiceProb d a₀ a₁ P π) (Set.Iio 0) 0 := by
  change HasDerivWithinAt (fun t => mass (payoffGain d a₀ a₁) π t *
    (value d P (pathPrior (payoffGain d a₀ a₁) π t)
      - ∑ i, pathPrior (payoffGain d a₀ a₁) π t i * d.payoff a₀ i)) _ _ _
  set η := payoffGain d a₀ a₁ with hηdef
  have hw := bayesWeights_nonneg P π
  have h1i : ∀ i, Integrable (fun x => bayesWeights P π x i) P.sumLaw := fun i =>
    (P.hasDensity_posterior.integrable i).const_mul _
  have hmeas : ∀ t, Measurable fun x => max (gain η (bayesWeights P π x) t) 0 := fun t =>
    (measurable_gain_bayesWeights_left P η π t).max measurable_const
  have hintt : ∀ t, Integrable (fun x => max (gain η (bayesWeights P π x) t) 0)
      P.sumLaw := fun t => by
    have h3 : Integrable (fun x => gain η (bayesWeights P π x) t) P.sumLaw :=
      integrable_finsetSum _ fun i _ => ((h1i i).mul_const _).mul_const _
    exact h3.pos_part
  simp only [hηdef, mass_mul_value_sub d P h2 π]
  rw [← hηdef, hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have h3 : ∫ x, activeMass η (bayesWeights P π x) 0 ∂P.sumLaw = choiceProb d a₀ a₁ P π := by
    rw [hηdef, integral_activeMass_bayesWeights d P π 0, mass_zero, one_mul, pathPrior_zero]
  rw [← h3]
  have h4 : ∀ t, slope (fun t => ∫ x, max (gain η (bayesWeights P π x) t) 0 ∂P.sumLaw) 0 t
      = ∫ x, slope (fun t => max (gain η (bayesWeights P π x) t) 0) 0 t ∂P.sumLaw := fun t => by
    simp only [slope_def_field]
    rw [integral_div, integral_sub (hintt t) (hintt 0)]
  simp only [funext h4]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ∑ i, Real.exp (1 / |η i|) * bayesWeights P π x i) ?_ ?_
    (integrable_finsetSum _ fun i _ => (h1i i).const_mul _)
    (Eventually.of_forall fun x => tendsto_slope_max_gain hη (hw x))
  · refine Eventually.of_forall fun t => ?_
    simp only [slope_def_field]
    exact (((hmeas t).sub (hmeas 0)).div_const _).aestronglyMeasurable
  · have h5 : ∀ᶠ t : ℝ in 𝓝[<] 0, -1 ≤ t :=
      (eventually_ge_nhds (by norm_num : (-1 : ℝ) < 0)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h5, self_mem_nhdsWithin] with t ht1 ht
    exact Eventually.of_forall fun x => abs_slope_max_gain_le hη (hw x) ht ht1

variable {P} {Q : Experiment Ω Y}

/-- Choice probabilities along the path of priors determine value. -/
private lemma value_eq_of_choiceProb_eq (h2 : ∀ a, a = a₀ ∨ a = a₁)
    (hη : ∀ i, payoffGain d a₀ a₁ i ≠ 0) {π : FinDist Ω}
    (h : ∀ t, choiceProb d a₀ a₁ P (pathPrior (payoffGain d a₀ a₁) π t)
      = choiceProb d a₀ a₁ Q (pathPrior (payoffGain d a₀ a₁) π t)) :
    value d P π = value d Q π := by
  have h1 := value_sub_eq_integral_choiceProb d P h2 hη π
  simp only [h] at h1
  rw [← value_sub_eq_integral_choiceProb d Q h2 hη π] at h1
  linarith

/-- Values along the path of priors determine the choice probability. -/
private lemma choiceProb_eq_of_value_eq (h2 : ∀ a, a = a₀ ∨ a = a₁)
    (hη : ∀ i, payoffGain d a₀ a₁ i ≠ 0) {π : FinDist Ω}
    (h : ∀ t, value d P (pathPrior (payoffGain d a₀ a₁) π t)
      = value d Q (pathPrior (payoffGain d a₀ a₁) π t)) :
    choiceProb d a₀ a₁ P π = choiceProb d a₀ a₁ Q π := by
  have h1 := hasDerivWithinAt_value_pathPrior d P h2 hη π
  simp only [h] at h1
  exact (uniqueDiffWithinAt_Iio 0).eq_deriv _ h1 (hasDerivWithinAt_value_pathPrior d Q h2 hη π)

/-- **Proposition S6 (Aggregate choices).** In a decision between two actions whose payoffs differ
in every state, the choice probabilities at all priors with full support and the values at all
priors with full support determine each other. -/
theorem choiceProb_eq_iff_sameValue (h2 : ∀ a, a = a₀ ∨ a = a₁)
    (hη : ∀ i, payoffGain d a₀ a₁ i ≠ 0) :
    (∀ π, FullSupport π → choiceProb d a₀ a₁ P π = choiceProb d a₀ a₁ Q π) ↔ P ∼[d] Q :=
  ⟨fun h _ hπ => value_eq_of_choiceProb_eq d h2 hη fun t => h _ (fullSupport_pathPrior _ hπ t),
    fun h _ hπ => choiceProb_eq_of_value_eq d h2 hη fun t => h _ (fullSupport_pathPrior _ hπ t)⟩

/-- The same result for all priors, with or without full support. -/
theorem choiceProb_eq_iff_value_eq (h2 : ∀ a, a = a₀ ∨ a = a₁)
    (hη : ∀ i, payoffGain d a₀ a₁ i ≠ 0) :
    (∀ π, choiceProb d a₀ a₁ P π = choiceProb d a₀ a₁ Q π) ↔ ∀ π, value d P π = value d Q π :=
  ⟨fun h _ => value_eq_of_choiceProb_eq d h2 hη fun _ => h _,
    fun h _ => choiceProb_eq_of_value_eq d h2 hη fun _ => h _⟩

end

end

end MathEconLib.Information
