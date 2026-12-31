/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Loss
public import EveryPrior.ForMathlib.StandardBorelCompact
public import MathEconLib.ForMathlib.MeasureTheory.VonNeumannSelection
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Densities, posteriors, and the value formula

## Main definitions

* `Experiment.HasDensity P lam g`: the signal distributions of `P` have densities `g · i` with
  respect to a common measure `lam`.

## Main statements

* `value_eq_integral`: the value of an experiment is `∫ h_d(π ⊙ g(x)) lam(dx)`.
* `exists_isMaxOn_rule`: the maximum over decision rules in eq. (1) is attained. The measurable
  selection comes from MathEconLib.
* `value_eq_signalDist`, `value_eq_sub_loss_signalDist`: eq. (3),
  `V_d(P, π) = n ∫ h_d(π ⊙ b) μ_P(db)`. This is the case in which the common measure is the sum of
  the signal distributions and the density is the vector `b(x)`.
* `integral_signalDist`: the mean of `μ_P` is `(1/n, …, 1/n)`.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section 2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace MathEconLib.Probability
open scoped ENNReal

namespace MathEconLib.Information

variable {Ω X A : Type*} [Fintype Ω] [MeasurableSpace X]

namespace Experiment

/-- The signal distributions of `P` have densities `g · i` with respect to `lam`. -/
structure HasDensity (P : Experiment Ω X) (lam : Measure X) (g : X → Ω → ℝ) :
    Prop where
  measurable : ∀ i, Measurable fun x => g x i
  nonneg : ∀ x i, 0 ≤ g x i
  law_eq : ∀ i, P.law i = lam.withDensity fun x => ENNReal.ofReal (g x i)

variable {P : Experiment Ω X} {lam : Measure X} {g : X → Ω → ℝ}

namespace HasDensity

omit [Fintype Ω] in
private lemma measurable_pi (hg : P.HasDensity lam g) : Measurable g :=
  measurable_pi_iff.2 hg.measurable

omit [Fintype Ω] in
/-- Integrals over the signal in state `i` in terms of its density. -/
lemma integral_law (hg : P.HasDensity lam g) (i : Ω) (f : X → ℝ) :
    ∫ x, f x ∂P.law i = ∫ x, g x i * f x ∂lam := by
  rw [hg.law_eq, integral_withDensity_eq_integral_toReal_smul
    (hg.measurable i).ennreal_ofReal (by simp)]
  simp [ENNReal.toReal_ofReal (hg.nonneg _ i)]

omit [Fintype Ω] in
private lemma lintegral_eq_one (hg : P.HasDensity lam g) (i : Ω) :
    ∫⁻ x, ENNReal.ofReal (g x i) ∂lam = 1 := by
  have := measure_univ (μ := P.law i)
  rwa [hg.law_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this

omit [Fintype Ω] in
/-- Densities are integrable. -/
lemma integrable (hg : P.HasDensity lam g) (i : Ω) :
    Integrable (fun x => g x i) lam := by
  refine ⟨(hg.measurable i).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => hg.nonneg x i),
    hg.lintegral_eq_one i]
  exact ENNReal.one_lt_top

omit [Fintype Ω] in
/-- Densities integrate to one. -/
lemma integral_eq_one (hg : P.HasDensity lam g) (i : Ω) : ∫ x, g x i ∂lam = 1 := by
  simpa using (hg.integral_law i fun _ => 1).symm

/-- A measurable function of linear growth is integrable along the density. -/
private lemma integrable_comp (hg : P.HasDensity lam g) {F : (Ω → ℝ) → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ y, |F y| ≤ C * ∑ i, |y i|) (π : Ω → ℝ) :
    Integrable (fun x => F fun i => π i * g x i) lam := by
  have hm : Measurable fun x => fun i => π i * g x i :=
    measurable_pi_iff.2 fun i => (hg.measurable i).const_mul _
  have hint : Integrable (fun x => C * ∑ i, |π i * g x i|) lam :=
    (integrable_finsetSum _ fun i _ => ((hg.integrable i).const_mul (π i)).abs).const_mul C
  exact hint.mono' (hF.comp hm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC _)

end HasDensity

instance : IsFiniteMeasure P.sumLaw := by unfold sumLaw; infer_instance

private lemma law_le_sumLaw (P : Experiment Ω X) (i : Ω) : P.law i ≤ P.sumLaw := by
  classical
  unfold sumLaw
  exact Measure.le_iff.2 fun s _ => by
    rw [_root_.sum_apply]
    exact Finset.single_le_sum (f := fun i => P.law i s) (fun _ _ => zero_le) (Finset.mem_univ i)

/-- Each `P_i` is absolutely continuous with respect to `∑ j, P_j`. -/
lemma law_absolutelyContinuous_sumLaw (P : Experiment Ω X) (i : Ω) : P.law i ≪ P.sumLaw :=
  Measure.absolutelyContinuous_of_le (P.law_le_sumLaw i)

/-- The likelihoods `b_i = dP_i/dν_P` are densities with respect to `ν_P`. -/
lemma hasDensity_likelihood (P : Experiment Ω X) : P.HasDensity P.sumLaw P.likelihood where
  measurable i := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  nonneg _ _ := ENNReal.toReal_nonneg
  law_eq i := by
    refine (Measure.withDensity_rnDeriv_eq _ _ (P.law_absolutelyContinuous_sumLaw i)).symm.trans
      (withDensity_congr_ae ?_)
    filter_upwards [Measure.rnDeriv_lt_top (P.law i) P.sumLaw] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm

/-- The measure `∑ j, P_j` has total mass `n`. -/
lemma sumLaw_univ (P : Experiment Ω X) : P.sumLaw Set.univ = Fintype.card Ω := by
  simp [sumLaw]

/-- The total density. -/
lemma HasDensity.sumLaw_eq (hg : P.HasDensity lam g) :
    P.sumLaw = lam.withDensity fun x => ENNReal.ofReal (∑ i, g x i) := by
  ext s hs
  rw [sumLaw, _root_.sum_apply, withDensity_apply _ hs]
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hg.nonneg _ i]
  rw [lintegral_finsetSum _ fun i _ => (hg.measurable i).ennreal_ofReal]
  exact Finset.sum_congr rfl fun i _ => by rw [hg.law_eq, withDensity_apply _ hs]

/-- Bayes's rule: with respect to any dominating measure, `b_i = g_i / ∑ j, g_j`. -/
lemma HasDensity.likelihood_eq (hg : P.HasDensity lam g) :
    ∀ᵐ x ∂P.sumLaw, ∀ i, P.likelihood x i = g x i / ∑ j, g x j := by
  rw [ae_all_iff]
  intro i
  have hms : Measurable fun x => ∑ j, g x j := Finset.measurable_sum _ fun j _ => hg.measurable j
  have hmd : Measurable fun x => ENNReal.ofReal (g x i / ∑ j, g x j) :=
    ((hg.measurable i).div hms).ennreal_ofReal
  have hlaw : P.law i = P.sumLaw.withDensity fun x => ENNReal.ofReal (g x i / ∑ j, g x j) := by
    rw [hg.sumLaw_eq, ← withDensity_mul _ hms.ennreal_ofReal hmd, hg.law_eq]
    congr 1
    ext x
    have hs : 0 ≤ ∑ j, g x j := Finset.sum_nonneg fun j _ => hg.nonneg x j
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul hs]
    rcases hs.eq_or_lt with h0 | h0
    · have : g x i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hg.nonneg x j).1 h0.symm i
        (Finset.mem_univ i)
      simp [this, ← h0]
    · rw [mul_div_cancel₀ _ h0.ne']
  have := Measure.rnDeriv_withDensity P.sumLaw hmd
  rw [← hlaw] at this
  filter_upwards [this] with x hx
  rw [likelihood, hx, ENNReal.toReal_ofReal]
  exact div_nonneg (hg.nonneg x i) (Finset.sum_nonneg fun j _ => hg.nonneg x j)

/-- The normalized likelihoods sum to one almost surely. -/
lemma sum_likelihood (P : Experiment Ω X) : ∀ᵐ x ∂P.sumLaw, ∑ i, P.likelihood x i = 1 := by
  have h1 := P.hasDensity_likelihood.sumLaw_eq
  have hms : Measurable fun x => ENNReal.ofReal (∑ i, P.likelihood x i) :=
    (Finset.measurable_sum _ fun j _ => P.hasDensity_likelihood.measurable j).ennreal_ofReal
  have h2 : P.sumLaw.withDensity (fun _ => 1) = P.sumLaw.withDensity fun x =>
      ENNReal.ofReal (∑ i, P.likelihood x i) := by
    rw [← h1]; exact withDensity_one
  have h3 := (withDensity_eq_iff_of_sigmaFinite aemeasurable_const hms.aemeasurable).1 h2
  filter_upwards [h3] with x hx
  exact (ENNReal.ofReal_eq_one.1 hx.symm)

variable [Nonempty Ω]

/-- The posterior is measurable in the signal. -/
lemma measurable_posterior (P : Experiment Ω X) : Measurable P.posterior := by
  classical
  have hm : Measurable P.likelihood := P.hasDensity_likelihood.measurable_pi
  have hs : MeasurableSet {x | (∀ i, 0 ≤ P.likelihood x i) ∧ ∑ i, P.likelihood x i = 1} := by
    refine MeasurableSet.inter (s₁ := {x | ∀ i, 0 ≤ P.likelihood x i})
      (s₂ := {x | ∑ i, P.likelihood x i = 1}) ?_ ?_
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        measurableSet_le measurable_const (P.hasDensity_likelihood.measurable i)
    · exact measurableSet_eq_fun
        (Finset.measurable_sum _ fun j _ => P.hasDensity_likelihood.measurable j) measurable_const
  refine Measurable.subtype_mk (h := fun x => (P.posterior x).2) ?_
  have : (fun x => (P.posterior x).1) = fun x =>
      if x ∈ {x | (∀ i, 0 ≤ P.likelihood x i) ∧ ∑ i, P.likelihood x i = 1} then P.likelihood x
        else (FinDist.uniform : FinDist Ω).1 := by
    ext x i
    by_cases hx : (∀ i, 0 ≤ P.likelihood x i) ∧ ∑ i, P.likelihood x i = 1
    · rw [posterior, dite_eq_left hx, ite_eq_left (by exact hx)]
    · rw [posterior, dite_eq_right hx, ite_eq_right (by exact hx)]
  rw [this]
  exact Measurable.ite hs hm measurable_const

/-- Almost surely the posterior under the uniform prior is the vector of likelihoods. -/
lemma posterior_eq_likelihood (P : Experiment Ω X) :
    ∀ᵐ x ∂P.sumLaw, ∀ i, P.posterior x i = P.likelihood x i := by
  filter_upwards [P.sum_likelihood] with x hx i
  have : (∀ i, 0 ≤ P.likelihood x i) ∧ ∑ i, P.likelihood x i = 1 :=
    ⟨P.hasDensity_likelihood.nonneg x, hx⟩
  rw [posterior, dite_eq_left this]
  rfl

/-- The vector `b(x)` consists of the densities relative to `∑ j, P_j`. -/
lemma hasDensity_posterior (P : Experiment Ω X) :
    P.HasDensity P.sumLaw fun x i => P.posterior x i where
  measurable i := (measurable_pi_apply i).comp (measurable_subtype_coe.comp P.measurable_posterior)
  nonneg x i := (P.posterior x).2.1 i
  law_eq i := by
    rw [P.hasDensity_likelihood.law_eq i]
    refine withDensity_congr_ae ?_
    filter_upwards [P.posterior_eq_likelihood] with x hx
    rw [hx]

/-- Integrals against `ν_P` of functions of the posterior are `n` times integrals against `μ_P`. -/
lemma integral_sumLaw_posterior (P : Experiment Ω X) {f : FinDist Ω → ℝ} (hf : Measurable f) :
    ∫ x, f (P.posterior x) ∂P.sumLaw = Fintype.card Ω * ∫ b, f b ∂P.signalDist := by
  rw [signalDist, integral_smul_measure, integral_map P.measurable_posterior.aemeasurable
    hf.aestronglyMeasurable]
  simp

instance : IsProbabilityMeasure P.signalDist := by
  constructor
  rw [signalDist, _root_.smul_apply, Measure.map_apply P.measurable_posterior MeasurableSet.univ,
    Set.preimage_univ, sumLaw_univ, smul_eq_mul, ENNReal.inv_mul_cancel] <;> simp

end Experiment

namespace DecisionProblem

variable [TopologicalSpace A] [CompactSpace A] [Nonempty A] (d : DecisionProblem Ω A) [d.Continuous]

private lemma exists_maxScore_bound : ∃ C : ℝ, ∀ y, |d.maxScore y| ≤ C * ∑ i, |y i| := by
  obtain ⟨C, hC0, hC⟩ := d.exists_loss_lipschitz
  refine ⟨C + ∑ i, |d.bestPayoff i|, fun y => ?_⟩
  have h1 : |d.loss y| ≤ C * ∑ i, |y i| := by simpa using hC y 0
  have h2 : |∑ i, y i * d.bestPayoff i| ≤ (∑ i, |d.bestPayoff i|) * ∑ i, |y i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i => |d.bestPayoff i|) (fun _ _ => abs_nonneg _) hi)
        (abs_nonneg _)
  rw [d.maxScore_eq_sub_loss, add_mul]
  exact (abs_sub _ _).trans (by linarith)

end DecisionProblem

section Value

variable [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A] (d : DecisionProblem Ω A) [d.Continuous] {P : Experiment Ω X}
  {lam : Measure X}
  {g : X → Ω → ℝ}

omit [MetrizableSpace A] [Nonempty A] in
/-- The expected payoff of a decision rule. -/
lemma rulePayoff_eq (hg : P.HasDensity lam g) (π : FinDist Ω) {δ : X → A} (hδ : Measurable δ) :
    ∑ i, π i * rulePayoff d P δ i = ∫ x, d.score (fun i => π i * g x i) (δ x) ∂lam ∧
    Integrable (fun x => d.score (fun i => π i * g x i) (δ x)) lam := by
  obtain ⟨B, hB⟩ := d.exists_payoff_bound
  have hint : ∀ i, Integrable (fun x => π i * g x i * d.payoff (δ x) i) lam := fun i => by
    refine ((hg.integrable i).const_mul (π i)).mul_bdd (c := B) ?_ ?_
    · exact ((d.continuous_payoff i).measurable.comp hδ).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => hB _ _
  constructor
  · simp only [DecisionProblem.score, rulePayoff]
    rw [integral_finsetSum _ fun i _ => hint i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg.integral_law, ← integral_const_mul]
    simp only [mul_assoc]
  · exact integrable_finsetSum _ fun i _ => hint i

omit [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] in
/-- The function `h_d` of the weighted densities is integrable. -/
lemma integrable_maxScore (hg : P.HasDensity lam g) (π : Ω → ℝ) :
    Integrable (fun x => d.maxScore fun i => π i * g x i) lam := by
  obtain ⟨C, hC⟩ := d.exists_maxScore_bound
  exact hg.integrable_comp d.continuous_maxScore.measurable hC π

omit [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] in
/-- The function `ℓ_d` of the weighted densities is integrable. -/
lemma integrable_loss (hg : P.HasDensity lam g) (π : Ω → ℝ) :
    Integrable (fun x => d.loss fun i => π i * g x i) lam := by
  obtain ⟨C, -, hC⟩ := d.exists_loss_lipschitz
  exact hg.integrable_comp d.continuous_loss.measurable (C := C)
    (fun y => by simpa using hC y 0) π

/-- An optimal measurable decision rule exists. Since the optimal actions depend on the signal only
through the weights `π ⊙ g(x)`, the selection is made on `Ω → ℝ`, and the signal space need not be
standard Borel. -/
lemma exists_optimal_rule (hg : P.HasDensity lam g) (π : FinDist Ω) :
    ∃ δ : X → A, Measurable δ ∧
      ∀ᵐ x ∂lam, d.score (fun i => π i * g x i) (δ x) = d.maxScore fun i => π i * g x i := by
  have : StandardBorelSpace A := standardBorelSpace_of_compactSpace
  have hm : Measurable fun x => fun i => π i * g x i :=
    measurable_pi_iff.2 fun i => (hg.measurable i).const_mul _
  have hR : MeasurableSet {p : (Ω → ℝ) × A | d.score p.1 p.2 = d.maxScore p.1} :=
    measurableSet_eq_fun d.continuous_score_uncurry.measurable
      (d.continuous_maxScore.measurable.comp measurable_fst)
  obtain ⟨σ, hσ, hσR⟩ := MeasureTheory.MeasurableSet.exists_measurable_selection_ae
    (P.sumLaw.map fun x => fun i => π i * g x i) hR fun y => d.exists_score_eq_maxScore y
  refine ⟨fun x => σ fun i => π i * g x i, hσ.comp hm, ?_⟩
  have hδR := ae_of_ae_map hm.aemeasurable hσR
  rw [hg.sumLaw_eq, ae_withDensity_iff
    (Finset.measurable_sum _ fun j _ => hg.measurable j).ennreal_ofReal] at hδR
  filter_upwards [hδR] with x hx
  by_cases h0 : ∑ i, g x i = 0
  · have h1 : ∀ i, g x i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hg.nonneg x j).1 h0 i (Finset.mem_univ i)
    have h2 : (fun i => π i * g x i) = 0 := by ext i; simp [h1]
    rw [h2]
    have h3 : d.maxScore 0 = 0 := by simpa using d.maxScore_smul le_rfl 0
    simp [h3, DecisionProblem.score]
  · refine hx ?_
    have : 0 < ∑ i, g x i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hg.nonneg x j) (Ne.symm h0)
    simpa using this

/-- The value of an experiment as an integral over signals, for any common dominating measure. -/
theorem value_eq_integral (hg : P.HasDensity lam g) (π : FinDist Ω) :
    value d P π = ∫ x, d.maxScore (fun i => π i * g x i) ∂lam := by
  have hle : ∀ δ : {δ : X → A // Measurable δ},
      ∑ i, π i * rulePayoff d P δ.1 i ≤ ∫ x, d.maxScore (fun i => π i * g x i) ∂lam := by
    rintro ⟨δ, hδ⟩
    obtain ⟨h1, h2⟩ := rulePayoff_eq d hg π hδ
    rw [h1]
    exact integral_mono h2 (integrable_maxScore d hg π) fun x => d.score_le_maxScore _ _
  obtain ⟨δ, hδ, hopt⟩ := exists_optimal_rule d hg π
  have : Nonempty {δ : X → A // Measurable δ} := ⟨⟨δ, hδ⟩⟩
  refine le_antisymm (ciSup_le hle) ?_
  refine le_trans (le_of_eq ?_) (le_ciSup ⟨_, Set.forall_mem_range.2 hle⟩ ⟨δ, hδ⟩)
  rw [(rulePayoff_eq d hg π hδ).1]
  exact (integral_congr_ae hopt).symm

/-- The maximum in eq. (1) is attained by a measurable decision rule. -/
theorem exists_isMaxOn_rule (P : Experiment Ω X) (π : FinDist Ω) :
    ∃ δ : X → A, Measurable δ ∧ value d P π = ∑ i, π i * rulePayoff d P δ i := by
  obtain ⟨δ, hδ, hopt⟩ := exists_optimal_rule d P.hasDensity_likelihood π
  refine ⟨δ, hδ, ?_⟩
  rw [value_eq_integral d P.hasDensity_likelihood, (rulePayoff_eq d P.hasDensity_likelihood π hδ).1]
  exact (integral_congr_ae hopt).symm

/-- The value is an upper bound for the payoff of any measurable rule. -/
lemma sum_rulePayoff_le_value (P : Experiment Ω X) (π : FinDist Ω) {δ : X → A}
    (hδ : Measurable δ) : ∑ i, π i * rulePayoff d P δ i ≤ value d P π := by
  rw [value_eq_integral d P.hasDensity_likelihood, (rulePayoff_eq d P.hasDensity_likelihood π hδ).1]
  exact integral_mono (rulePayoff_eq d P.hasDensity_likelihood π hδ).2
    (integrable_maxScore d P.hasDensity_likelihood π) fun x => d.score_le_maxScore _ _

/-- The expected loss: `∑ i, π i * u_i^* - V_d(P, π) = ∫ ℓ_d(π ⊙ g) dλ`. -/
theorem value_eq_sub_loss (hg : P.HasDensity lam g) (π : FinDist Ω) :
    value d P π = ∑ i, π i * d.bestPayoff i - ∫ x, d.loss (fun i => π i * g x i) ∂lam := by
  rw [value_eq_integral d hg, eq_sub_iff_add_eq, ← integral_add (integrable_maxScore d hg π)
    (integrable_loss d hg π)]
  have : ∀ x, d.maxScore (fun i => π i * g x i) + d.loss (fun i => π i * g x i)
      = ∑ i, π i * g x i * d.bestPayoff i := fun x => by rw [DecisionProblem.loss]; ring
  simp_rw [this]
  rw [integral_finsetSum _ fun i _ => ((hg.integrable i).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const, integral_const_mul, hg.integral_eq_one, mul_one]

variable [Nonempty Ω]

/-- Eq. (3): `V_d(P, π) = n ∫ h_d(π ⊙ b) μ_P(db)`. -/
theorem value_eq_signalDist (P : Experiment Ω X) (π : FinDist Ω) :
    value d P π = Fintype.card Ω * ∫ b, d.maxScore (fun i => π i * b i) ∂P.signalDist := by
  rw [value_eq_integral d P.hasDensity_posterior]
  refine P.integral_sumLaw_posterior (f := fun b => d.maxScore fun i => π i * b i) ?_
  exact d.continuous_maxScore.measurable.comp (measurable_pi_iff.2 fun i =>
    (FinDist.measurable_apply i).const_mul _)

/-- Eq. (3) for the expected loss. -/
theorem value_eq_sub_loss_signalDist (P : Experiment Ω X) (π : FinDist Ω) :
    value d P π = ∑ i, π i * d.bestPayoff i
      - Fintype.card Ω * ∫ b, d.loss (fun i => π i * b i) ∂P.signalDist := by
  rw [value_eq_sub_loss d P.hasDensity_posterior]
  congr 1
  refine P.integral_sumLaw_posterior (f := fun b => d.loss fun i => π i * b i) ?_
  exact d.continuous_loss.measurable.comp (measurable_pi_iff.2 fun i =>
    (FinDist.measurable_apply i).const_mul _)

/-- The mean of `μ_P` is `(1/n, …, 1/n)`. -/
theorem integral_signalDist (P : Experiment Ω X) (i : Ω) :
    ∫ b, b i ∂P.signalDist = 1 / Fintype.card Ω := by
  have h1 := P.integral_sumLaw_posterior (f := fun b => b i)
    (FinDist.measurable_apply i)
  rw [P.hasDensity_posterior.integral_eq_one i] at h1
  have : (Fintype.card Ω : ℝ) ≠ 0 := by simp
  field_simp
  linarith

end Value

end MathEconLib.Information
