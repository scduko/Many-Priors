/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Value
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Garblings

## Main definitions

* `Experiment.map P f hf`: the experiment that reports `f x` instead of the signal `x`.
* `Experiment.report P`: the experiment that reports the posterior of `P`.

## Main statements

* `BlackwellGE.refl`, `BlackwellGE.trans`: the Blackwell relation is a preorder, and so is the
  ranking `P ⪰[d] Q` in a decision problem (`RankGE.refl`, `RankGE.trans`).
* `sameValue_iff_rankGE`: experiments have equal values if and only if each is at least as valuable
  as the other.
* `BlackwellGE.value_le`: a garbling is never more valuable, which is the easy direction of
  Blackwell's theorem. The converse is in `EveryPrior.Ranking.Blackwell`.
* `Experiment.blackwellEquiv_report`: an experiment is equivalent to the one that reports its
  posterior.
* `blackwellEquiv_of_signalDist_eq`: experiments whose posteriors have the same distribution are
  equivalent.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section 2.
* David Blackwell (1951), *Comparison of Experiments*, Proceedings of the Second Berkeley Symposium
  on Mathematical Statistics and Probability, 93–102.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace MathEconLib.Probability
open scoped ENNReal

namespace MathEconLib.Information

variable {Ω X Y Z A : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {P : Experiment Ω X} {Q : Experiment Ω Y} {R : Experiment Ω Z}

/-! ### The rankings are preorders -/

/-- Every experiment is a garbling of itself. -/
@[refl]
lemma BlackwellGE.refl (P : Experiment Ω X) : P ⪰ᴮ P :=
  ⟨Kernel.id, inferInstance, fun _ => Measure.id_comp.symm⟩

/-- A garbling of a garbling is a garbling. -/
@[trans]
lemma BlackwellGE.trans (h₁ : P ⪰ᴮ Q) (h₂ : Q ⪰ᴮ R) : P ⪰ᴮ R := by
  obtain ⟨G, hG, h₁⟩ := h₁
  obtain ⟨H, hH, h₂⟩ := h₂
  exact ⟨H ∘ₖ G, inferInstance, fun i => by rw [h₂, h₁, Measure.comp_assoc]⟩

/-- Equivalence is reflexive. -/
@[refl]
lemma BlackwellEquiv.refl (P : Experiment Ω X) : P ∼ᴮ P := ⟨.refl P, .refl P⟩

/-- Equivalence is symmetric. -/
@[symm]
lemma BlackwellEquiv.symm (h : P ∼ᴮ Q) : Q ∼ᴮ P := ⟨h.2, h.1⟩

/-- Equivalence is transitive. -/
@[trans]
lemma BlackwellEquiv.trans (h₁ : P ∼ᴮ Q) (h₂ : Q ∼ᴮ R) : P ∼ᴮ R :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

section Rankings

variable [Fintype Ω] [MeasurableSpace A] {d : DecisionProblem Ω A}

/-- The ranking in `d` is reflexive. -/
@[refl]
lemma RankGE.refl (P : Experiment Ω X) : P ⪰[d] P := fun _ _ => le_rfl

/-- The ranking in `d` is transitive. -/
@[trans]
lemma RankGE.trans (h₁ : P ⪰[d] Q) (h₂ : Q ⪰[d] R) : P ⪰[d] R := fun π hπ =>
  (h₂ π hπ).trans (h₁ π hπ)

/-- Equality of values in `d` is reflexive. -/
@[refl]
lemma SameValue.refl (P : Experiment Ω X) : P ∼[d] P := fun _ _ => rfl

/-- Equality of values in `d` is symmetric. -/
@[symm]
lemma SameValue.symm (h : P ∼[d] Q) : Q ∼[d] P := fun π hπ => (h π hπ).symm

/-- Equality of values in `d` is transitive. -/
@[trans]
lemma SameValue.trans (h₁ : P ∼[d] Q) (h₂ : Q ∼[d] R) : P ∼[d] R := fun π hπ =>
  (h₁ π hπ).trans (h₂ π hπ)

/-- Two experiments have the same value at every full-support prior if and only if each is at least
as valuable as the other. -/
lemma sameValue_iff_rankGE : P ∼[d] Q ↔ P ⪰[d] Q ∧ Q ⪰[d] P :=
  ⟨fun h => ⟨fun π hπ => (h π hπ).ge, fun π hπ => (h π hπ).le⟩,
    fun h π hπ => le_antisymm (h.2 π hπ) (h.1 π hπ)⟩

end Rankings

/-! ### Garblings -/

/-- Processing the signal by a deterministic map is a garbling. -/
lemma BlackwellGE.of_map {f : X → Y} (hf : Measurable f) (h : ∀ i, Q.law i = (P.law i).map f) :
    P ⪰ᴮ Q :=
  ⟨Kernel.deterministic f hf, inferInstance, fun i => by
    rw [h, Measure.deterministic_comp_eq_map]⟩

/-- The experiment that reports `f x` instead of the signal `x`. -/
noncomputable def Experiment.map (P : Experiment Ω X) (f : X → Y) (hf : Measurable f) :
    Experiment Ω Y where
  law i := (P.law i).map f
  isProbabilityMeasure_law _ :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

/-- Relabeling the signals gives an equivalent experiment. -/
lemma Experiment.blackwellEquiv_map (P : Experiment Ω X) (e : X ≃ᵐ Y) :
    P ∼ᴮ P.map e e.measurable :=
  ⟨.of_map e.measurable fun _ => rfl, .of_map e.symm.measurable fun i => by
    change P.law i = ((P.law i).map e).map e.symm
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]⟩

/-- Every experiment with `n` signals is equivalent to one with signals in `Fin n`. -/
lemma Experiment.exists_blackwellEquiv_fin [Finite X] [MeasurableSingletonClass X]
    (P : Experiment Ω X) : ∃ P' : Experiment Ω (Fin (Nat.card X)), P ∼ᴮ P' :=
  ⟨_, P.blackwellEquiv_map
    ⟨Finite.equivFin X, measurable_of_countable _, measurable_of_countable _⟩⟩

section Value

variable [Fintype Ω] [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A]

/-- **Easy direction of Blackwell's theorem.** A garbling is never more valuable. -/
theorem BlackwellGE.value_le (h : P ⪰ᴮ Q) (d : DecisionProblem Ω A) [d.Continuous]
    (π : FinDist Ω) : value d Q π ≤ value d P π := by
  obtain ⟨G, hG, hQ⟩ := h
  obtain ⟨δ, hδ, hopt⟩ := exists_isMaxOn_rule d Q π
  have hL := P.hasDensity_likelihood
  obtain ⟨B, hB⟩ := d.exists_payoff_bound
  have hu : ∀ i, Measurable fun z => d.payoff (δ z) i := fun i =>
    (d.continuous_payoff i).measurable.comp hδ
  have hint : ∀ i, ∀ (m : Measure Y) [IsFiniteMeasure m],
      Integrable (fun z => d.payoff (δ z) i) m := fun i m _ =>
    (integrable_const B).mono' (hu i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hB _ _)
  -- the payoff of the simulated rule after signal `x`
  let v : X → Ω → ℝ := fun x i => ∫ z, d.payoff (δ z) i ∂G x
  have hvm : ∀ i, Measurable fun x => v x i := fun i =>
    ((hu i).stronglyMeasurable.integral_kernel (κ := G)).measurable
  have hvB : ∀ x i, |v x i| ≤ B := fun x i => by
    have h := norm_integral_le_of_norm_le_const (μ := G x) (f := fun z => d.payoff (δ z) i)
      (C := B) (Filter.Eventually.of_forall fun z => hB _ _)
    simpa using h
  have hlaw : ∀ i, ∫ z, d.payoff (δ z) i ∂Q.law i
      = ∫ x, P.likelihood x i * v x i ∂P.sumLaw := fun i => by
    rw [← hL.integral_law, hQ i, ← Measure.snd_compProd, Measure.snd,
      integral_map measurable_snd.aemeasurable (hu i).aestronglyMeasurable,
      Measure.integral_compProd]
    exact (integrable_const B).mono' ((hu i).comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hB _ _)
  have hint2 : ∀ i, Integrable (fun x => π i * P.likelihood x i * v x i) P.sumLaw := fun i =>
    ((hL.integrable i).const_mul (π i)).mul_bdd (c := B) (hvm i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hvB x i)
  rw [hopt, value_eq_integral d hL]
  simp only [rulePayoff]
  calc ∑ i, π i * ∫ z, d.payoff (δ z) i ∂Q.law i
      = ∫ x, ∑ i, π i * P.likelihood x i * v x i ∂P.sumLaw := by
        rw [integral_finsetSum _ fun i _ => hint2 i]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hlaw, ← integral_const_mul]
        simp only [mul_assoc]
    _ ≤ ∫ x, d.maxScore (fun i => π i * P.likelihood x i) ∂P.sumLaw := by
        refine integral_mono (integrable_finsetSum _ fun i _ => hint2 i)
          (integrable_maxScore d hL π)
          fun x => ?_
        have : ∑ i, π i * P.likelihood x i * v x i
            = ∫ z, d.score (fun i => π i * P.likelihood x i) (δ z) ∂G x := by
          simp only [DecisionProblem.score, v]
          rw [integral_finsetSum _ fun i _ => (hint i _).const_mul _]
          exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
        simp only [this]
        have h2 : Integrable (fun z => d.score (fun i => π i * P.likelihood x i) (δ z)) (G x) :=
          integrable_finsetSum _ fun i _ => (hint i _).const_mul _
        refine (integral_mono h2 (integrable_const _) fun z => d.score_le_maxScore _ _).trans ?_
        simp

/-- Blackwell's ranking implies the ranking in every problem. -/
lemma BlackwellGE.rankGE (h : P ⪰ᴮ Q) (d : DecisionProblem Ω A) [d.Continuous] : P ⪰[d] Q :=
  fun π _ => h.value_le d π

/-- Equivalent experiments have the same value in every problem at every prior. -/
lemma BlackwellEquiv.value_eq (h : P ∼ᴮ Q) (d : DecisionProblem Ω A) [d.Continuous]
    (π : FinDist Ω) : value d P π = value d Q π :=
  le_antisymm (h.2.value_le d π) (h.1.value_le d π)

/-- Rankings do not change if the experiments are replaced by equivalent ones. -/
lemma BlackwellEquiv.rankGE_iff {X' Y' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    {P' : Experiment Ω X'} {Q' : Experiment Ω Y'} (hP : P ∼ᴮ P') (hQ : Q ∼ᴮ Q')
    (d : DecisionProblem Ω A) [d.Continuous] : P ⪰[d] Q ↔ P' ⪰[d] Q' := by
  simp only [RankGE, hP.value_eq, hQ.value_eq]

/-- Reporting the optimal action instead of the signal does not affect the value of an experiment in
the problem and at the prior for which the action is chosen. -/
lemma Experiment.exists_value_map_eq (P : Experiment Ω X) (d : DecisionProblem Ω A) [d.Continuous]
    (π : FinDist Ω) : ∃ (δ : X → A) (hδ : Measurable δ), value d (P.map δ hδ) π = value d P π := by
  obtain ⟨δ, hδ, hopt⟩ := exists_isMaxOn_rule d P π
  refine ⟨δ, hδ, le_antisymm (BlackwellGE.value_le (.of_map hδ fun _ => rfl) d π) ?_⟩
  refine le_trans (le_of_eq ?_) (sum_rulePayoff_le_value d (P.map δ hδ) π measurable_id)
  rw [hopt]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  exact (integral_map hδ.aemeasurable
    (d.continuous_payoff i).measurable.aestronglyMeasurable).symm

end Value

/-! ### Reporting the posterior -/

section Posterior

variable [Fintype Ω] [Nonempty Ω] (P : Experiment Ω X)

omit [Fintype Ω] in
include P in
/-- The signal space of an experiment is nonempty if there is a state. -/
lemma Experiment.nonempty_signal : Nonempty X :=
  (P.law (Classical.arbitrary Ω)).nonempty_of_neZero

/-- In state `i` the posterior `b` has distribution `n b_i μ_P(db)`. -/
lemma Experiment.law_map_posterior (i : Ω) :
    (P.law i).map P.posterior = P.signalDist.withDensity
      fun b => ENNReal.ofReal (Fintype.card Ω * b i) := by
  have hb := P.measurable_posterior
  have hbi : Measurable fun b : FinDist Ω => ENNReal.ofReal (b i) :=
    (FinDist.measurable_apply i).ennreal_ofReal
  have hn : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := by simp
  ext B hB
  rw [Measure.map_apply hb hB, P.hasDensity_posterior.law_eq i, withDensity_apply _ (hb hB),
    withDensity_apply _ hB]
  simp_rw [ENNReal.ofReal_mul (Nat.cast_nonneg (Fintype.card Ω)), ENNReal.ofReal_natCast]
  rw [lintegral_const_mul _ hbi, Experiment.signalDist, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hn (by simp), one_mul,
    setLIntegral_map hB hbi hb]

/-- The experiment that reports the posterior `b(x)` instead of `x`. -/
noncomputable def Experiment.report : Experiment Ω (FinDist Ω) where
  law i := (P.law i).map P.posterior
  isProbabilityMeasure_law _ := inferInstance

variable [StandardBorelSpace X]

/-- The conditional distribution of the signal given the posterior, under `ν_P`. It is the same in
every state. -/
noncomputable def Experiment.condSignal : Kernel (FinDist Ω) X :=
  have := P.nonempty_signal
  condDistrib id P.posterior P.sumLaw

instance : IsMarkovKernel P.condSignal := by
  have := P.nonempty_signal
  unfold Experiment.condSignal; infer_instance

/-- Disintegration of the signal over the posterior. -/
private lemma Experiment.lintegral_condSignal {φ : FinDist Ω → ℝ≥0∞} (hφ : Measurable φ)
    {E : Set X} (hE : MeasurableSet E) :
    ∫⁻ x, φ (P.posterior x) * P.condSignal (P.posterior x) E ∂P.sumLaw
      = ∫⁻ x in E, φ (P.posterior x) ∂P.sumLaw := by
  have := P.nonempty_signal
  have hb := P.measurable_posterior
  have h1 := compProd_map_condDistrib (μ := P.sumLaw) hb.aemeasurable
    (aemeasurable_id (α := X))
  have hF : Measurable fun p : FinDist Ω × X => φ p.1 * E.indicator 1 p.2 :=
    (hφ.comp measurable_fst).mul ((measurable_one.indicator hE).comp measurable_snd)
  have h2 := congrArg (fun m => ∫⁻ p, φ p.1 * E.indicator 1 p.2 ∂m) h1
  rw [Measure.lintegral_compProd hF, lintegral_map hF (hb.prodMk measurable_id)] at h2
  have h3 : ∀ b, ∫⁻ x, φ b * E.indicator 1 x ∂(condDistrib id P.posterior P.sumLaw) b
      = φ b * P.condSignal b E := fun b => by
    rw [lintegral_const_mul _ (measurable_one.indicator hE), lintegral_indicator_one hE]
    rfl
  simp only [h3] at h2
  have hm : Measurable fun b => φ b * P.condSignal b E := hφ.mul (Kernel.measurable_coe _ hE)
  rw [lintegral_map hm hb] at h2
  rw [h2, ← lintegral_indicator hE]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ E <;> simp [hx]

/-- The state-wise version: conditional on a set of posteriors, the signal can be redrawn. -/
lemma Experiment.lintegral_law_condSignal (i : Ω) {B : Set (FinDist Ω)} (hB : MeasurableSet B)
    {E : Set X} (hE : MeasurableSet E) :
    ∫⁻ x in P.posterior ⁻¹' B, P.condSignal (P.posterior x) E ∂P.law i
      = P.law i (E ∩ P.posterior ⁻¹' B) := by
  have hb := P.measurable_posterior
  have hD := P.hasDensity_posterior
  have hφ : Measurable fun b : FinDist Ω => B.indicator (fun b => ENNReal.ofReal (b i)) b :=
    (FinDist.measurable_apply i).ennreal_ofReal.indicator hB
  have h := P.lintegral_condSignal hφ hE
  have hpre : MeasurableSet (P.posterior ⁻¹' B) := hb hB
  have hker : Measurable fun x => P.condSignal (P.posterior x) E :=
    (Kernel.measurable_coe _ hE).comp hb
  have hdi : Measurable fun x => ENNReal.ofReal (P.posterior x i) :=
    (hD.measurable i).ennreal_ofReal
  rw [hD.law_eq i, withDensity_apply _ (hE.inter hpre),
    setLIntegral_withDensity_eq_setLIntegral_mul _ hdi hker hpre, ← lintegral_indicator hpre]
  rw [Set.inter_comm, ← setLIntegral_indicator hpre]
  refine Eq.trans (lintegral_congr fun x => ?_) (h.trans (lintegral_congr fun x => ?_))
  · by_cases hx : P.posterior x ∈ B <;> simp [hx]
  · by_cases hx : P.posterior x ∈ B <;> simp [hx]

/-- An experiment is equivalent to the one that reports the posterior `b(x)` instead of `x`. -/
theorem Experiment.blackwellEquiv_report : P ∼ᴮ P.report := by
  refine ⟨BlackwellGE.of_map P.measurable_posterior fun _ => rfl,
    P.condSignal, (inferInstance : IsMarkovKernel P.condSignal), fun i => ?_⟩
  change P.law i = ((P.law i).map P.posterior).bind P.condSignal
  ext E hE
  rw [Measure.bind_apply hE (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hE) P.measurable_posterior]
  have := P.lintegral_law_condSignal i MeasurableSet.univ hE
  simpa using this.symm

/-- Experiments with the same distribution of the posterior are equivalent. -/
theorem blackwellEquiv_of_signalDist_eq [StandardBorelSpace Y] {P : Experiment Ω X}
    {Q : Experiment Ω Y} (h : P.signalDist = Q.signalDist) :
    P ∼ᴮ Q := by
  refine P.blackwellEquiv_report.trans (BlackwellEquiv.trans ?_ Q.blackwellEquiv_report.symm)
  have hlaw : ∀ i, P.report.law i = Q.report.law i := fun i => by
    change (P.law i).map P.posterior = (Q.law i).map Q.posterior
    rw [P.law_map_posterior, Q.law_map_posterior, h]
  exact ⟨BlackwellGE.of_map (f := id) measurable_id fun i => by
      rw [hlaw i]; exact Measure.map_id.symm,
    BlackwellGE.of_map (f := id) measurable_id fun i => by
      rw [← hlaw i]; exact Measure.map_id.symm⟩

end Posterior

end MathEconLib.Information
