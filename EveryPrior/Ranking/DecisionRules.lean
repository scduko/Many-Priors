/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.PosteriorRules
public import EveryPrior.ForMathlib.Minimax

/-!
# Statewise comparison of decision rules

The interpretation in Section 2 of *What a Decision Reveals About an Experiment*. A single problem
ranks two experiments precisely when each decision rule under the second can be matched
state by state by a randomised rule under the first. The matching rule is independent
of the prior.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace MathEconLib.Probability
open scoped ENNReal

namespace MathEconLib.Information

variable {Ω : Type*} [Fintype Ω]

/-- If every weighted average is attainable or better, one choice does at least as well
on all coordinates simultaneously. -/
private lemma exists_statewise {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (z : Ω → ℝ) (m : K → Ω → ℝ) (hc : ∀ i, Continuous fun γ => m γ i)
    (hmix : ∀ γ₁ γ₂ : K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ γ : K, ∀ i, m γ i = (1 - t) * m γ₁ i + t * m γ₂ i)
    (h : ∀ π : FinDist Ω, ∃ γ : K, ∑ i, π i * z i ≤ ∑ i, π i * m γ i) :
    ∃ γ : K, ∀ i, z i ≤ m γ i := by
  classical
  let F (π : FinDist Ω) (γ : K) := ∑ i, π i * (z i - m γ i)
  have hconv : Convex ℝ (Set.range F) := by
    rintro _ ⟨π, rfl⟩ _ ⟨ρ, rfl⟩ s t hs ht hst
    let σ : FinDist Ω := ⟨fun i => s * π i + t * ρ i, fun i =>
      add_nonneg (mul_nonneg hs (π.nonneg i)) (mul_nonneg ht (ρ.nonneg i)), by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          show ∑ i, π i = 1 from π.sum_one, show ∑ i, ρ i = 1 from ρ.sum_one, mul_one, mul_one]
        exact hst⟩
    refine ⟨σ, funext fun γ => ?_⟩
    change ∑ i, (s * π i + t * ρ i) * (z i - m γ i) = s * F π γ + t * F ρ γ
    simp only [F, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcont : ∀ y ∈ Set.range F, Continuous y := by
    rintro _ ⟨π, rfl⟩
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_const.sub (hc i))
  have hmix' : ∀ γ₁ γ₂ : K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ γ, ∀ y ∈ Set.range F, y γ = (1 - t) * y γ₁ + t * y γ₂ := by
    intro γ₁ γ₂ t ht ht'
    obtain ⟨γ, hγ⟩ := hmix γ₁ γ₂ t ht ht'
    refine ⟨γ, ?_⟩
    rintro _ ⟨π, rfl⟩
    simp only [F, hγ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  by_contra! hno
  have hpos : ∀ γ, ∃ y ∈ Set.range F, 0 < y γ := by
    intro γ
    obtain ⟨i, hi⟩ := hno γ
    refine ⟨F (FinDist.pure i), ⟨_, rfl⟩, ?_⟩
    simpa [F, FinDist.pure_apply, ite_mul] using sub_pos.mpr hi
  obtain ⟨_, ⟨π, rfl⟩, hπ⟩ := exists_forall_pos_of_forall_exists_pos hconv hcont hmix' hpos
  obtain ⟨γ, hγ⟩ := h π
  have hlt := hπ γ
  simp only [F, mul_sub, Finset.sum_sub_distrib] at hlt
  exact (not_lt_of_ge hγ) (sub_pos.mp hlt)

variable {X Y A : Type*} [Nonempty Ω] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  {P : Experiment Ω X} {Q : Experiment Ω Y} {d : DecisionProblem Ω A} [d.Continuous]

/-- For each rule on `Q`, a single Markov kernel from signals of `P` to actions achieves
at least the same expected payoff in every state. This is equivalent to ranking by value. -/
theorem rankGE_iff_forall_rule :
    P ⪰[d] Q ↔ ∀ δ : Y → A, Measurable δ → ∃ κ : Kernel X A, IsMarkovKernel κ ∧
      ∀ i, rulePayoff d Q δ i ≤ ∫ a, d.payoff a i ∂(P.law i).bind κ := by
  classical
  constructor
  · intro h δ hδ
    let K := P.jointLaws A
    have : CompactSpace K := isCompact_iff_compactSpace.1 (P.isCompact_jointLaws A)
    have : Nonempty K := (P.jointLaws_nonempty A).to_subtype
    let u (i : Ω) (p : FinDist Ω × A) : ℝ := Fintype.card Ω * p.1 i * d.payoff p.2 i
    have hu : ∀ i, Continuous (u i) := fun i =>
      (continuous_const.mul ((FinDist.continuous_apply i).comp continuous_fst)).mul
        ((d.continuous_payoff i).comp continuous_snd)
    let m (γ : K) (i : Ω) := ∫ p, u i p ∂(γ.1 : Measure (FinDist Ω × A))
    have hc : ∀ i, Continuous fun γ => m γ i := fun i =>
      (ProbabilityMeasure.continuous_integral_of_compactSpace (hu i)).comp continuous_subtype_val
    have hmix : ∀ γ₁ γ₂ : K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ∃ γ : K, ∀ i, m γ i = (1 - t) * m γ₁ i + t * m γ₂ i := by
      rintro ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ t h0 h1
      obtain ⟨γ, hmem, hγ⟩ := P.exists_jointLaw_mixture (γ₁ := γ₁) (γ₂ := γ₂) h₁ h₂ h0 h1
      exact ⟨⟨γ, hmem⟩, fun i => hγ _ (hu i)⟩
    have havg : ∀ π : FinDist Ω, ∃ γ : K,
        ∑ i, π i * rulePayoff d Q δ i ≤ ∑ i, π i * m γ i := by
      intro π
      obtain ⟨τ, hτ, hopt⟩ := exists_isMaxOn_rule d P.report π
      obtain ⟨h₁, h₂⟩ := P.graph_mem_jointLaws hτ
      refine ⟨⟨⟨_, h₁⟩, h₂⟩, ((sum_rulePayoff_le_value d Q π hδ).trans
        (h.value_le π)).trans_eq ?_⟩
      rw [P.blackwellEquiv_report.value_eq d π, hopt]
      refine Finset.sum_congr rfl fun i _ => congrArg (fun r : ℝ => π i * r) ?_
      change rulePayoff d P.report τ i = ∫ p, u i p ∂(P.signalDist.map fun b => (b, τ b))
      have hm : Measurable fun b => (b, τ b) := measurable_id.prodMk hτ
      rw [integral_map hm.aemeasurable (hu i).aestronglyMeasurable]
      exact P.hasDensity_report.integral_law i (fun b => d.payoff (τ b) i)
    obtain ⟨⟨γ, hγ⟩, hpay⟩ := exists_statewise _ m hc hmix havg
    have : StandardBorelSpace A := standardBorelSpace_of_compactSpace
    let μ := (γ : Measure (FinDist Ω × A))
    have : IsMarkovKernel μ.condKernel := Measure.instIsMarkovKernelCondKernel μ
    let R : Experiment Ω A :=
      { law i := (P.report.law i).bind μ.condKernel
        isProbabilityMeasure_law i :=
          inferInstanceAs (IsProbabilityMeasure (μ.condKernel ∘ₘ P.report.law i)) }
    have hR : P ⪰ᴮ R :=
      P.blackwellEquiv_report.1.trans ⟨μ.condKernel, inferInstance, fun i => rfl⟩
    obtain ⟨κ, hκ, heq⟩ := hR
    refine ⟨κ, hκ, fun i => (hpay i).trans_eq ?_⟩
    rw [← heq i]
    change (∫ p, u i p ∂μ) = ∫ a, d.payoff a i ∂(P.report.law i).bind μ.condKernel
    have hm : Measurable fun p : FinDist Ω × A => ENNReal.ofReal (Fintype.card Ω * p.1 i) :=
      (((FinDist.measurable_apply i).const_mul _).comp measurable_fst).ennreal_ofReal
    rw [P.bind_condKernel_eq (γ := μ) hγ i, integral_map measurable_snd.aemeasurable
      (d.continuous_payoff i).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have hp : 0 ≤ (Fintype.card Ω : ℝ) * p.1 i := mul_nonneg (Nat.cast_nonneg _) (p.1.nonneg i)
    simp only [u, smul_eq_mul, ENNReal.toReal_ofReal hp]
  · intro h π _
    obtain ⟨δ, hδ, hopt⟩ := exists_isMaxOn_rule d Q π
    obtain ⟨κ, hκ, hpay⟩ := h δ hδ
    let R : Experiment Ω A :=
      { law i := (P.law i).bind κ
        isProbabilityMeasure_law i := inferInstanceAs (IsProbabilityMeasure (κ ∘ₘ P.law i)) }
    rw [hopt]
    exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpay i) (π.nonneg i)).trans
      ((sum_rulePayoff_le_value d R π measurable_id).trans
        (BlackwellGE.value_le ⟨κ, hκ, fun _ => rfl⟩ d π))

end MathEconLib.Information
