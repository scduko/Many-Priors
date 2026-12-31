/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.PosteriorRules
public import EveryPrior.ForMathlib.Minimax
public import EveryPrior.ForMathlib.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Blackwell's theorem

Blackwell's theorem for finitely many states, standard Borel signal spaces and compact metrizable
action spaces. The paper cites this result.

## Main statements

* `blackwellGE_iff`: `P ⪰ᴮ Q` if and only if `P` is at least as valuable as `Q` in every decision
  problem at every prior.
* `blackwellGE_iff_forall_value_le`: a single full-support prior is enough.
* `blackwellGE_of_forall_le`: it is enough to compare values at the uniform prior, in problems whose
  set of actions carries the posteriors of `Q`.
* `blackwellGE_of_forall_card_le`: problems with at most `m` actions are enough if `Q` has at most
  `m` distinct posteriors. Theorem 2(iii) uses this form.

## Implementation notes

The proof applies the minimax lemma to the compact set of joint distributions of the posterior of
`P` and an action.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section 2.
* David Blackwell (1951), *Comparison of Experiments*, Proceedings of the Second Berkeley Symposium
  on Mathematical Statistics and Probability, 93–102.
* David Blackwell (1953), *Equivalent Comparisons of Experiments*, Annals of Mathematical Statistics
  **24**(2), 265–272. [DOI: 10.1214/aoms/1177729032](https://doi.org/10.1214/aoms/1177729032).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace MathEconLib.Probability
open scoped ENNReal

namespace MathEconLib.Information

universe u v

variable {Ω : Type u} {X Y : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace X] [MeasurableSpace Y]

private lemma uniform_mul_card (b : FinDist Ω) :
    (fun i => (FinDist.uniform : FinDist Ω) i * (Fintype.card Ω * b i)) = b := by
  ext i
  rw [FinDist.uniform_apply]
  have : (Fintype.card Ω : ℝ) ≠ 0 := by simp
  field_simp

/-- At the uniform prior the value is the expected value of `h_d` at the posterior. -/
lemma value_uniform {A : Type*} [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    (d : DecisionProblem Ω A) [d.Continuous] (P : Experiment Ω X) :
    value d P FinDist.uniform = ∫ b : FinDist Ω, d.maxScore b ∂P.signalDist := by
  rw [value_eq_signalDist, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  change Fintype.card Ω * d.maxScore (fun i => (FinDist.uniform : FinDist Ω) i * b i) = d.maxScore b
  rw [← d.maxScore_smul (Nat.cast_nonneg _)]
  congr 1; ext i
  have : (Fintype.card Ω : ℝ) ≠ 0 := by simp
  rw [Pi.smul_apply, smul_eq_mul, FinDist.uniform_apply]; field_simp

omit [Nonempty Ω] in
private lemma isFiniteMeasure_withDensity_belief {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsFiniteMeasure μ] {b : Z → FinDist Ω} (hb : Measurable b) (i : Ω) :
    IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (Fintype.card Ω * b x i)) := by
  refine isFiniteMeasure_withDensity_ofReal ?_
  refine ((integrable_const (Fintype.card Ω : ℝ)).mono' ?_ ?_).hasFiniteIntegral
  · exact (((FinDist.measurable_apply i).comp hb).const_mul _).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    have h0 : 0 ≤ (Fintype.card Ω : ℝ) * b x i := mul_nonneg (Nat.cast_nonneg _) ((b x).2.1 i)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((b x).pmf_le_one i)

section General

variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [StandardBorelSpace X] [StandardBorelSpace Y] {P : Experiment Ω X} {Q : Experiment Ω Y}

omit [StandardBorelSpace X] [StandardBorelSpace Y] in
/-- If `P` is at least as valuable as `Q` at the uniform prior in every problem with action space
`A`, then there is a joint distribution of the posterior of `P` and an action under which the
action carries the same information as under `Q`. -/
private theorem exists_coupling {c : A → FinDist Ω} (hc : Continuous c) (ν : Measure A)
    [IsProbabilityMeasure ν] (hν : ν.map c = Q.signalDist)
    (h : ∀ d : DecisionProblem Ω A, d.Continuous →
      value d Q FinDist.uniform ≤ value d P FinDist.uniform) :
    ∃ γ : Measure (FinDist Ω × A), IsProbabilityMeasure γ ∧ γ.map Prod.fst = P.signalDist ∧
      ∀ (i : Ω) (φ : A → ℝ), Continuous φ →
        ∫ p, p.1 i * φ p.2 ∂γ = ∫ a, c a i * φ a ∂ν := by
  let X := P.jointLaws A
  have : CompactSpace X := isCompact_iff_compactSpace.1 (P.isCompact_jointLaws A)
  have : Nonempty X := (P.jointLaws_nonempty A).to_subtype
  have hcont1 : ∀ f : A → Ω → ℝ, (∀ i, Continuous fun a => f a i) →
      Continuous fun p : FinDist Ω × A => ∑ i, p.1 i * f p.2 i := fun f hf =>
    continuous_finsetSum _ fun i _ =>
      ((FinDist.continuous_apply i).comp continuous_fst).mul ((hf i).comp continuous_snd)
  have hcont2 : ∀ f : A → Ω → ℝ, (∀ i, Continuous fun a => f a i) →
      Continuous fun a : A => ∑ i, c a i * f a i := fun f hf =>
    continuous_finsetSum _ fun i _ => ((FinDist.continuous_apply i).comp hc).mul (hf i)
  have hint1 : ∀ (f : A → Ω → ℝ), (∀ i, Continuous fun a => f a i) → ∀ γ : X,
      Integrable (fun p : FinDist Ω × A => ∑ i, p.1 i * f p.2 i)
        (γ.1 : Measure (FinDist Ω × A)) := fun f hf γ =>
    (hcont1 f hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint2 : ∀ (f : A → Ω → ℝ), (∀ i, Continuous fun a => f a i) →
      Integrable (fun a : A => ∑ i, c a i * f a i) ν := fun f hf =>
    (hcont2 f hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  let F : (A → Ω → ℝ) → X → ℝ := fun f γ =>
    ∫ a, ∑ i, c a i * f a i ∂ν - ∫ p, ∑ i, p.1 i * f p.2 i ∂(γ.1 : Measure (FinDist Ω × A))
  let Y : Set (X → ℝ) := {G | ∃ f : A → Ω → ℝ, (∀ i, Continuous fun a => f a i) ∧ G = F f}
  have hFlin : ∀ (f f' : A → Ω → ℝ), (∀ i, Continuous fun a => f a i) →
      (∀ i, Continuous fun a => f' a i) → ∀ (s t : ℝ) (γ : X),
      F (fun a i => s * f a i + t * f' a i) γ = s * F f γ + t * F f' γ := by
    intro f f' hf hf' s t γ
    simp only [F]
    have e1 : ∀ a, ∑ i, c a i * (s * f a i + t * f' a i)
        = s * ∑ i, c a i * f a i + t * ∑ i, c a i * f' a i := fun a => by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∀ p : FinDist Ω × A, ∑ i, p.1 i * (s * f p.2 i + t * f' p.2 i)
        = s * ∑ i, p.1 i * f p.2 i + t * ∑ i, p.1 i * f' p.2 i := fun p => by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e1, e2]
    rw [integral_add ((hint2 f hf).const_mul s) ((hint2 f' hf').const_mul t),
      integral_add ((hint1 f hf γ).const_mul s) ((hint1 f' hf' γ).const_mul t)]
    simp only [integral_const_mul]
    ring
  have hYconv : Convex ℝ Y := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨f', hf', rfl⟩ s t _ _ _
    refine ⟨fun a i => s * f a i + t * f' a i, fun i => ((hf i).const_mul s).add
      ((hf' i).const_mul t), funext fun γ => ?_⟩
    rw [hFlin f f' hf hf']; rfl
  have hYcont : ∀ G ∈ Y, Continuous G := by
    rintro _ ⟨f, hf, rfl⟩
    exact continuous_const.sub
      ((ProbabilityMeasure.continuous_integral_of_compactSpace (hcont1 f hf)).comp
        continuous_subtype_val)
  have hYmix : ∀ γ₁ γ₂ : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ γ, ∀ G ∈ Y, G γ = (1 - t) * G γ₁ + t * G γ₂ := by
    rintro ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ t h0 h1
    obtain ⟨γ, hmem, hγ⟩ := P.exists_jointLaw_mixture h₁ h₂ h0 h1
    refine ⟨⟨γ, hmem⟩, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    simp only [F]
    rw [hγ _ (hcont1 f hf)]
    ring
  -- no payoff function separates
  have hnone : ¬ ∃ G ∈ Y, ∀ γ, 0 < G γ := by
    rintro ⟨_, ⟨f, hf, rfl⟩, hpos⟩
    set d : DecisionProblem Ω A := ⟨f⟩ with hd
    have : d.Continuous := ⟨hf⟩
    obtain ⟨δ, hδ', hopt⟩ := exists_optimal_rule d P.hasDensity_report FinDist.uniform
    obtain ⟨h1, h2⟩ := P.graph_mem_jointLaws hδ'
    have h3 := hpos ⟨⟨_, h1⟩, h2⟩
    have h4 : ∫ p : FinDist Ω × A, ∑ i, p.1 i * f p.2 i ∂(P.signalDist.map fun b => (b, δ b))
        = ∫ b : FinDist Ω, d.maxScore b ∂P.signalDist := by
      have hm : Measurable fun b => (b, δ b) := measurable_id.prodMk hδ'
      rw [integral_map hm.aemeasurable (hcont1 f hf).aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hopt] with b hb
      have hb' : d.score (fun i => (FinDist.uniform : FinDist Ω) i * (Fintype.card Ω * b i)) (δ b)
          = d.maxScore fun i => (FinDist.uniform : FinDist Ω) i * (Fintype.card Ω * b i) := hb
      rwa [uniform_mul_card] at hb'
    have h5 : ∫ a, ∑ i, c a i * f a i ∂ν ≤ ∫ b : FinDist Ω, d.maxScore b ∂Q.signalDist := by
      have hhc : Continuous fun b : FinDist Ω => d.maxScore b :=
        d.continuous_maxScore.comp continuous_subtype_val
      rw [← hν, integral_map hc.aemeasurable hhc.aestronglyMeasurable]
      refine integral_mono (hint2 f hf) ?_ fun a => d.score_le_maxScore (c a) a
      exact (hhc.comp hc).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h6 := h d inferInstance
    rw [value_uniform, value_uniform] at h6
    have h7 : 0 < ∫ a, ∑ i, c a i * f a i ∂ν
        - ∫ p : FinDist Ω × A, ∑ i, p.1 i * f p.2 i ∂(P.signalDist.map fun b => (b, δ b)) := h3
    rw [h4] at h7
    linarith
  -- hence some joint distribution has the required moments
  have hex : ∃ γ : X, ∀ f : A → Ω → ℝ, (∀ i, Continuous fun a => f a i) → F f γ ≤ 0 := by
    by_contra! hcon
    refine hnone (exists_forall_pos_of_forall_exists_pos hYconv hYcont hYmix fun γ => ?_)
    obtain ⟨f, hf, hpos⟩ := hcon γ
    exact ⟨_, ⟨f, hf, rfl⟩, hpos⟩
  obtain ⟨γ, hγ⟩ := hex
  refine ⟨γ.1, inferInstance, γ.2, fun i φ hφ => ?_⟩
  classical
  have key : ∀ t : ℝ, t * ∫ a, c a i * φ a ∂ν
      ≤ t * ∫ p, p.1 i * φ p.2 ∂(γ.1 : Measure (FinDist Ω × A)) := by
    intro t
    have h1 := hγ (fun a j => if j = i then t * φ a else 0) fun j => by
      by_cases hj : j = i <;> simp only [hj, ite_true, ite_false] <;> fun_prop
    simp only [F, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    simp only [mul_left_comm _ t, integral_const_mul] at h1
    linarith
  have h1 := key 1
  have h2 := key (-1)
  linarith

/-- **Blackwell's theorem**, sharp form: comparisons at the uniform prior, in problems whose action
space carries the posteriors of `Q`, are enough for `P ⪰ᴮ Q`. -/
theorem blackwellGE_of_forall_le {c : A → FinDist Ω} (hc : Continuous c) (ν : Measure A)
    [IsProbabilityMeasure ν] (hν : ν.map c = Q.signalDist)
    (h : ∀ d : DecisionProblem Ω A, d.Continuous →
      value d Q FinDist.uniform ≤ value d P FinDist.uniform) :
    P ⪰ᴮ Q := by
  have : StandardBorelSpace A := standardBorelSpace_of_compactSpace
  obtain ⟨γ, hγp, hγ1, hγ2⟩ := exists_coupling hc ν hν h
  refine P.blackwellEquiv_report.1.trans (BlackwellGE.trans ?_ Q.blackwellEquiv_report.2)
  have : IsMarkovKernel γ.condKernel := Measure.instIsMarkovKernelCondKernel γ
  have hG : IsMarkovKernel (γ.condKernel.map c) := Kernel.IsMarkovKernel.map _ hc.measurable
  refine ⟨γ.condKernel.map c, hG, fun i => ?_⟩
  change (Q.law i).map Q.posterior = ((P.law i).map P.posterior).bind (γ.condKernel.map c)
  rw [Q.law_map_posterior, P.law_map_posterior]
  set g : FinDist Ω → ℝ≥0∞ := fun b => ENNReal.ofReal (Fintype.card Ω * b i) with hg
  have hgm : Measurable g := ((FinDist.measurable_apply i).const_mul _).ennreal_ofReal
  have hgA : Measurable fun a => g (c a) := hgm.comp hc.measurable
  -- both sides are images of measures on `A`
  have hm : ν.withDensity (fun a => g (c a))
      = (γ.withDensity fun p => g p.1).map Prod.snd := by
    have := isFiniteMeasure_withDensity_belief ν hc.measurable i
    have := isFiniteMeasure_withDensity_belief γ measurable_fst i
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    have hn : ∀ b : FinDist Ω, (g b).toReal = Fintype.card Ω * b i := fun b =>
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (b.2.1 i))
    have hg1 : Measurable fun p : FinDist Ω × A => g p.1 := hgm.comp measurable_fst
    rw [integral_map measurable_snd.aemeasurable φ.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hgA
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hg1
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, hn, mul_assoc, integral_const_mul]
    rw [hγ2 i φ φ.continuous]
  have hL : Q.signalDist.withDensity g = (ν.withDensity fun a => g (c a)).map c := by
    ext E hE
    rw [Measure.map_apply hc.measurable hE, withDensity_apply _ hE,
      withDensity_apply _ (hc.measurable hE), ← hν, setLIntegral_map hE hgm hc.measurable]
  have hR : (P.signalDist.withDensity g).bind (γ.condKernel.map c)
      = ((γ.withDensity fun p => g p.1).map Prod.snd).map c := by
    ext E hE
    have hE' : MeasurableSet (c ⁻¹' E) := hc.measurable hE
    have haction := P.bind_condKernel_eq hγ1 i
    change ((P.law i).map P.posterior).bind γ.condKernel =
      (γ.withDensity fun p => g p.1).map Prod.snd at haction
    rw [P.law_map_posterior] at haction
    rw [← haction, Measure.map_apply hc.measurable hE,
      Measure.bind_apply hE (Kernel.aemeasurable _), Measure.bind_apply hE' (Kernel.aemeasurable _)]
    simp only [Kernel.map_apply' _ hc.measurable _ hE, hg]
  rw [hL, hR, hm]

end General

/-- **Blackwell's theorem.** `Q` is a garbling of `P` if and only if `P` is at least as valuable as
`Q` in every decision problem at every prior. -/
theorem blackwellGE_iff [StandardBorelSpace X] [StandardBorelSpace Y] {P : Experiment Ω X}
    {Q : Experiment Ω Y} : P ⪰ᴮ Q ↔ ∀ d : CompactDecisionProblem.{u, u} Ω, P ⪰[d.problem] Q := by
  refine ⟨fun h d => h.rankGE d.problem, fun h => ?_⟩
  refine blackwellGE_of_forall_le (A := FinDist Ω) (c := id) continuous_id Q.signalDist
    Measure.map_id fun d _ => h d.toCompact _ fun i => ?_
  exact fullSupport_uniform i

omit [Nonempty Ω] in
/-- Changing the prior has the same effect as changing the stakes in each state. -/
private lemma value_mul_payoff {A : Type*} [MeasurableSpace A] (d : DecisionProblem Ω A)
    (P : Experiment Ω X) {π₀ : FinDist Ω} (hπ₀ : FullSupport π₀) (π : FinDist Ω) :
    value ⟨fun a i => π i / π₀ i * d.payoff a i⟩ P π₀ = value d P π := by
  simp only [value, rulePayoff, integral_const_mul]
  congr! 3 with δ i
  rw [← mul_assoc, mul_div_cancel₀ _ (hπ₀ i).ne']

/-- **Blackwell's theorem** at a fixed prior `π₀`, as in Section 2: `Q` is a garbling of `P` if and
only if `P` is at least as valuable as `Q` at `π₀` in every decision problem. -/
theorem blackwellGE_iff_forall_value_le [StandardBorelSpace X] [StandardBorelSpace Y]
    {P : Experiment Ω X} {Q : Experiment Ω Y} {π₀ : FinDist Ω} (hπ₀ : FullSupport π₀) :
    P ⪰ᴮ Q ↔ ∀ d : CompactDecisionProblem.{u, u} Ω,
      value d.problem Q π₀ ≤ value d.problem P π₀ := by
  refine ⟨fun h d => h.value_le d.problem π₀, fun h => blackwellGE_iff.2 fun d π _ => ?_⟩
  let d' : DecisionProblem Ω d.Action := ⟨fun a i => π i / π₀ i * d.problem.payoff a i⟩
  have : d'.Continuous := ⟨fun i => (d.problem.continuous_payoff i).const_mul _⟩
  have h1 : value d' Q π₀ ≤ value d' P π₀ := h d'.toCompact
  rwa [value_mul_payoff _ Q hπ₀, value_mul_payoff _ P hπ₀] at h1

/-- If the posterior of `Q` has at most `m` values, then the ranking in all problems with at most
`m` actions implies `P ⪰ᴮ Q`. -/
theorem blackwellGE_of_forall_card_le [StandardBorelSpace X] [StandardBorelSpace Y]
    {P : Experiment Ω X} {Q : Experiment Ω Y} (B : Finset (FinDist Ω)) (hB : Q.signalDist (↑B)ᶜ = 0)
    (h : ∀ d : CompactDecisionProblem.{u, u} Ω, ENat.card d.Action ≤ B.card → P ⪰[d.problem] Q) :
    P ⪰ᴮ Q := by
  have hne : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hB
  have : Nonempty B := hne.to_subtype
  have hBm : MeasurableSet (B : Set (FinDist Ω)) := B.measurableSet
  let ν : Measure B := Q.signalDist.comap Subtype.val
  have hmap : ν.map Subtype.val = Q.signalDist := by
    have h1 : ν.map Subtype.val = Q.signalDist.restrict B := map_comap_subtype_coe hBm _
    refine h1.trans (Measure.restrict_eq_self_of_ae_mem ?_)
    rw [ae_iff]; exact hB
  have : IsProbabilityMeasure ν := ⟨by
    have h2 := congrArg (fun m => m Set.univ) hmap
    simp only [Measure.map_apply measurable_subtype_coe .univ, Set.preimage_univ,
      measure_univ] at h2
    exact h2⟩
  refine blackwellGE_of_forall_le (A := B) (c := Subtype.val) continuous_subtype_val _ hmap
    fun d _ => h d.toCompact (by simp) _ fun i => ?_
  exact fullSupport_uniform i

end MathEconLib.Information
