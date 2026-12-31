/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Comparison
public import EveryPrior.ForMathlib.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Randomised actions conditional on the posterior

Joint laws of the posterior and an action have a fixed first marginal. The set of such laws
is compact, contains the graphs of measurable rules and admits mixtures. Disintegration
implements each joint law by a kernel on the posterior.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace MathEconLib.Probability
open scoped ENNReal

namespace MathEconLib.Information.Experiment

variable {Ω X A : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace X] (P : Experiment Ω X)

/-- The state likelihood under the posterior experiment is the rescaled posterior. -/
lemma hasDensity_report :
    P.report.HasDensity P.signalDist fun (b : FinDist Ω) i => Fintype.card Ω * b i where
  measurable i := (FinDist.measurable_apply i).const_mul _
  nonneg b i := mul_nonneg (Nat.cast_nonneg _) (b.nonneg i)
  law_eq i := P.law_map_posterior i

/-- Joint laws of the posterior and the action, under the uniform prior. -/
def jointLaws (A : Type*) [MeasurableSpace A] :
    Set (ProbabilityMeasure (FinDist Ω × A)) :=
  {γ | (γ : Measure (FinDist Ω × A)).map Prod.fst = P.signalDist}

/-- A fixed first marginal is a closed constraint in the weak topology. -/
lemma isCompact_jointLaws (A : Type*) [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
    [MeasurableSpace A] [BorelSpace A] : IsCompact (P.jointLaws A) := by
  let X := P.jointLaws A
  let mP : ProbabilityMeasure (FinDist Ω) := ⟨P.signalDist, inferInstance⟩
  have hXcl : IsClosed X := by
    have : X = (fun γ : ProbabilityMeasure (FinDist Ω × A) =>
        γ.map Prod.fst) ⁻¹' {mP} := by
      ext γ
      simp only [X, jointLaws, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [this]
    exact isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_fst)
  exact hXcl.isCompact

variable [MeasurableSpace A]

/-- A measurable decision rule gives a joint law concentrated on its graph. -/
lemma graph_mem_jointLaws {δ : FinDist Ω → A} (hδ : Measurable δ) :
    IsProbabilityMeasure (P.signalDist.map fun b => (b, δ b)) ∧
    (P.signalDist.map fun b => (b, δ b)).map Prod.fst = P.signalDist := by
  have hm : Measurable fun b => (b, δ b) := measurable_id.prodMk hδ
  refine ⟨⟨by rw [Measure.map_apply hm .univ, Set.preimage_univ, measure_univ]⟩, ?_⟩
  rw [Measure.map_map measurable_fst hm]
  exact Measure.map_id

/-- Constant decisions witness nonemptiness. -/
lemma jointLaws_nonempty (A : Type*) [MeasurableSpace A]
    [Nonempty A] : (P.jointLaws A).Nonempty := by
  obtain ⟨h₁, h₂⟩ := P.graph_mem_jointLaws (δ := fun _ => Classical.arbitrary A) measurable_const
  exact ⟨⟨_, h₁⟩, h₂⟩

/-- Mixtures preserve the posterior marginal. -/
lemma exists_jointLaw_mixture [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
    [BorelSpace A]
    {γ₁ γ₂ : ProbabilityMeasure (FinDist Ω × A)}
    (h₁ : (γ₁ : Measure (FinDist Ω × A)).map Prod.fst = P.signalDist)
    (h₂ : (γ₂ : Measure (FinDist Ω × A)).map Prod.fst = P.signalDist)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ γ ∈ P.jointLaws A, ∀ f : FinDist Ω × A → ℝ, Continuous f →
      ∫ p, f p ∂(γ : Measure (FinDist Ω × A)) =
        (1 - t) * ∫ p, f p ∂(γ₁ : Measure (FinDist Ω × A)) +
          t * ∫ p, f p ∂(γ₂ : Measure (FinDist Ω × A)) := by
  obtain ⟨γ, hγ⟩ := ProbabilityMeasure.exists_mixture γ₁ γ₂ h0 h1
  have hmem : γ ∈ P.jointLaws A := by
    change (γ : Measure (FinDist Ω × A)).map Prod.fst = P.signalDist
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    have hφ : ∀ κ : ProbabilityMeasure (FinDist Ω × A),
        ∫ b, φ b ∂(κ : Measure (FinDist Ω × A)).map Prod.fst
          = ∫ p : FinDist Ω × A, φ p.1 ∂(κ : Measure (FinDist Ω × A)) := fun κ =>
      integral_map measurable_fst.aemeasurable φ.continuous.aestronglyMeasurable
    have h₁' := hφ γ₁
    have h₂' := hφ γ₂
    rw [show (γ₁ : Measure (FinDist Ω × A)).map Prod.fst = P.signalDist from h₁] at h₁'
    rw [show (γ₂ : Measure (FinDist Ω × A)).map Prod.fst = P.signalDist from h₂] at h₂'
    rw [hφ, hγ (fun p : FinDist Ω × A => φ p.1) (φ.continuous.comp continuous_fst), ← h₁', ← h₂']
    ring
  exact ⟨γ, hmem, hγ⟩

/-- Conditional on the state, reweight the joint law by the corresponding likelihood
before projecting to actions. -/
lemma bind_condKernel_eq {γ : Measure (FinDist Ω × A)} [IsProbabilityMeasure γ]
    (hγ : γ.map Prod.fst = P.signalDist) (i : Ω) [StandardBorelSpace A] [Nonempty A] :
    (P.report.law i).bind γ.condKernel =
      (γ.withDensity fun p => ENNReal.ofReal (Fintype.card Ω * p.1 i)).map Prod.snd := by
  have hdis : γ.fst ⊗ₘ γ.condKernel = γ := γ.disintegrate γ.condKernel
  rw [Measure.fst, hγ] at hdis
  change ((P.law i).map P.posterior).bind γ.condKernel = _
  rw [P.law_map_posterior]
  let g : FinDist Ω → ℝ≥0∞ := fun b => ENNReal.ofReal (Fintype.card Ω * b i)
  have hgm : Measurable g := ((FinDist.measurable_apply i).const_mul _).ennreal_ofReal
  ext E hE
  have hpre : MeasurableSet (Prod.snd ⁻¹' E : Set (FinDist Ω × A)) := measurable_snd hE
  have hκ : Measurable fun b => γ.condKernel b E := Kernel.measurable_coe _ hE
  change ((P.signalDist.withDensity g).bind γ.condKernel) E =
    ((γ.withDensity fun p => g p.1).map Prod.snd) E
  rw [Measure.bind_apply hE (Kernel.aemeasurable _), Measure.map_apply measurable_snd hE,
    withDensity_apply _ hpre, ← lintegral_indicator hpre]
  conv_rhs => rw [← hdis]
  have hg1 : Measurable fun p : FinDist Ω × A => g p.1 := hgm.comp measurable_fst
  rw [Measure.lintegral_compProd (hg1.indicator hpre),
    lintegral_withDensity_eq_lintegral_mul _ hgm hκ]
  refine lintegral_congr fun b => ?_
  have : ∀ a, (Prod.snd ⁻¹' E : Set (FinDist Ω × A)).indicator (fun p => g p.1) (b, a)
      = E.indicator (fun _ => g b) a := fun a => by
    by_cases ha : a ∈ E <;> simp [ha]
  simp only [this]
  rw [lintegral_indicator hE, setLIntegral_const]
  rfl

end MathEconLib.Information.Experiment
