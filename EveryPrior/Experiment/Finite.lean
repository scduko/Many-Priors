/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Constructions

/-!
# The posterior vectors of a finite experiment

## Main definitions

* `Experiment.beliefs Q`: the vectors `b` that occur with positive probability under `Q`. If each
  signal of the finite experiment `Q` is possible in some state, these are the vectors `b(x)`
  (`Experiment.beliefs_eq_range`).

## Main statements

* `Experiment.integral_signalDist_eq_sum`: integrate over the distinct posterior vectors.
* `Experiment.posterior_ofMatrix`: Bayes's rule for a matrix experiment.
-/

@[expose] public section

open MeasureTheory MathEconLib.Probability
open scoped ENNReal

namespace MathEconLib.Information

variable {Ω X : Type*} [Fintype Ω] [MeasurableSpace X]

/-! ### The vectors of a finite experiment -/

namespace Experiment

variable [Nonempty Ω]

/-- The vectors `b` that occur with positive probability. -/
def beliefs (Q : Experiment Ω X) : Set (FinDist Ω) := {β | Q.signalDist {β} ≠ 0}

variable (Q : Experiment Ω X)

private lemma signalDist_apply {s : Set (FinDist Ω)} (hs : MeasurableSet s) :
    Q.signalDist s = (Fintype.card Ω : ℝ≥0∞)⁻¹ * Q.sumLaw (Q.posterior ⁻¹' s) := by
  rw [signalDist, _root_.smul_apply, Measure.map_apply Q.measurable_posterior hs, smul_eq_mul]

omit [Nonempty Ω] in
/-- A signal that is possible in some state has positive mass under `∑ j, Q_j`. -/
lemma sumLaw_singleton_ne_zero {x : X} {i : Ω} (h : Q.law i {x} ≠ 0) : Q.sumLaw {x} ≠ 0 :=
  fun h0 => h (Q.law_absolutelyContinuous_sumLaw i h0)

variable [Finite X]

omit [Finite X] in
/-- Every vector in `Q.beliefs` is the posterior after some signal. -/
lemma beliefs_subset_range : Q.beliefs ⊆ Set.range Q.posterior := by
  intro β hβ
  by_contra hno
  refine hβ ?_
  rw [Q.signalDist_apply (measurableSet_singleton β)]
  have : Q.posterior ⁻¹' {β} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => hno ⟨x, hx⟩
  rw [this, measure_empty, mul_zero]

/-- A finite experiment has finitely many vectors `b`. -/
lemma finite_beliefs : Q.beliefs.Finite := (Set.finite_range _).subset Q.beliefs_subset_range

omit [Finite X] in
/-- If each signal is possible in some state, then `beliefs` is the set of the vectors `b(x)`. -/
theorem beliefs_eq_range (h : ∀ x, ∃ i, Q.law i {x} ≠ 0) : Q.beliefs = Set.range Q.posterior := by
  refine Q.beliefs_subset_range.antisymm ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨i, hi⟩ := h x
  change Q.signalDist {Q.posterior x} ≠ 0
  rw [Q.signalDist_apply (measurableSet_singleton _)]
  refine mul_ne_zero (by simp) fun h0 => Q.sumLaw_singleton_ne_zero hi (measure_mono_null ?_ h0)
  simp

/-- A finite experiment assigns full probability to its posterior atoms. -/
lemma signalDist_compl_beliefs : Q.signalDist Q.beliefsᶜ = 0 := by
  have h1 : Q.beliefsᶜ ⊆ (Set.range Q.posterior)ᶜ ∪ (Set.range Q.posterior \ Q.beliefs) := by
    intro β hβ
    by_cases h : β ∈ Set.range Q.posterior
    exacts [.inr ⟨h, hβ⟩, .inl h]
  refine measure_mono_null h1 (measure_union_null ?_ ?_)
  · rw [Q.signalDist_apply (Set.finite_range _).measurableSet.compl]
    have : Q.posterior ⁻¹' (Set.range Q.posterior)ᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hx ⟨x, rfl⟩
    rw [this, measure_empty, mul_zero]
  · refine (measure_null_iff_singleton
      ((Set.finite_range Q.posterior).subset Set.sdiff_subset).countable).2 fun β hβ => ?_
    exact not_not.1 hβ.2

/-- Expectations under a finite experiment. -/
lemma integral_signalDist_eq_sum (f : (Ω → ℝ) → ℝ) :
    ∫ β : FinDist Ω, f β ∂Q.signalDist
      = ∑ β ∈ Q.finite_beliefs.toFinset, (Q.signalDist {β}).toReal * f β := by
  have h1 : Q.signalDist = Q.signalDist.restrict (Q.finite_beliefs.toFinset : Set (FinDist Ω)) := by
    refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
    rw [Set.Finite.coe_toFinset]
    exact mem_ae_iff.2 Q.signalDist_compl_beliefs
  conv_lhs => rw [h1]
  have h2 : (Q.finite_beliefs.toFinset : Set (FinDist Ω))
      = ⋃ β ∈ Q.finite_beliefs.toFinset, {β} := by ext; simp
  rw [h2, integral_biUnion_finset _ (fun β _ => measurableSet_singleton β)
    (fun β _ γ _ h => Set.disjoint_singleton.2 h) fun β _ => integrableOn_singleton (by simp)]
  exact Finset.sum_congr rfl fun β _ => integral_singleton _ _

omit [Finite X] in
/-- If each signal is possible in every state, then all vectors `b` are interior. -/
lemma fullSupport_of_mem_beliefs [MeasurableSingletonClass X] (h : ∀ x i, Q.law i {x} ≠ 0)
    {β : FinDist Ω} (hβ : β ∈ Q.beliefs) : FullSupport β := by
  obtain ⟨x, rfl⟩ := Q.beliefs_subset_range hβ
  intro i
  by_contra hno
  refine h x i ?_
  rw [Q.hasDensity_posterior.law_eq i, withDensity_apply _ (measurableSet_singleton x)]
  rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
    ENNReal.ofReal_of_nonpos (not_lt.1 hno), smul_zero]

end Experiment

section OfMatrix

variable {G : Type*} [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G] {q : G → Ω → ℝ}

omit [Fintype Ω] in
/-- The probability of a signal in a finite experiment. -/
lemma Experiment.law_ofMatrix_singleton (h0 : ∀ x i, 0 ≤ q x i)
    (h1 : ∀ i, ∑ x, q x i = 1) (x : G) (i : Ω) :
    (ofMatrix q h0 h1).law i {x} = ENNReal.ofReal (q x i) := by
  change ((Measure.count (α := G)).withDensity fun x => ENNReal.ofReal (q x i)) {x} = _
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
    Measure.count_singleton, mul_one]

/-- The posterior in a finite experiment by Bayes's rule. -/
lemma Experiment.posterior_ofMatrix [Nonempty Ω] (h0 : ∀ x i, 0 ≤ q x i)
    (h1 : ∀ i, ∑ x, q x i = 1) (x : G) {i₀ : Ω}
    (hx : (ofMatrix q h0 h1).law i₀ {x} ≠ 0) (i : Ω) :
    (ofMatrix q h0 h1).posterior x i = q x i / ∑ j, q x j := by
  set Q := ofMatrix q h0 h1
  have hg : Q.HasDensity (Measure.count (α := G)) q :=
    hasDensity_ofDensity (fun i => measurable_of_countable _) h0 _
  have hnu : Q.sumLaw {x} ≠ 0 := Q.sumLaw_singleton_ne_zero hx
  have key : ∀ {p : G → Prop}, (∀ᵐ y ∂Q.sumLaw, p y) → p x := fun {p} hp => by
    by_contra hno
    exact hnu (measure_mono_null (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hno) hp)
  rw [key Q.posterior_eq_likelihood i, key hg.likelihood_eq i]

end OfMatrix

end MathEconLib.Information
