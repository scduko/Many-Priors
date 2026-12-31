/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.EqualValues.CompactStates

/-!
# Examples for a compact state space

## Main statements

* `squaredError_determines`: the state is in a compact interval and the decision maker
  estimates it with the smallest mean squared error. The minimum mean squared error as a function of
  the prior determines the experiment up to equivalence.
* `Discontinuous.restrict_blackwellEquiv`, `Discontinuous.value_eq`,
  `Discontinuous.not_blackwellGE`: without continuity of the signal distributions in the state,
  equal values on a dense set of priors are not enough. The states are `[0, 1]` and an isolated
  state `⋆`. For every finite set of states the two experiments are equivalent, so that they have
  the same value at every finitely supported prior in every decision problem, but the second is not
  a garbling of the first.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section S.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace MathEconLib.Probability
open scoped unitInterval

namespace MathEconLibExamples.Information

open MathEconLib.Information

/-! ### Squared error -/

section SquaredError

variable {a b : ℝ}

/-- Estimating a state in `[a, b]` under squared error. -/
def squaredError (a b : ℝ) : DecisionProblem (Set.Icc a b) (Set.Icc a b) where
  payoff x θ := -((x : ℝ) - θ) ^ 2

instance : (squaredError a b).JointlyContinuous := ⟨by unfold squaredError; fun_prop⟩

/-- The unique optimal action in state `θ` is `θ`. -/
lemma optimalIn_squaredError (θ : Set.Icc a b) : (squaredError a b).optimalIn θ = {θ} := by
  ext x
  change (∀ y : Set.Icc a b, -((y : ℝ) - θ) ^ 2 ≤ -((x : ℝ) - θ) ^ 2) ↔ x = θ
  constructor
  · intro h
    have h1 := h θ
    have h2 : ((x : ℝ) - θ) ^ 2 = 0 := le_antisymm (by simpa using h1) (sq_nonneg _)
    exact Subtype.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
  · rintro rfl y
    have := sq_nonneg ((y : ℝ) - x)
    simpa using this

/-- The minimum mean squared error as a function of the prior determines the experiment up to
equivalence. -/
theorem squaredError_determines [Nonempty (Set.Icc a b)] {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : Experiment (Set.Icc a b) X} [P.TVContinuous] {Q : Experiment (Set.Icc a b) Y}
    [Q.TVContinuous] {D : Set (ProbabilityMeasure (Set.Icc a b))} (hD : Dense D) :
    P ∼ᴮ Q ↔ ∀ m ∈ D, bayesValue (squaredError a b) P m = bayesValue (squaredError a b) Q m := by
  refine blackwellEquiv_iff_forall_bayesValue_eq (fun θ x hx y hy => ?_) (fun θ θ' => ?_) hD
  · rw [optimalIn_squaredError] at hx hy
    rw [show x = y from hx.trans hy.symm]
  · rintro ⟨x, hx, hx'⟩
    rw [optimalIn_squaredError] at hx hx'
    exact hx.symm.trans hx'

end SquaredError

/-! ### The continuity assumption -/

namespace Discontinuous

/-- The states are `[0, 1]` and an isolated state `⋆`. -/
abbrev State : Type := I ⊕ Unit

/-- In the first experiment, state `θ ∈ [0, 1]` produces the signal `θ`, and state `⋆` produces a
uniform draw. -/
noncomputable def P : Experiment State I where
  law := Sum.elim Measure.dirac fun _ => volume
  isProbabilityMeasure_law θ := by cases θ <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
    infer_instance

/-- The second experiment reveals the state. -/
noncomputable def Q : Experiment State State := .revealing State

/-- For every finite set of states, both experiments reveal the state almost surely, and so they are
equivalent. -/
theorem restrict_blackwellEquiv (S : Finset State) :
    P.restrict (Subtype.val : S → State) ∼ᴮ Q.restrict (Subtype.val : S → State) := by
  classical
  constructor
  · -- report `x` if it is a state in the set, and `⋆` otherwise
    let T : Set I := {x | Sum.inl x ∈ S}
    have hT : T.Finite :=
      S.finite_toSet.preimage (Sum.inl_injective.injOn (s := Sum.inl ⁻¹' (S : Set State)))
    let f : I → State := fun x => if x ∈ T then .inl x else .inr ()
    have hf : Measurable f :=
      Measurable.ite hT.measurableSet measurable_inl measurable_const
    refine BlackwellGE.of_map (f := f) hf fun ⟨θ, hθ⟩ => ?_
    rcases θ with x | u
    · change Measure.dirac (Sum.inl x) = (Measure.dirac x).map f
      rw [Measure.map_dirac' hf]
      have : f x = .inl x := ite_eq_left hθ
      rw [this]
    · change Measure.dirac (Sum.inr u) = (volume : Measure I).map f
      have h1 : f =ᵐ[volume] fun _ => Sum.inr () := by
        have h2 : ∀ᵐ x : I, x ∉ T :=
          measure_eq_zero_iff_ae_notMem.1 (hT.measure_zero _)
        filter_upwards [h2] with x hx using ite_eq_right hx
      rw [Measure.map_congr h1, Measure.map_const, measure_univ, one_smul]
  · -- draw uniformly if the state is `⋆`
    let G : Kernel State I :=
      { toFun := P.law
        measurable' := measurable_fun_sum Measure.measurable_dirac measurable_const }
    have hG : IsMarkovKernel G := ⟨fun θ => P.isProbabilityMeasure_law θ⟩
    refine ⟨G, hG, fun θ => ?_⟩
    change P.law θ = (Measure.dirac (θ : State)).bind G
    rw [Measure.dirac_bind G.measurable]
    rfl

/-- Hence the two experiments have the same value at every finitely supported prior, in every
decision problem. -/
theorem value_eq (S : Finset State) {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A] (d : DecisionProblem S A)
    [d.Continuous] (π : FinDist S) : value d (P.restrict (Subtype.val : S → State)) π
      = value d (Q.restrict (Subtype.val : S → State)) π :=
  (restrict_blackwellEquiv S).value_eq d π

/-- The second experiment is not a garbling of the first: a garbling that preserves every point in
`[0, 1]` cannot map a uniform draw to `⋆`. -/
theorem not_blackwellGE : ¬ P ⪰ᴮ Q := by
  rintro ⟨G, hG, h⟩
  have h1 : ∀ x : I, G x = Measure.dirac (Sum.inl x) := fun x => by
    have h2 := h (.inl x)
    change Measure.dirac (Sum.inl x) = (Measure.dirac x).bind G at h2
    rw [Measure.dirac_bind G.measurable] at h2
    exact h2.symm
  have h2 := h (.inr ())
  change Measure.dirac (Sum.inr ()) = (volume : Measure I).bind G at h2
  have hm : MeasurableSet (Set.range (Sum.inr : Unit → State)) := measurableSet_range_inr
  have h3 := congrArg (fun μ : Measure State => μ (Set.range Sum.inr)) h2
  change (Measure.dirac (Sum.inr ()) : Measure State) _ = _ at h3
  rw [Measure.bind_apply hm (Kernel.aemeasurable _), Measure.dirac_apply' _ hm] at h3
  have h4 : ∀ x : I, G x (Set.range Sum.inr) = 0 := fun x => by
    rw [h1, Measure.dirac_apply' _ hm]
    exact Set.indicator_of_notMem (by simp) _
  rw [lintegral_congr h4, lintegral_zero, Set.indicator_of_mem (Set.mem_range_self ())] at h3
  exact one_ne_zero h3

end Discontinuous

end MathEconLibExamples.Information
