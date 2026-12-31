/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.EqualValues.Transfer
public import EveryPrior.Experiment.CompactStates

/-!
# Equal values with a compact state space

The state space and the action space are compact metrizable spaces, payoffs are jointly continuous,
and the distributions of the signals vary continuously in total variation with the state.

## Main statements

* `blackwellEquiv_iff_forall_bayesValue_eq`: **Proposition S2 (Distinct optimal actions)**. If there
  is a unique optimal action for each known state, and no two states have the same one, then two
  experiments are equivalent if and only if they have the same value at every prior in a weakly
  dense set.

## Implementation notes

The proof embeds the signals in Cantor space and takes a limit along an ultrafilter. The paper uses
the unit interval and a subsequence. In both arguments the joint laws live on a compact space.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section S.2 and Proposition S2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace MathEconLib.Probability

namespace MathEconLib.Information

variable {Ω A X Y ι : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MetrizableSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] {d : DecisionProblem Ω A} [d.JointlyContinuous]
  {P : Experiment Ω X} [P.TVContinuous] {Q : Experiment Ω Y} [Q.TVContinuous]

omit [P.TVContinuous] [Q.TVContinuous] in
/-- If there is a unique optimal action for each known state and no two states have the same one,
then equal values imply that the experiments are equivalent for every finite set of states. -/
private lemma restrict_blackwellEquiv [Finite ι] [Nonempty ι] (hd : d.UniqueOptimal)
    (hinj : ∀ ω ω', d.SameCell ω ω' → ω = ω')
    (h : ∀ m : ProbabilityMeasure Ω, bayesValue d P m = bayesValue d Q m) {t : ι → Ω}
    (ht : Function.Injective t) : P.restrict t ∼ᴮ Q.restrict t := by
  have := Fintype.ofFinite ι
  refine SameValue.blackwellEquiv (d := d.restrict t) (fun i a ha a' ha' => ?_)
    (fun i j hij => ht (hinj _ _ hij)) fun π _ => ?_
  · have h1 := hd (t i) a ha a' ha'
    exact funext fun j => congrFun h1 (t j)
  · rw [value_restrict, value_restrict, h]

/-- **Proposition S2 (Distinct optimal actions).** Suppose that there is a unique optimal action for
each known state, and that no two states have the same one. Then `P` and `Q` are equivalent if and
only if they have the same value at every prior in a weakly dense set. -/
theorem blackwellEquiv_iff_forall_bayesValue_eq [Nonempty Ω] (hd : d.UniqueOptimal)
    (hinj : ∀ ω ω', d.SameCell ω ω' → ω = ω')
    {D : Set (ProbabilityMeasure Ω)} (hD : Dense D) :
    P ∼ᴮ Q ↔ ∀ m ∈ D, bayesValue d P m = bayesValue d Q m := by
  refine ⟨fun h m _ => le_antisymm (h.2.bayesValue_le d m) (h.1.bayesValue_le d m), fun h => ?_⟩
  have h1 : ∀ m : ProbabilityMeasure Ω, bayesValue d P m = bayesValue d Q m :=
    congrFun ((continuous_bayesValue d P).ext_on hD (continuous_bayesValue d Q) h)
  have key : ∀ S : Finset Ω, S.Nonempty →
      P.restrict (Subtype.val : S → Ω) ∼ᴮ Q.restrict (Subtype.val : S → Ω) := fun S hS => by
    have : Nonempty S := hS.to_subtype
    exact restrict_blackwellEquiv hd hinj h1 Subtype.val_injective
  exact ⟨blackwellGE_of_forall_finset fun S hS => (key S hS).1,
    blackwellGE_of_forall_finset fun S hS => (key S hS).2⟩

end MathEconLib.Information
