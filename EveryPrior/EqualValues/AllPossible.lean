/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.EqualValues.Transfer

/-!
# Every signal is possible in every state

Suppose the state laws of `P` are mutually absolutely continuous and two states have no optimal
action in common. Then the posterior lies in `U_d` almost surely in every state. If each known
state also has a unique optimal payoff vector, values at all priors determine `P` up to Blackwell
equivalence, even in a binary decision.

## Main statements

* `settleProb_eq_zero`: the probability of a posterior outside `U_d` is zero.
* `SameValue.blackwellEquiv_of_absolutelyContinuous`: identification under `UniqueOptimal`.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  the paragraphs after Theorem 1.
-/

@[expose] public section

open MeasureTheory TopologicalSpace MathEconLib.Probability

namespace MathEconLib.Information

variable {Ω X Y A B : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A]
  [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B]
  [BorelSpace B] [Nonempty B]
  {d : DecisionProblem Ω A} [d.Continuous] {P : Experiment Ω X} {Q : Experiment Ω Y}

omit [StandardBorelSpace X] in
/-- In state `i`, almost every signal leaves state `i` possible. -/
private lemma Experiment.law_posterior_eq_zero (P : Experiment Ω X) (i : Ω) :
    P.law i {x | P.posterior x i = 0} = 0 := by
  have hD := P.hasDensity_posterior
  have hm : MeasurableSet {x | P.posterior x i = 0} := hD.measurable i (measurableSet_singleton 0)
  rw [hD.law_eq i, withDensity_apply _ hm]
  refine (setLIntegral_congr_fun hm fun x (hx : P.posterior x i = 0) => ?_).trans lintegral_zero
  simp only [hx, ENNReal.ofReal_zero]

omit [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
  [Nonempty A] [d.Continuous] in
omit [StandardBorelSpace X] in
/-- Under mutual absolute continuity, any two states with no common optimum remain possible
almost surely. Thus the posterior lies in `U_d` almost surely, even with ties. -/
theorem settleProb_eq_zero (hP : ∀ i j, P.law i ≪ P.law j) {i₀ j₀ : Ω}
    (hij : ¬ d.SameCell i₀ j₀) (i : Ω) : settleProb d P i = 0 := by
  have h : P.law i (P.posterior ⁻¹' d.undecidedBeliefsᶜ) = 0 := by
    refine measure_mono_null (t := {x | P.posterior x i₀ = 0} ∪ {x | P.posterior x j₀ = 0})
      (fun x hx => ?_) (measure_union_null (hP i i₀ (P.law_posterior_eq_zero i₀))
        (hP i j₀ (P.law_posterior_eq_zero j₀)))
    by_contra hne
    rw [Set.mem_union, not_or] at hne
    exact hx ⟨i₀, j₀, lt_of_le_of_ne ((P.posterior x).2.1 i₀) (Ne.symm hne.1),
      lt_of_le_of_ne ((P.posterior x).2.1 j₀) (Ne.symm hne.2), hij⟩
  rw [settleProb, Experiment.outProb, h, ENNReal.toReal_zero]

/-- **The main case of Theorem 1.** Suppose that there is a unique optimal action in `d` for each
known state, not always the same, and that every signal of `P` is possible in every state. Then
value in `d` at every prior determines the experiment up to equivalence. -/
theorem SameValue.blackwellEquiv_of_absolutelyContinuous (hd : d.UniqueOptimal) {i₀ j₀ : Ω}
    (hij : ¬ d.SameCell i₀ j₀) (hP : ∀ i j, P.law i ≪ P.law j) (h : P ∼[d] Q) : P ∼ᴮ Q :=
  h.blackwellEquiv_of_settleProb hd fun i _ _ hi _ =>
    absurd hi (settleProb_eq_zero hP hij i).not_gt

end MathEconLib.Information
