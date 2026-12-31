/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.EqualValues.Transfer

/-!
# An experiment that reveals the state

If `Q` reveals the state, then a ranking in a single problem with a different optimal action in each
known state is enough for Blackwell's: every experiment `P` that is at least as valuable as `Q` in
this problem at every prior also reveals the state. So the condition in Theorem 2(iii) that each
signal of `Q` is possible in every state cannot be dropped.

## Main statements

* `value_le_revealing`: no experiment is more valuable than one that reveals the state.
* `blackwellGE_revealing_of_rankGE`: the claim above.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  the paragraphs after Theorem 2.
-/

@[expose] public section

open TopologicalSpace MathEconLib.Probability

namespace MathEconLib.Information

variable {Ω X A : Type*} [Fintype Ω] [MeasurableSpace X]
  [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A]

variable [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Nonempty Ω]

omit [Nonempty Ω] in
/-- No experiment is more valuable. -/
lemma value_le_revealing (d : DecisionProblem Ω A) [d.Continuous] (P : Experiment Ω X)
    (π : FinDist Ω) :
    value d P π ≤ value d (Experiment.revealing Ω) π := by
  have hP := P.hasDensity_likelihood
  rw [Experiment.value_revealing, value_eq_integral _ hP]
  have h1 : ∑ i, π i * d.bestPayoff i
      = ∫ x, ∑ i, π i * P.likelihood x i * d.bestPayoff i ∂P.sumLaw := by
    rw [MeasureTheory.integral_finsetSum _ fun i _ =>
      ((hP.integrable i).const_mul (π i)).mul_const _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul, hP.integral_eq_one,
      mul_one]
  rw [h1]
  refine MeasureTheory.integral_mono (integrable_maxScore _ hP π)
    (MeasureTheory.integrable_finsetSum _ fun i _ =>
      ((hP.integrable i).const_mul (π i)).mul_const _) fun x => ?_
  have h2 := d.loss_nonneg (y := fun i => π i * P.likelihood x i)
    fun i => mul_nonneg (π.2.1 i) (hP.nonneg x i)
  simp only [d.maxScore_eq_sub_loss]
  linarith

/-- If `P` is at least as valuable as the experiment that reveals the state, in one problem with a
different optimal action in each known state and at every prior, then `P` reveals the state too. -/
theorem blackwellGE_revealing_of_rankGE [StandardBorelSpace X] {d : DecisionProblem Ω A}
    [d.Continuous] {P : Experiment Ω X} (hd : d.UniqueOptimal)
    (hinj : ∀ i j, d.SameCell i j → i = j) (h : P ⪰[d] Experiment.revealing Ω) :
    P ⪰ᴮ Experiment.revealing Ω :=
  (SameValue.blackwellEquiv hd hinj fun π hπ =>
    le_antisymm (value_le_revealing d P π) (h π hπ)).1

end MathEconLib.Information
