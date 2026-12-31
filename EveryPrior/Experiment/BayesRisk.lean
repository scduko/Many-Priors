/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Garbling
public import MathEconLib.Probability.FinDist.Measure
public import Mathlib.Probability.Decision.Risk.Basic

/-!
# Experiments as kernels, and Bayes risk

Mathlib describes an experiment by a Markov kernel from parameters to data, and measures an
estimation problem with a nonnegative loss by its Bayes risk, the infimum of the average risk over
all *randomized* estimators. This file relates `Experiment` and `value` to these notions.

## Main definitions

* `Experiment.toKernel`: an experiment as a Markov kernel, if every set of states is measurable.

## Main statements

* `blackwellGE_iff_exists_comp_eq`: `Q` is a garbling of `P` if and only if its kernel is the
  composition of the kernel of `P` with a Markov kernel.
* `bayesRisk_toKernel`: if no payoff exceeds `C`, then the Bayes risk for the loss
  `C - u(a, i)` is `C - V_d(P, π)`. In particular, randomized decision rules do not raise value.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section 2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace MathEconLib.Probability

namespace MathEconLib.Information

variable {Ω A X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
  [DiscreteMeasurableSpace Ω]

/-- An experiment as a Markov kernel from states to signals. -/
noncomputable def Experiment.toKernel (P : Experiment Ω X) : Kernel Ω X where
  toFun := P.law
  measurable' := .of_discrete

/-- The kernel of an experiment at state `i` is the distribution `P_i`. -/
@[simp]
lemma Experiment.toKernel_apply (P : Experiment Ω X) (i : Ω) : P.toKernel i = P.law i := rfl

instance (P : Experiment Ω X) : IsMarkovKernel P.toKernel := ⟨P.isProbabilityMeasure_law⟩

/-- Garblings are compositions with a Markov kernel. -/
lemma blackwellGE_iff_exists_comp_eq {P : Experiment Ω X} {Q : Experiment Ω Y} :
    P ⪰ᴮ Q ↔ ∃ G : Kernel X Y, IsMarkovKernel G ∧ G ∘ₖ P.toKernel = Q.toKernel := by
  refine exists_congr fun G => and_congr_right fun _ => ?_
  simp only [Kernel.ext_iff, Kernel.comp_apply, Experiment.toKernel_apply, eq_comm]

private lemma lintegral_ofReal_const_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) {C : ℝ} (hC : ∀ a, f a ≤ C) :
    ∫⁻ a, ENNReal.ofReal (C - f a) ∂μ = ENNReal.ofReal (C - ∫ a, f a ∂μ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun a => C - f a) ((integrable_const C).sub hf)
    (.of_forall fun a => sub_nonneg.2 (hC a)), integral_sub (integrable_const C) hf]
  simp

variable [Fintype Ω] [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A] {d : DecisionProblem Ω A} [d.Continuous]

omit [MetrizableSpace A] [Nonempty A] in
/-- The average risk of a randomized decision rule `κ` for the loss `C - u(a, i)`. -/
private lemma avgRisk_toKernel {C : ℝ} (hC : ∀ a i, d.payoff a i ≤ C) (P : Experiment Ω X)
    (κ : Kernel X A) [IsMarkovKernel κ] (π : FinDist Ω) :
    avgRisk (fun i a => ENNReal.ofReal (C - d.payoff a i)) P.toKernel κ π.toMeasure
      = ENNReal.ofReal (C - ∑ i, π i * ∫ a, d.payoff a i ∂(P.law i).bind κ) := by
  obtain ⟨B, hB⟩ := d.exists_payoff_bound
  have : ∀ i, IsProbabilityMeasure ((P.law i).bind κ) := fun i =>
    inferInstanceAs (IsProbabilityMeasure (κ ∘ₘ P.law i))
  have hint : ∀ i, Integrable (fun a => d.payoff a i) ((P.law i).bind κ) := fun i =>
    .of_bound (d.continuous_payoff i).measurable.aestronglyMeasurable B (.of_forall fun a => hB a i)
  have h1 : ∀ i, ∫ a, d.payoff a i ∂(P.law i).bind κ ≤ C := fun i =>
    (integral_mono (hint i) (integrable_const C) fun a => hC a i).trans_eq (by simp)
  simp only [avgRisk, Kernel.comp_apply, P.toKernel_apply,
    lintegral_ofReal_const_sub (hint _) fun a => hC a _]
  rw [lintegral_ofReal_const_sub .of_finite h1, ← FinDist.expect_eq_integral]
  rfl

/-- **Bayes risk.** If no payoff exceeds `C`, then the Bayes risk in Mathlib's sense for the loss
`C - u(a, i)` is `C - V_d(P, π)`. The infimum in `bayesRisk` is over randomized decision rules. -/
theorem bayesRisk_toKernel {C : ℝ} (hC : ∀ a i, d.payoff a i ≤ C) (P : Experiment Ω X)
    (π : FinDist Ω) :
    bayesRisk (fun i a => ENNReal.ofReal (C - d.payoff a i)) P.toKernel π.toMeasure
      = ENNReal.ofReal (C - value d P π) := by
  refine le_antisymm ?_ (le_iInf₂ fun κ hκ => ?_)
  · obtain ⟨δ, hδ, h⟩ := exists_isMaxOn_rule d P π
    refine (bayesRisk_le_avgRisk _ _ (Kernel.deterministic δ hδ) _).trans_eq ?_
    rw [avgRisk_toKernel hC, h]
    congr 3 with i
    rw [Measure.deterministic_comp_eq_map, rulePayoff, integral_map hδ.aemeasurable
      (d.continuous_payoff i).measurable.aestronglyMeasurable]
  · -- a randomized rule is a deterministic one after a garbling
    let R : Experiment Ω A :=
      { law i := (P.law i).bind κ
        isProbabilityMeasure_law i := inferInstanceAs (IsProbabilityMeasure (κ ∘ₘ P.law i)) }
    rw [avgRisk_toKernel hC]
    refine ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ C)
    exact (sum_rulePayoff_le_value d R π measurable_id).trans
      (BlackwellGE.value_le ⟨κ, hκ, fun _ => rfl⟩ d π)

end MathEconLib.Information
