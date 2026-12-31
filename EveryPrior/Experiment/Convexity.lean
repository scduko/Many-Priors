/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Value
public import Mathlib.Analysis.Convex.Topology

/-!
# Convexity in the prior

## Main definitions

* `rulePayoffForm` evaluates one fixed decision rule at state weights.
* `valueOnSimplex` is the value on the simplex, extended by zero outside it.

## Main statements

* `value_mixture_le`: value at a mixture is bounded by the corresponding mixture of values.
* `convexOn_valueOnSimplex`: the value is convex in the prior, as it is the maximum of the
  linear forms associated to decision rules.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Remark S1.
-/

@[expose] public section

open MeasureTheory TopologicalSpace MathEconLib.Probability

namespace MathEconLib.Information

variable {Ω A X : Type*} [Fintype Ω] [MeasurableSpace X]
  [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  (d : DecisionProblem Ω A) [d.Continuous]

/-- The expected payoff of a decision rule, as a linear function of the prior. -/
noncomputable def rulePayoffForm (P : Experiment Ω X) (δ : X → A) :
    (Ω → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, (∫ x, d.payoff (δ x) i ∂P.law i) • LinearMap.proj i

omit [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
  [Nonempty A] [d.Continuous] in
/-- Evaluation of the expected payoff as a linear form. -/
lemma rulePayoffForm_apply (P : Experiment Ω X) (δ : X → A) (y : Ω → ℝ) :
    rulePayoffForm d P δ y = ∑ i, y i * ∫ x, d.payoff (δ x) i ∂P.law i := by
  simp [rulePayoffForm, LinearMap.sum_apply, mul_comm]

-- FinDist still uses the deprecated stdSimplex.
set_option linter.deprecated false in
open Classical in
/-- Value as a function of the vector of probabilities, extended by zero off the simplex. -/
noncomputable def valueOnSimplex (P : Experiment Ω X) (y : Ω → ℝ) : ℝ :=
  if h : y ∈ stdSimplex ℝ Ω then value d P ⟨y, h⟩ else 0

set_option linter.deprecated false in
omit [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [BorelSpace A] [Nonempty A]
  [d.Continuous] in
/-- On priors the extension agrees with the decision value. -/
lemma valueOnSimplex_coe (P : Experiment Ω X) (π : FinDist Ω) :
    valueOnSimplex d P π = value d P π := by
  rw [valueOnSimplex, dite_eq_left (show (π : Ω → ℝ) ∈ stdSimplex ℝ Ω from π.2)]; rfl

set_option linter.deprecated false in
/-- Value is convex in the prior. -/
lemma convexOn_valueOnSimplex (P : Experiment Ω X) :
    ConvexOn ℝ (stdSimplex ℝ Ω) (valueOnSimplex d P) := by
  refine ⟨convex_stdSimplex ℝ Ω, fun y hy z hz a b ha hb hab => ?_⟩
  have hyz := convex_stdSimplex ℝ Ω hy hz ha hb hab
  obtain ⟨δ, hδ, hmax⟩ := exists_isMaxOn_rule d P ⟨_, hyz⟩
  have h1 : valueOnSimplex d P (a • y + b • z) = rulePayoffForm d P δ (a • y + b • z) := by
    rw [valueOnSimplex, dite_eq_left hyz, hmax, rulePayoffForm_apply]; rfl
  have h2 : ∀ w (hw : w ∈ stdSimplex ℝ Ω),
      rulePayoffForm d P δ w ≤ valueOnSimplex d P w := fun w hw => by
    rw [valueOnSimplex, dite_eq_left hw, rulePayoffForm_apply]
    exact sum_rulePayoff_le_value d P ⟨w, hw⟩ hδ
  rw [h1, map_add, map_smul, map_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h2 y hy) ha)
    (mul_le_mul_of_nonneg_left (h2 z hz) hb)

/-- Convexity of value, stated directly for the mixture of two priors. -/
theorem value_mixture_le (P : Experiment Ω X) (t : unitInterval) (π ρ : FinDist Ω) :
    value d P (FinDist.mixture t π ρ) ≤ (t : ℝ) * value d P π + (1 - (t : ℝ)) * value d P ρ := by
  rw [← valueOnSimplex_coe d P (FinDist.mixture t π ρ), ← valueOnSimplex_coe d P π,
    ← valueOnSimplex_coe d P ρ]
  exact (convexOn_valueOnSimplex d P).2 π.2 ρ.2 t.2.1 (sub_nonneg.2 t.2.2) (by ring)

end MathEconLib.Information
