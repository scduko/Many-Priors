/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Probability measures on a compact space

## Main statements

* `MeasureTheory.ProbabilityMeasure.continuous_integral_of_compactSpace`: the expectation of a
  continuous function is continuous in the measure.
* `MeasureTheory.ProbabilityMeasure.exists_mixture`: two probability measures have mixtures.
-/

public section

namespace MeasureTheory.ProbabilityMeasure

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K]

/-- The expectation of a continuous function is continuous in the measure. -/
lemma continuous_integral_of_compactSpace {f : K → ℝ} (hf : Continuous f) :
    Continuous fun μ : ProbabilityMeasure K => ∫ x, f x ∂(μ : Measure K) :=
  continuous_integral_boundedContinuousFunction (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

/-- The mixture of two probability measures. -/
lemma exists_mixture (μ ν : ProbabilityMeasure K) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ κ : ProbabilityMeasure K, ∀ f : K → ℝ, Continuous f →
      ∫ x, f x ∂(κ : Measure K)
        = (1 - t) * ∫ x, f x ∂(μ : Measure K) + t * ∫ x, f x ∂(ν : Measure K) := by
  have hint : ∀ (κ : ProbabilityMeasure K) (f : K → ℝ), Continuous f →
      Integrable f (κ : Measure K) := fun κ f hf =>
    (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable _
  refine ⟨⟨ENNReal.ofReal (1 - t) • (μ : Measure K) + ENNReal.ofReal t • (ν : Measure K), ⟨?_⟩⟩,
    fun f hf => ?_⟩
  · simp only [_root_.add_apply, _root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 h1) h0]; simp
  · change ∫ x, f x ∂(ENNReal.ofReal (1 - t) • (μ : Measure K)
      + ENNReal.ofReal t • (ν : Measure K)) = _
    rw [integral_add_measure ((hint μ f hf).smul_measure (by simp))
      ((hint ν f hf).smul_measure (by simp)), integral_smul_measure, integral_smul_measure]
    simp [ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.2 h1)]

end MeasureTheory.ProbabilityMeasure
