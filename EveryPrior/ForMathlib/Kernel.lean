/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Integrals of bounded functions against kernels

## Main statements

* `MeasureTheory.abs_integral_le_of_forall_abs_le`: the expectation of a function that is bounded by
  `C` in absolute value is bounded by `C`.
* `ProbabilityTheory.integral_bind_of_bounded`: the integral of a bounded function against
  `μ.bind κ` is an iterated integral.
* `ProbabilityTheory.bind_comap_map`: relabeling the source of a kernel by a measurable injection.
-/

public section

open MeasureTheory Filter

variable {X X' Y : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]

/-- The expectation of a function that is bounded by `C` is bounded by `C`. -/
lemma MeasureTheory.abs_integral_le_of_forall_abs_le {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  have h1 := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (Eventually.of_forall h)
  rwa [probReal_univ, mul_one] at h1

namespace ProbabilityTheory

/-- The expectation of a bounded function after a kernel. -/
lemma integral_bind_of_bounded (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Y)
    [IsMarkovKernel κ] {f : Y → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    ∫ y, f y ∂μ.bind κ = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  rw [← Measure.snd_compProd μ κ, Measure.snd,
    integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  exact Measure.integral_compProd (Integrable.of_bound
    (hf.comp measurable_snd).aestronglyMeasurable C (Eventually.of_forall fun z => hC _))

/-- A kernel can be moved along a measurable map with a measurable left inverse. -/
lemma bind_comap_map (μ : Measure X) {e : X → X'} (he : Measurable e) {e' : X' → X}
    (he' : Measurable e') (hinv : Function.LeftInverse e' e) (κ : Kernel X Y) :
    (μ.map e).bind (κ.comap e' he') = μ.bind κ := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map ((κ.comap e' he').measurable_coe hs) he]
  simp only [Kernel.comap_apply, hinv _]

end ProbabilityTheory
