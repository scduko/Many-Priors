/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Total variation distance, probabilities of events and expectations

Mathlib's `MeasureTheory.tvDist` is a sum over partitions, and takes values in `[0, 2]` for
probability measures. These lemmas compare it with the differences of the probabilities of events
and of the expectations of bounded functions.

## Main statements

* `abs_real_sub_real_le_tvDist_div_two`: for probability measures,
  `|μ(E) - ν(E)| ≤ tvDist μ ν / 2`.
* `tvDist_le_two_mul`: if `|μ(E) - ν(E)| ≤ ε` for every event, then `tvDist μ ν ≤ 2 * ε`.
* `abs_integral_sub_integral_le_mul_tvDist`: if `|f| ≤ M`, then the expectations of `f` differ by at
  most `M * tvDist μ ν`.
-/

public section

open MeasureTheory Filter

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

/-- The total masses of two finite measures differ by at most their total variation distance. -/
private lemma abs_real_univ_sub_real_univ_le_tvDist [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    |μ.real Set.univ - ν.real Set.univ| ≤ tvDist μ ν := by
  have h1 := tvDist_triangle μ ν 0
  have h2 := tvDist_triangle ν μ 0
  rw [tvDist_comm ν μ] at h2
  rw [tvDist_zero_right, tvDist_zero_right] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The probabilities of an event differ by at most half the total variation distance. -/
lemma abs_real_sub_real_le_tvDist_div_two [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set X} (hE : MeasurableSet E) : |μ.real E - ν.real E| ≤ tvDist μ ν / 2 := by
  have h1 := abs_real_univ_sub_real_univ_le_tvDist (μ := μ.restrict E) (ν := ν.restrict E)
  have h2 := abs_real_univ_sub_real_univ_le_tvDist (μ := μ.restrict Eᶜ) (ν := ν.restrict Eᶜ)
  have h3 := tvDist_restrict_add_compl (μ := μ) (ν := ν) hE
  simp only [measureReal_restrict_apply_univ, probReal_compl_eq_one_sub hE] at h1 h2
  rw [show 1 - μ.real E - (1 - ν.real E) = -(μ.real E - ν.real E) by ring, abs_neg] at h2
  linarith

/-- If the probabilities of every event are within `ε`, then the total variation distance is at most
`2 * ε`. -/
lemma tvDist_le_two_mul [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ}
    (h : ∀ E, MeasurableSet E → |μ.real E - ν.real E| ≤ ε) : tvDist μ ν ≤ 2 * ε := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  rw [hs.tvDist_eq]
  have h1 := (abs_le.1 (h s hs.measurableSet)).1
  have h2 := (abs_le.1 (h sᶜ hs.measurableSet.compl)).2
  linarith

/-- Expectations of a function with values in `[0, M]` differ by at most `M * tvDist μ ν / 2`. -/
lemma abs_integral_sub_integral_le_of_nonneg [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {M : ℝ} (hM : 0 ≤ M) {f : X → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ M) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ M * (tvDist μ ν / 2) := by
  have hint (κ : Measure X) [IsProbabilityMeasure κ] : Integrable f κ :=
    Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)
  have hlc (κ : Measure X) [IsProbabilityMeasure κ] :
      ∫ x, f x ∂κ = ∫ t in Set.Ioc 0 M, κ.real {x | t ≤ f x} :=
    (hint κ).integral_eq_integral_Ioc_meas_le (Eventually.of_forall h0) (Eventually.of_forall h1)
  have hmeas (κ : Measure X) [IsProbabilityMeasure κ] :
      IntegrableOn (fun t => κ.real {x | t ≤ f x}) (Set.Ioc 0 M) := by
    have ha : Antitone fun t => κ.real {x | t ≤ f x} := fun s t hst =>
      measureReal_mono fun x (hx : t ≤ f x) => hst.trans hx
    exact Integrable.of_bound ha.measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [hlc μ, hlc ν, ← integral_sub (hmeas μ) (hmeas ν)]
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc 0 M)
    (C := tvDist μ ν / 2) (f := fun t => μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x}) (by simp)
    fun t _ => abs_real_sub_real_le_tvDist_div_two (measurableSet_le measurable_const hf)
  rw [Real.norm_eq_abs] at h2
  refine h2.trans_eq ?_
  rw [Real.volume_real_Ioc_of_le hM, sub_zero, mul_comm]

/-- Expectations of a function with values in `[-M, M]` differ by at most `M * tvDist μ ν`. -/
lemma abs_integral_sub_integral_le_mul_tvDist [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {M : ℝ} (hM : 0 ≤ M) {f : X → ℝ} (hf : Measurable f) (h : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ M * tvDist μ ν := by
  have h2 := abs_integral_sub_integral_le_of_nonneg (μ := μ) (ν := ν) (M := 2 * M)
    (f := fun x => f x + M) (by linarith) (hf.add_const M)
    (fun x => by linarith [neg_le_of_abs_le (h x)]) (fun x => by linarith [le_of_abs_le (h x)])
  have hint (κ : Measure X) [IsProbabilityMeasure κ] : Integrable f κ :=
    Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall h)
  rw [integral_add (hint μ) (integrable_const _), integral_add (hint ν) (integrable_const _)] at h2
  simp only [integral_const, probReal_univ, one_smul, add_sub_add_right_eq_sub] at h2
  linarith

end MeasureTheory
