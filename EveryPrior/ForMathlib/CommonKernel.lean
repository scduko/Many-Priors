/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# A common kernel for a sequence of pairs of measures

## Main statements

* `ProbabilityTheory.Kernel.exists_common_kernel`: let `p j` and `q j` be probability measures on
  compact spaces. If for each `k` there is a Markov kernel that maps `p j` to `q j` for all `j ≤ k`,
  then there is one Markov kernel that maps `p j` to `q j` for all `j`.

## Implementation notes

The proof takes a limit of the joint distributions of the two signals and disintegrates it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction ENNReal

namespace ProbabilityTheory.Kernel

variable {X Y : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]

omit [TopologicalSpace X] [BorelSpace X] in
/-- The expectation of `g` after applying a kernel to `p` is an integral with respect to the joint
distribution under a dominating measure. -/
private lemma integral_bind_eq_integral_compProd {μ p : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure p] (hp : p ≪ μ) (κ : Kernel X Y) [IsMarkovKernel κ] (g : Y →ᵇ ℝ) :
    ∫ y, g y ∂p.bind κ = ∫ z, (p.rnDeriv μ z.1).toReal * g z.2 ∂(μ ⊗ₘ κ) := by
  have hg : ∀ m : Measure (X × Y), IsProbabilityMeasure m →
      Integrable (fun z => g z.2) m :=
    fun m _ => Integrable.of_bound
      (g.continuous.measurable.comp measurable_snd).aestronglyMeasurable ‖g‖
      (Eventually.of_forall fun z => g.norm_coe_le_norm _)
  have h1 : ∫ y, g y ∂p.bind κ = ∫ x, ∫ y, g y ∂κ x ∂p := by
    rw [← Measure.snd_compProd p κ, Measure.snd,
      integral_map measurable_snd.aemeasurable g.continuous.measurable.aestronglyMeasurable]
    exact Measure.integral_compProd (hg _ inferInstance)
  have h2 : Integrable (fun z : X × Y => (p.rnDeriv μ z.1).toReal * g z.2) (μ ⊗ₘ κ) := by
    refine Integrable.mul_bdd (c := ‖g‖) ?_
      (g.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => g.norm_coe_le_norm _)
    have h3 : Integrable (fun x => (p.rnDeriv μ x).toReal) ((μ ⊗ₘ κ).map Prod.fst) := by
      have : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
      rw [this]; exact Measure.integrable_toReal_rnDeriv
    exact h3.comp_measurable measurable_fst
  rw [h1, Measure.integral_compProd h2, ← integral_rnDeriv_smul hp]
  simp only [integral_const_mul, smul_eq_mul]

omit [TopologicalSpace X] [BorelSpace X] in
/-- Replacing the function of the first coordinate changes an integral little. -/
private lemma abs_integral_mul_sub_le {μ : Measure X} {ρ : Measure (X × Y)}
    (hρ : ρ.map Prod.fst = μ)
    {f h : X → ℝ} (hf : Integrable f μ) (hh : Integrable h μ) (g : Y →ᵇ ℝ) :
    |∫ z, f z.1 * g z.2 ∂ρ - ∫ z, h z.1 * g z.2 ∂ρ| ≤ ‖g‖ * ∫ x, ‖f x - h x‖ ∂μ := by
  have h0 : ∀ r : X → ℝ, Integrable r μ → Integrable (fun z : X × Y => r z.1) ρ := fun r hr => by
    rw [← hρ] at hr; exact hr.comp_measurable measurable_fst
  have h1 : ∀ r : X → ℝ, Integrable r μ → Integrable (fun z : X × Y => r z.1 * g z.2) ρ :=
    fun r hr => (h0 r hr).mul_bdd (c := ‖g‖)
      (g.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => g.norm_coe_le_norm _)
  rw [← integral_sub (h1 f hf) (h1 h hh)]
  have h2 : ∫ x, ‖f x - h x‖ ∂μ = ∫ z, ‖f z.1 - h z.1‖ ∂ρ := by
    have h3 : AEStronglyMeasurable (fun x => ‖f x - h x‖) (ρ.map Prod.fst) := by
      rw [hρ]; exact (hf.sub hh).norm.aestronglyMeasurable
    rw [← integral_map measurable_fst.aemeasurable h3, hρ]
  have h4 : Integrable (fun z : X × Y => ‖g‖ * ‖f z.1 - h z.1‖) ρ :=
    (h0 (fun x => ‖f x - h x‖) (hf.sub hh).norm).const_mul _
  rw [h2, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((h1 f hf).sub (h1 h hh)).norm h4 fun z => ?_)
  change ‖f z.1 * g z.2 - h z.1 * g z.2‖ ≤ _
  rw [← sub_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) (norm_nonneg _)

variable [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [SecondCountableTopology X]
  [StandardBorelSpace X] [TopologicalSpace.MetrizableSpace Y] [CompactSpace Y]
  [SecondCountableTopology Y] [StandardBorelSpace Y]

omit [StandardBorelSpace X] in
/-- If for each `k` there is a Markov kernel that maps `p j` to `q j` for all `j ≤ k`, then there
is one Markov kernel that maps `p j` to `q j` for all `j`. -/
theorem exists_common_kernel (p : ℕ → Measure X) (q : ℕ → Measure Y)
    [∀ j, IsProbabilityMeasure (p j)] [∀ j, IsProbabilityMeasure (q j)]
    (h : ∀ k, ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ ∀ j ≤ k, (p j).bind κ = q j) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ ∀ j, (p j).bind κ = q j := by
  choose κ hκ hκq using h
  have : Nonempty Y := nonempty_of_isProbabilityMeasure (q 0)
  -- a measure that dominates each `p j`
  let μ : Measure X := Measure.sum fun j : ℕ => ((2 : ℝ≥0∞) ^ (-1 - (j : ℤ))) • p j
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.sum_apply _ MeasurableSet.univ, _root_.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    exact ENNReal.tsum_two_zpow_neg_add_one⟩
  have hac : ∀ j, p j ≪ μ := fun j => by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.sum_apply _ hs, tsum_eq_zero_iff] at h0
    have h1 := h0 j
    rw [_root_.smul_apply, smul_eq_mul, mul_eq_zero] at h1
    exact h1.resolve_left (ENNReal.zpow_pos (by norm_num) (by norm_num) _).ne'
  -- the limit of the joint distributions
  let Ξ : ℕ → ProbabilityMeasure (X × Y) := fun k => ⟨μ ⊗ₘ κ k, inferInstance⟩
  obtain ⟨ρ, -, hρ⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map Ξ) (by simp)
  have hlim : Tendsto Ξ (hyperfilter ℕ) (𝓝 ρ) := hρ
  have hint := fun f : (X × Y) →ᵇ ℝ =>
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) f
  have hfst : (ρ : Measure (X × Y)).map Prod.fst = μ := by
    have : IsProbabilityMeasure ((ρ : Measure (X × Y)).map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map measurable_fst.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    refine tendsto_nhds_unique (hint (f.compContinuous ⟨Prod.fst, continuous_fst⟩)) ?_
    refine tendsto_const_nhds.congr fun k => ?_
    have h1 : (μ ⊗ₘ κ k).map Prod.fst = μ := Measure.fst_compProd μ (κ k)
    conv_lhs => rw [← h1]
    exact integral_map measurable_fst.aemeasurable
      f.continuous.measurable.aestronglyMeasurable
  refine ⟨(ρ : Measure (X × Y)).condKernel, inferInstance, fun j => ?_⟩
  have hdis : μ ⊗ₘ (ρ : Measure (X × Y)).condKernel = (ρ : Measure (X × Y)) := by
    conv_rhs => rw [← (ρ : Measure (X × Y)).disintegrate (ρ : Measure (X × Y)).condKernel]
    rw [Measure.fst, hfst]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_bind_eq_integral_compProd (hac j), hdis]
  refine eq_of_abs_sub_le_all fun ε hε => ?_
  -- approximate the density by a continuous function
  have hfi : Integrable (fun x => ((p j).rnDeriv μ x).toReal) μ := Measure.integrable_toReal_rnDeriv
  obtain ⟨f, hf, hfint⟩ := hfi.exists_boundedContinuous_integral_sub_le
    (ε := ε / (2 * (‖g‖ + 1))) (by positivity)
  have hbound : ‖g‖ * ∫ x, ‖((p j).rnDeriv μ x).toReal - f x‖ ∂μ ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left hf (norm_nonneg g)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg g]
  have h1 := (abs_integral_mul_sub_le hfst hfi hfint g).trans hbound
  have h2 : |∫ y, g y ∂q j - ∫ z, f z.1 * g z.2 ∂(ρ : Measure (X × Y))| ≤ ε / 2 := by
    have h3 := hint ((f.compContinuous ⟨Prod.fst, continuous_fst⟩) *
      (g.compContinuous ⟨Prod.snd, continuous_snd⟩))
    refine le_of_tendsto (tendsto_const_nhds.sub h3).abs ?_
    have h4 : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), j ≤ k := by
      exact Nat.hyperfilter_le_atTop (eventually_ge_atTop j)
    filter_upwards [h4] with k hk
    have h5 := (abs_integral_mul_sub_le (Measure.fst_compProd μ (κ k)) hfi hfint g).trans hbound
    rwa [← integral_bind_eq_integral_compProd (hac j), hκq k j hk] at h5
  calc |∫ z, ((p j).rnDeriv μ z.1).toReal * g z.2 ∂(ρ : Measure (X × Y)) - ∫ y, g y ∂q j|
      ≤ |∫ z, ((p j).rnDeriv μ z.1).toReal * g z.2 ∂(ρ : Measure (X × Y))
          - ∫ z, f z.1 * g z.2 ∂(ρ : Measure (X × Y))|
        + |∫ z, f z.1 * g z.2 ∂(ρ : Measure (X × Y)) - ∫ y, g y ∂q j| := abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 (by rwa [abs_sub_comm])
    _ = ε := by ring

end ProbabilityTheory.Kernel
