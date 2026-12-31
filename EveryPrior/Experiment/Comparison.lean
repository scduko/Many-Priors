/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Garbling
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Value and ranking at boundary priors

An inequality on full-support priors extends first to positive weights by homogeneity
and then to all nonnegative weights by continuity. Equality follows in both directions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace Filter Topology MathEconLib.Probability

namespace MathEconLib.Information

section Ranking

variable {Ω : Type*} [Fintype Ω] {A X Y : Type*} [TopologicalSpace A] [CompactSpace A]
  [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A] [MeasurableSpace X]
  [MeasurableSpace Y]

/-- The weights `y ⊙ b` are nonnegative. -/
lemma mul_belief_nonneg {y : Ω → ℝ} (hy : ∀ i, 0 ≤ y i) (b : FinDist Ω) :
    (fun i => y i * b i) ∈ Set.Ici 0 := fun i => mul_nonneg (hy i) (b.nonneg i)

/-- The weights `y ⊙ b` are continuous in the belief `b`. -/
lemma continuous_mul_belief (y : Ω → ℝ) : Continuous fun b : FinDist Ω => fun i => y i * b i :=
  continuous_pi fun i => continuous_const.mul (FinDist.continuous_apply i)

/-- A continuous function of the weights `y ⊙ b` is integrable. -/
lemma integrable_comp_mul_belief {f : (Ω → ℝ) → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    {y : Ω → ℝ} (hy : ∀ i, 0 ≤ y i) (μ : Measure (FinDist Ω)) [IsFiniteMeasure μ] :
    Integrable (fun b : FinDist Ω => f fun i => y i * b i) μ :=
  (hf.comp_continuous (continuous_mul_belief y)
    (mul_belief_nonneg hy)).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] in
/-- Expected loss as a function of arbitrary state weights, integrated over a fixed finite law. -/
lemma continuous_integral_loss (d : DecisionProblem Ω A) [d.Continuous]
    (μ : Measure (FinDist Ω)) [IsFiniteMeasure μ] :
    Continuous fun z : Ω → ℝ => ∫ b, d.loss (fun i => z i * b i) ∂μ := by
  have := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun (z : Ω → ℝ) (b : FinDist Ω) => d.loss fun i => z i * b i)
    (d.continuous_loss.comp (continuous_pi fun i =>
      ((continuous_apply i).comp continuous_fst).mul
        ((FinDist.continuous_apply i).comp continuous_snd))) isCompact_univ
  simpa using this

omit [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] in
/-- Adding a small positive weight to each state lets us take limits at boundary priors. -/
lemma tendsto_integral_loss_add (d : DecisionProblem Ω A) [d.Continuous] (y : Ω → ℝ)
    (μ : Measure (FinDist Ω)) [IsFiniteMeasure μ] :
    Tendsto (fun t : ℝ => ∫ b, d.loss (fun i => (y i + t) * b i) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ b, d.loss (fun i => y i * b i) ∂μ)) := by
  have hc := continuous_integral_loss d μ
  have h1 : Continuous fun t : ℝ => fun i => y i + t := by fun_prop
  have := (hc.comp h1).tendsto 0
  simp only [Function.comp_def, add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

variable [Nonempty Ω] {P : Experiment Ω X} {Q : Experiment Ω Y}

/-- Value is continuous on the whole simplex, including its boundary. -/
theorem continuous_value (d : DecisionProblem Ω A) [d.Continuous] (P : Experiment Ω X) :
    Continuous (value d P) := by
  have heq : value d P = fun π => ∑ i, π i * d.bestPayoff i
      - Fintype.card Ω * ∫ b, d.loss (fun i => π i * b i) ∂P.signalDist :=
    funext (value_eq_sub_loss_signalDist d P)
  rw [heq]
  exact (continuous_finsetSum _ fun i _ =>
    (FinDist.continuous_apply i).mul continuous_const).sub
    (continuous_const.mul ((continuous_integral_loss d P.signalDist).comp continuous_subtype_val))

/-- A ranking of values is a ranking of the expected rescaled losses. -/
lemma RankGE.integral_loss_le {d : DecisionProblem Ω A} [d.Continuous] (h : P ⪰[d] Q) {y : Ω → ℝ}
    (hy : ∀ i, 0 < y i) :
    ∫ b, d.loss (fun i => y i * b i) ∂P.signalDist
      ≤ ∫ b, d.loss (fun i => y i * b i) ∂Q.signalDist := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  set t := ∑ i, y i with ht
  have ht0 : 0 < t := Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty
  let π : FinDist Ω := ⟨fun i => y i / t, fun i => div_nonneg (hy i).le ht0.le, by
    rw [← Finset.sum_div, ← ht, div_self ht0.ne']⟩
  have h1 := h π fun i => div_pos (hy i) ht0
  rw [value_eq_sub_loss_signalDist, value_eq_sub_loss_signalDist] at h1
  have h2 : ∫ b, d.loss (fun i => π i * b i) ∂P.signalDist
      ≤ ∫ b, d.loss (fun i => π i * b i) ∂Q.signalDist :=
    le_of_mul_le_mul_left (by linarith) hn
  have h3 : ∀ b : FinDist Ω, d.loss (fun i => y i * b i) = t * d.loss (fun i => π i * b i) := by
    intro b
    rw [← d.loss_smul ht0.le]
    congr 1; ext i
    change y i * b i = t * (y i / t * b i)
    field_simp
  simp only [h3, integral_const_mul]
  exact mul_le_mul_of_nonneg_left h2 ht0.le

/-- A ranking extends to nonnegative state weights, even when some states are impossible. -/
lemma RankGE.integral_loss_le_of_nonneg {d : DecisionProblem Ω A} [d.Continuous]
    (h : P ⪰[d] Q) {y : Ω → ℝ} (hy : ∀ i, 0 ≤ y i) :
    ∫ b, d.loss (fun i => y i * b i) ∂P.signalDist
      ≤ ∫ b, d.loss (fun i => y i * b i) ∂Q.signalDist := by
  refine le_of_tendsto_of_tendsto (tendsto_integral_loss_add d y P.signalDist)
    (tendsto_integral_loss_add d y Q.signalDist) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.integral_loss_le fun i => add_pos_of_nonneg_of_pos (hy i) ht

/-- The comparison defining a ranking holds at every prior, including the boundary. -/
lemma RankGE.value_le {d : DecisionProblem Ω A} [d.Continuous] (h : P ⪰[d] Q) (π : FinDist Ω) :
    value d Q π ≤ value d P π := by
  rw [value_eq_sub_loss_signalDist, value_eq_sub_loss_signalDist]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (h.integral_loss_le_of_nonneg (y := π) π.nonneg) (Nat.cast_nonneg _)) _

end Ranking

variable {Ω X Y A : Type*} [Fintype Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A]
  [Nonempty Ω] {d : DecisionProblem Ω A} [d.Continuous] {P : Experiment Ω X} {Q : Experiment Ω Y}

/-- Equal values at every full-support prior give equal expected losses for all nonnegative
weights. -/
lemma SameValue.integral_loss_eq (h : P ∼[d] Q) (y : Ω → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∫ b, d.loss (fun i => y i * b i) ∂P.signalDist
      = ∫ b, d.loss (fun i => y i * b i) ∂Q.signalDist := by
  obtain ⟨hp, hq⟩ := sameValue_iff_rankGE.mp h
  exact le_antisymm (hp.integral_loss_le_of_nonneg hy) (hq.integral_loss_le_of_nonneg hy)

/-- Values that agree at every full-support prior agree at every prior. -/
lemma SameValue.value_eq (h : P ∼[d] Q) (π : FinDist Ω) : value d P π = value d Q π := by
  obtain ⟨hp, hq⟩ := sameValue_iff_rankGE.mp h
  exact le_antisymm (hq.value_le π) (hp.value_le π)

end MathEconLib.Information
