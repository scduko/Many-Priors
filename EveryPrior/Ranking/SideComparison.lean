/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Ranking.TwoStates

/-!
# Comparing information about a division of the states

## Main definitions

* `Experiment.sideExperiment P α β` has two states. Its laws are the mixtures of the original
  laws under `α` and `β`, with signals still in the original signal space.

## Main statements

* `rankGE_iff_blackwellGE_sideExperiment` expresses the ranking in a problem with binary loss
  as the Blackwell comparison for every pair of within-side distributions. The garbling may
  depend on these distributions. Neither distribution has to have full support on its side.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section 4.1, following equation (8).
-/

@[expose] public section

open MeasureTheory TopologicalSpace MathEconLib.Probability
open scoped ENNReal

namespace MathEconLib.Information

open DecisionProblem

variable {Ω A X Y : Type*} [Fintype Ω] [MeasurableSpace X] [MeasurableSpace Y]

namespace Experiment

/-- Mix the laws within two groups of states. The state `true` uses `α`, and `false` uses `β`. -/
noncomputable def sideExperiment (P : Experiment Ω X) (α β : FinDist Ω) : Experiment Bool X where
  law k := ∑ i, ENNReal.ofReal ((bif k then α else β) i) • P.law i
  isProbabilityMeasure_law k := ⟨by
    let w := bif k then α else β
    have h1 : ∑ i, w i = 1 := w.2.2
    have h0 : ∀ i, 0 ≤ w i := w.2.1
    simp only [_root_.sum_apply, _root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
    change ∑ i, ENNReal.ofReal (w i) = 1
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i, h1, ENNReal.ofReal_one]⟩

/-- A density of the two mixtures is obtained by mixing the densities of the original laws. -/
lemma HasDensity.sideExperiment {P : Experiment Ω X} {μ : Measure X} {p : X → Ω → ℝ}
    (hp : P.HasDensity μ p) (α β : FinDist Ω) :
    (P.sideExperiment α β).HasDensity μ fun x k => ∑ i, (bif k then α else β) i * p x i where
  measurable k := Finset.measurable_sum _ fun i _ => (hp.measurable i).const_mul _
  nonneg x k := Finset.sum_nonneg fun i _ =>
    mul_nonneg ((bif k then α else β).2.1 i) (hp.nonneg x i)
  law_eq k := by
    let w := bif k then α else β
    have h0 : ∀ i, 0 ≤ w i := w.2.1
    change (∑ i, ENNReal.ofReal (w i) • P.law i : Measure X) =
      μ.withDensity fun x => ENNReal.ofReal (∑ i, w i * p x i)
    ext s hs
    rw [_root_.sum_apply, withDensity_apply _ hs]
    simp_rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (h0 i) (hp.nonneg _ i)]
    rw [lintegral_finsetSum _ fun i _ => ((hp.measurable i).const_mul (w i)).ennreal_ofReal]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [ENNReal.ofReal_mul (h0 i)]
    rw [_root_.smul_apply, smul_eq_mul, hp.law_eq, withDensity_apply _ hs,
      lintegral_const_mul _ (hp.measurable i).ennreal_ofReal]

end Experiment

variable [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A] {d : DecisionProblem Ω A} [d.Continuous]
  {P : Experiment Ω X} {Q : Experiment Ω Y}

/-- The loss comparison for nonnegative weights, using any two dominating measures. -/
lemma RankGE.integral_loss_le_of_hasDensity [Nonempty Ω] (h : P ⪰[d] Q)
    {μ : Measure X} {ν : Measure Y} {p : X → Ω → ℝ} {q : Y → Ω → ℝ}
    (hp : P.HasDensity μ p) (hq : Q.HasDensity ν q) {y : Ω → ℝ} (hy : ∀ i, 0 ≤ y i) :
    ∫ x, d.loss (fun i => y i * p x i) ∂μ ≤ ∫ x, d.loss (fun i => y i * q x i) ∂ν := by
  set t := ∑ i, y i with ht
  rcases (Finset.sum_nonneg fun i _ => hy i : 0 ≤ t).eq_or_lt with h0 | hpos
  · have hz : ∀ i, y i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy i).1 h0.symm i (Finset.mem_univ i)
    simp only [hz, zero_mul, show (fun _ : Ω => (0 : ℝ)) = 0 from rfl, d.loss_zero,
      integral_zero, le_refl]
  let π : FinDist Ω := ⟨fun i => y i / t, fun i => div_nonneg (hy i) hpos.le, by
    rw [← Finset.sum_div, ← ht, div_self hpos.ne']⟩
  have hv := h.value_le π
  rw [value_eq_sub_loss d hp, value_eq_sub_loss d hq, sub_le_sub_iff_left] at hv
  have he : ∀ b : Ω → ℝ, d.loss (fun i => y i * b i) = t * d.loss (fun i => π i * b i) := by
    intro b
    rw [← d.loss_smul hpos.le]
    congr 1
    ext i
    change y i * b i = t * (y i / t * b i)
    rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne']
  simp only [he, integral_const_mul]
  exact mul_le_mul_of_nonneg_left hv hpos.le

/-- The loss from guessing a Boolean state is the smaller of its two weights. -/
lemma DecisionProblem.loss_guess_bool (y : Bool → ℝ) :
    (guess Bool).loss y = min (y true) (y false) := by
  have hr : ∀ a, ∑ i, y i * (guess Bool).regret a i = y (!a) := by
    intro a
    simp only [regret, bestPayoff_guess]
    cases a <;> simp [guess]
  refine le_antisymm (le_min (((guess Bool).loss_le y false).trans_eq (hr false))
    (((guess Bool).loss_le y true).trans_eq (hr true))) ?_
  obtain ⟨a, ha⟩ := (guess Bool).exists_loss_eq y
  rw [ha, hr]
  cases a
  exacts [min_le_left _ _, min_le_right _ _]

variable [DecidableEq Ω] {S : Finset Ω} {c : Ω → ℝ}

omit [DecidableEq Ω] in
private lemma sum_side {T : Finset Ω} {α : FinDist Ω} {z : ℝ} {y : Ω → ℝ}
    (hα : ∀ i, i ∉ T → α i = 0) (he : ∀ i ∈ T, c i * y i = z * α i) (b : Ω → ℝ) :
    ∑ i ∈ T, c i * (y i * b i) = z * ∑ i, α i * b i := by
  classical
  rw [Finset.mul_sum, ← Finset.sum_add_sum_compl T,
    Finset.sum_eq_zero (s := Tᶜ) fun i hi => by rw [hα i (Finset.mem_compl.1 hi), zero_mul,
      mul_zero], add_zero]
  exact Finset.sum_congr rfl fun i hi => by rw [← mul_assoc, he i hi, mul_assoc]

omit [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A] [d.Continuous] in
private lemma integral_loss_side (hd : d.HasBinaryLoss S c) {α β : FinDist Ω}
    (hα : ∀ i, i ∉ S → α i = 0) (hβ : ∀ i, i ∉ Sᶜ → β i = 0)
    {y : Ω → ℝ} (hy : ∀ i, 0 ≤ y i) (z : Bool → ℝ)
    (he : ∀ i ∈ S, c i * y i = z true * α i) (hf : ∀ i ∈ Sᶜ, c i * y i = z false * β i)
    (P : Experiment Ω X) :
    ∫ x, d.loss (fun i => y i * P.likelihood x i) ∂P.sumLaw =
      ∫ x, (guess Bool).loss
        (fun k => z k * ∑ i, (bif k then α else β) i * P.likelihood x i) ∂P.sumLaw := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [hd _ fun i => mul_nonneg (hy i) (P.hasDensity_likelihood.nonneg x i),
    loss_guess_bool]
  exact congrArg₂ min (sum_side hα he (P.likelihood x)) (sum_side hβ hf (P.likelihood x))

omit [DecidableEq Ω] in
private lemma exists_side_weights {T : Finset Ω} (hT : T.Nonempty) {r : Ω → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ α : FinDist Ω, (∀ i, i ∉ T → α i = 0) ∧ ∀ i ∈ T, r i = (∑ j ∈ T, r j) * α i := by
  classical
  set t := ∑ j ∈ T, r j with ht
  have ht0 : 0 < t := Finset.sum_pos (fun i _ => hr i) hT
  refine ⟨⟨fun i => if i ∈ T then r i / t else 0, fun i => ?_, ?_⟩, ?_, ?_⟩
  · beta_reduce
    split_ifs
    exacts [div_nonneg (hr i).le ht0.le, le_rfl]
  · rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, ← ht, div_self ht0.ne']
  · intro i hi
    exact ite_eq_right hi
  · intro i hi
    change r i = t * (if i ∈ T then r i / t else 0)
    rw [ite_eq_left hi, mul_div_cancel₀ _ ht0.ne']

/-- A ranking in a problem with positive binary stakes is exactly the Blackwell comparison
of the side experiments for every pair of distributions supported on the respective sides. -/
theorem rankGE_iff_blackwellGE_sideExperiment [StandardBorelSpace X] [StandardBorelSpace Y]
    (hd : d.HasBinaryLoss S c) (hc : ∀ i, 0 < c i) (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) :
    P ⪰[d] Q ↔ ∀ α β : FinDist Ω, (∀ i, i ∉ S → α i = 0) → (∀ i, i ∉ Sᶜ → β i = 0) →
      P.sideExperiment α β ⪰ᴮ Q.sideExperiment α β := by
  have : Nonempty Ω := ⟨hS.choose⟩
  constructor
  · intro h α β hα hβ
    refine blackwellGE_of_rankGE_two_states (Ω := Bool) (by simp) (i₀ := true)
      (c := fun _ => 1) (d := guess Bool) (fun _ => one_pos) ?_ ?_
    · intro y _
      have ht : ({true} : Finset Bool)ᶜ = {false} := by ext k; cases k <;> simp
      simp [loss_guess_bool, ht]
    intro z _
    let y : Ω → ℝ := fun i => if i ∈ S then z true * α i / c i else z false * β i / c i
    have hy : ∀ i, 0 ≤ y i := fun i => by
      dsimp [y]
      split_ifs
      · exact div_nonneg (mul_nonneg (z.2.1 _) (α.2.1 i)) (hc i).le
      · exact div_nonneg (mul_nonneg (z.2.1 _) (β.2.1 i)) (hc i).le
    have he : ∀ i ∈ S, c i * y i = z true * α i := fun i hi => by
      rw [show y i = z true * α i / c i from ite_eq_left hi, mul_div_cancel₀ _ (hc i).ne']
    have hf : ∀ i ∈ Sᶜ, c i * y i = z false * β i := fun i hi => by
      rw [show y i = z false * β i / c i from ite_eq_right (Finset.mem_compl.1 hi),
        mul_div_cancel₀ _ (hc i).ne']
    have h1 := h.integral_loss_le_of_hasDensity P.hasDensity_likelihood Q.hasDensity_likelihood hy
    rw [integral_loss_side hd hα hβ hy z he hf P, integral_loss_side hd hα hβ hy z he hf Q] at h1
    rw [value_eq_sub_loss _ (P.hasDensity_likelihood.sideExperiment α β),
      value_eq_sub_loss _ (Q.hasDensity_likelihood.sideExperiment α β)]
    exact sub_le_sub_left h1 _
  · intro h π hπ
    let r : Ω → ℝ := fun i => c i * π i
    have hr : ∀ i, 0 < r i := fun i => mul_pos (hc i) (hπ i)
    obtain ⟨α, hα, he⟩ := exists_side_weights hS hr
    obtain ⟨β, hβ, hf⟩ := exists_side_weights hS' hr
    let z : Bool → ℝ := fun k => bif k then ∑ i ∈ S, r i else ∑ i ∈ Sᶜ, r i
    have hz : ∀ k, 0 ≤ z k := by
      intro k
      cases k <;> exact Finset.sum_nonneg fun i _ => (hr i).le
    have h1 := ((h α β hα hβ).rankGE (guess Bool)).integral_loss_le_of_hasDensity
      (P.hasDensity_likelihood.sideExperiment α β) (Q.hasDensity_likelihood.sideExperiment α β) hz
    rw [value_eq_sub_loss d P.hasDensity_likelihood, value_eq_sub_loss d Q.hasDensity_likelihood,
      integral_loss_side hd hα hβ (y := fun i => π i) π.2.1 z he hf P,
      integral_loss_side hd hα hβ (y := fun i => π i) π.2.1 z he hf Q]
    exact sub_le_sub_left h1 _

end MathEconLib.Information
