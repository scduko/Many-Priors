/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.EqualValues.Transfer
public import EveryPrior.Ranking.Fan
public import Mathlib.Tactic.FinCases

/-!
# A third action, and three medical tests

States are elements of `Fin 3`.

## Main definitions

* `ThirdAction.P`, `ThirdAction.Q`, `ThirdAction.d`, `ThirdAction.g`: the experiments and problems
  in **Example 4** (An action used only under uncertainty). Payoffs are the negatives of the losses
  in the table.
* `Hospital.treat`, `Hospital.dose`, `Hospital.test`: the decision to treat, the choice of a dose,
  and the three tests in **Figure 3** (Section 3.2).

## Main statements

* `ThirdAction.value_uniform`: the optimal expected losses at the uniform prior.
* `ThirdAction.rankGE_d`, `ThirdAction.not_rankGE_g`: `P ⪰[d] Q`, and the reversal in `g`.
* `Hospital.treatment_error`: the probability of a treatment error for a test with finitely many
  results.
* `Hospital.value_dose_test`: the three tests have the same value in the decision to treat at every
  prior but give the right dose with probabilities `1/2`, `7/12` and `2/3`.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Example 4 and Section 3.2.
-/

@[expose] public section

open Matrix MathEconLib.Probability

namespace MathEconLibExamples.Information

open MathEconLib.Information
open DecisionProblem (ofLoss)

/-! ### Losses of problems with two and three actions -/

private lemma loss_ofLoss_two {lam : Fin 2 → Fin 3 → ℝ} (h0 : ∀ k i, 0 ≤ lam k i)
    (hz : ∀ i, ∃ k, lam k i = 0) (y : Fin 3 → ℝ) :
    (ofLoss lam).loss y = min (lam 0 ⬝ᵥ y) (lam 1 ⬝ᵥ y) := by
  refine le_antisymm (le_min (DecisionProblem.loss_ofLoss_le h0 hz y 0)
    (DecisionProblem.loss_ofLoss_le h0 hz y 1)) ?_
  obtain ⟨k, hk⟩ := DecisionProblem.exists_loss_ofLoss_eq h0 hz y
  rw [hk]
  fin_cases k
  exacts [min_le_left _ _, min_le_right _ _]

private lemma loss_ofLoss_three {lam : Fin 3 → Fin 3 → ℝ} (h0 : ∀ k i, 0 ≤ lam k i)
    (hz : ∀ i, ∃ k, lam k i = 0) (y : Fin 3 → ℝ) :
    (ofLoss lam).loss y = min (lam 0 ⬝ᵥ y) (min (lam 1 ⬝ᵥ y) (lam 2 ⬝ᵥ y)) := by
  refine le_antisymm (le_min (DecisionProblem.loss_ofLoss_le h0 hz y 0)
    (le_min (DecisionProblem.loss_ofLoss_le h0 hz y 1)
      (DecisionProblem.loss_ofLoss_le h0 hz y 2))) ?_
  obtain ⟨k, hk⟩ := DecisionProblem.exists_loss_ofLoss_eq h0 hz y
  rw [hk]
  fin_cases k
  exacts [min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)]

/-- The expected loss `-V` of a finite experiment. -/
private lemma value_ofLoss_ofMatrix {κ G : Type*} [Finite κ] [Nonempty κ] [MeasurableSpace κ]
    [DiscreteMeasurableSpace κ] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {lam : κ → Fin 3 → ℝ} {q : G → Fin 3 → ℝ} (h0 : ∀ k i, 0 ≤ lam k i)
    (hz : ∀ i, ∃ k, lam k i = 0) (hq0 : ∀ x i, 0 ≤ q x i) (hq1 : ∀ i, ∑ x, q x i = 1)
    (π : FinDist (Fin 3)) :
    value (ofLoss lam) (Experiment.ofMatrix q hq0 hq1) π
      = -∑ x, (ofLoss lam).loss fun i => π i * q x i := by
  let : TopologicalSpace κ := ⊥
  have : DiscreteTopology κ := ⟨rfl⟩
  rw [Experiment.value_ofMatrix_eq_sub]
  simp [DecisionProblem.bestPayoff_ofLoss h0 hz]

/-! ### Example 4 -/

namespace ThirdAction

/-- The losses of the actions `a`, `b` and `c`. -/
noncomputable def losses : Fin 3 → Fin 3 → ℝ := ![![0, 1/4, 1], ![1, 0, 0], ![1/4, 1, 1/4]]

/-- The losses of the actions `a` and `b`. -/
noncomputable def lossesAB : Fin 2 → Fin 3 → ℝ := ![![0, 1/4, 1], ![1, 0, 0]]

private lemma losses_nonneg (k i) : 0 ≤ losses k i := by
  fin_cases k <;> fin_cases i <;> norm_num [losses]

private lemma losses_zero (i) : ∃ k, losses k i = 0 := by
  fin_cases i
  exacts [⟨0, by norm_num [losses]⟩, ⟨1, by norm_num [losses]⟩, ⟨1, by norm_num [losses]⟩]

private lemma lossesAB_nonneg (k i) : 0 ≤ lossesAB k i := by
  fin_cases k <;> fin_cases i <;> norm_num [lossesAB]

private lemma lossesAB_zero (i) : ∃ k, lossesAB k i = 0 := by
  fin_cases i
  exacts [⟨0, by norm_num [lossesAB]⟩, ⟨1, by norm_num [lossesAB]⟩, ⟨1, by norm_num [lossesAB]⟩]

/-- Problem `d` offers the actions `a` and `b`. -/
noncomputable def d : DecisionProblem (Fin 3) (Fin 2) := ofLoss lossesAB

/-- Problem `g` offers the actions `a`, `b` and `c`. -/
noncomputable def g : DecisionProblem (Fin 3) (Fin 3) := ofLoss losses

/-- The likelihoods of `P`: with probability `1/2` the state is revealed. -/
noncomputable def matrixP : Fin 4 → Fin 3 → ℝ :=
  ![![1/2, 1/2, 1/2], ![1/2, 0, 0], ![0, 1/2, 0], ![0, 0, 1/2]]

/-- The likelihoods of `Q`: one of the two false states is named. -/
noncomputable def matrixQ : Fin 3 → Fin 3 → ℝ := ![![0, 1/2, 1/2], ![1/2, 0, 1/2],
    ![1/2, 1/2, 0]]

/-- The likelihoods of `P` are nonnegative. -/
lemma matrixP_nonneg (x i) : 0 ≤ matrixP x i := by
  fin_cases x <;> fin_cases i <;> norm_num [matrixP]

/-- The likelihoods of `P` sum to one. -/
lemma matrixP_sum (i) : ∑ x, matrixP x i = 1 := by
  fin_cases i <;> norm_num [matrixP, Fin.sum_univ_succ]

/-- The likelihoods of `Q` are nonnegative. -/
lemma matrixQ_nonneg (x i) : 0 ≤ matrixQ x i := by
  fin_cases x <;> fin_cases i <;> norm_num [matrixQ]

/-- The likelihoods of `Q` sum to one. -/
lemma matrixQ_sum (i) : ∑ x, matrixQ x i = 1 := by
  fin_cases i <;> norm_num [matrixQ, Fin.sum_univ_succ]

/-- Experiment `P` reveals the state with probability `1/2` and otherwise gives no information. -/
noncomputable def P : Experiment (Fin 3) (Fin 4) :=
  Experiment.ofMatrix matrixP matrixP_nonneg matrixP_sum

/-- Experiment `Q` names one of the two false states, each with probability `1/2`. -/
noncomputable def Q : Experiment (Fin 3) (Fin 3) :=
  Experiment.ofMatrix matrixQ matrixQ_nonneg matrixQ_sum

private lemma loss_d (y : Fin 3 → ℝ) : d.loss y = min (y 1 / 4 + y 2) (y 0) := by
  rw [d, loss_ofLoss_two lossesAB_nonneg lossesAB_zero]
  congr 1
  · simp [lossesAB, dotProduct, Fin.sum_univ_succ]; ring
  · simp [lossesAB, dotProduct, Fin.sum_univ_succ]

private lemma loss_g (y : Fin 3 → ℝ) :
    g.loss y = min (y 1 / 4 + y 2) (min (y 0) (y 0 / 4 + y 1 + y 2 / 4)) := by
  rw [g, loss_ofLoss_three losses_nonneg losses_zero]
  congr 1
  · simp [losses, dotProduct, Fin.sum_univ_succ]; ring
  · congr 1
    · simp [losses, dotProduct, Fin.sum_univ_succ]
    · simp [losses, dotProduct, Fin.sum_univ_succ]; ring

/-- The expected loss in `d` under `P`. -/
theorem value_d_P (π : FinDist (Fin 3)) : value d P π = -(1 / 2 * min (π 0) (π 1 / 4 + π 2)) := by
  have h0 := π.2.1 0
  have h1 := π.2.1 1
  have h2 := π.2.1 2
  change 0 ≤ π 0 at h0; change 0 ≤ π 1 at h1; change 0 ≤ π 2 at h2
  rw [d, P, value_ofLoss_ofMatrix lossesAB_nonneg lossesAB_zero]
  change -∑ x, d.loss _ = _
  simp only [loss_d, Fin.sum_univ_four]
  simp only [matrixP, Fin.isValue, cons_val, mul_zero, add_zero, zero_div, zero_add]
  rw [min_eq_left (show (0 : ℝ) ≤ π 0 * (1 / 2) by positivity),
    min_eq_right (show (0 : ℝ) ≤ π 1 * (1 / 2) / 4 by positivity),
    min_eq_right (show (0 : ℝ) ≤ π 2 * (1 / 2) by positivity), min_comm,
    show π 1 * (1 / 2) / 4 + π 2 * (1 / 2) = 1 / 2 * (π 1 / 4 + π 2) by ring,
    show π 0 * (1 / 2) = 1 / 2 * π 0 by ring, ← mul_min_of_nonneg _ _ (by norm_num)]
  ring

/-- The expected loss in `d` under `Q`. -/
theorem value_d_Q (π : FinDist (Fin 3)) :
    value d Q π = -(1 / 2 * (min (π 0) (π 1 / 4) + min (π 0) (π 2))) := by
  have h1 := π.2.1 1
  have h2 := π.2.1 2
  change 0 ≤ π 1 at h1; change 0 ≤ π 2 at h2
  rw [d, Q, value_ofLoss_ofMatrix lossesAB_nonneg lossesAB_zero]
  change -∑ x, d.loss _ = _
  simp only [loss_d, Fin.sum_univ_three]
  simp only [matrixQ, Fin.isValue, cons_val, mul_zero, add_zero, zero_div, zero_add]
  rw [min_eq_right (show (0 : ℝ) ≤ π 1 * (1 / 2) / 4 + π 2 * (1 / 2) by positivity), min_comm,
    min_comm (π 1 * (1 / 2) / 4), show π 1 * (1 / 2) / 4 = 1 / 2 * (π 1 / 4) by ring,
    show π 2 * (1 / 2) = 1 / 2 * π 2 by ring, show π 0 * (1 / 2) = 1 / 2 * π 0 by ring,
    ← mul_min_of_nonneg _ _ (by norm_num), ← mul_min_of_nonneg _ _ (by norm_num)]
  ring

/-- `P` is at least as valuable as `Q` in `d` at every prior. -/
theorem rankGE_d : P ⪰[d] Q := by
  intro π _
  have h0 := π.2.1 0
  have h1 := π.2.1 1
  have h2 := π.2.1 2
  change 0 ≤ π 0 at h0; change 0 ≤ π 1 at h1; change 0 ≤ π 2 at h2
  rw [value_d_P, value_d_Q]
  have : min (π 0) (π 1 / 4 + π 2) ≤ min (π 0) (π 1 / 4) + min (π 0) (π 2) := by
    rcases min_cases (π 0) (π 1 / 4) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases min_cases (π 0) (π 2) with ⟨h', _⟩ | ⟨h', _⟩ <;>
      rcases min_cases (π 0) (π 1 / 4 + π 2) with ⟨h'', _⟩ | ⟨h'', _⟩ <;>
      rw [h, h', h''] <;> linarith
  linarith

/-- The expected loss in `g` under `P`. -/
theorem value_g_P (π : FinDist (Fin 3)) : value g P π
    = -(1 / 2 * min (π 1 / 4 + π 2) (min (π 0) (π 0 / 4 + π 1 + π 2 / 4))) := by
  have h0 := π.2.1 0
  have h1 := π.2.1 1
  have h2 := π.2.1 2
  change 0 ≤ π 0 at h0; change 0 ≤ π 1 at h1; change 0 ≤ π 2 at h2
  rw [g, P, value_ofLoss_ofMatrix losses_nonneg losses_zero]
  change -∑ x, g.loss _ = _
  simp only [loss_g, Fin.sum_univ_four]
  simp only [matrixP, Fin.isValue, cons_val, mul_zero, add_zero, zero_div, zero_add]
  rw [min_eq_left (a := (0 : ℝ)) (by positivity),
    min_eq_left (a := (0 : ℝ)) (b := π 1 * (1 / 2)) (by positivity),
    min_eq_right (show (0 : ℝ) ≤ π 1 * (1 / 2) / 4 by positivity),
    min_eq_left (a := (0 : ℝ)) (b := π 2 * (1 / 2) / 4) (by positivity),
    min_eq_right (show (0 : ℝ) ≤ π 2 * (1 / 2) by positivity),
    mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num)]
  simp only [add_zero]
  ring_nf

/-- The expected loss in `g` under `Q`. -/
theorem value_g_Q (π : FinDist (Fin 3)) : value g Q π
    = -(1 / 2 * (min (π 2) (min (π 0) (π 0 / 4 + π 2 / 4))
      + min (π 1 / 4) (min (π 0) (π 0 / 4 + π 1)))) := by
  have h1 := π.2.1 1
  have h2 := π.2.1 2
  change 0 ≤ π 1 at h1; change 0 ≤ π 2 at h2
  rw [g, Q, value_ofLoss_ofMatrix losses_nonneg losses_zero]
  change -∑ x, g.loss _ = _
  simp only [loss_g, Fin.sum_univ_three]
  simp only [matrixQ, Fin.isValue, cons_val, mul_zero, add_zero, zero_div, zero_add]
  rw [min_eq_left (a := (0 : ℝ)) (b := π 1 * (1 / 2) + π 2 * (1 / 2) / 4) (by positivity),
    min_eq_right (show (0 : ℝ) ≤ π 1 * (1 / 2) / 4 + π 2 * (1 / 2) by positivity), mul_add,
    mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num),
    mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num)]
  simp only [zero_add]
  ring_nf

/-- The uniform prior on three states. -/
lemma uniform_eq (i : Fin 3) : (FinDist.uniform : FinDist (Fin 3)) i = 1 / 3 := by
  rw [FinDist.uniform_apply]; norm_num

/-- The table of optimal expected losses at the uniform prior. -/
theorem value_uniform :
    value d P FinDist.uniform = -(1 / 6) ∧ value d Q FinDist.uniform = -(5 / 24) ∧
      value g P FinDist.uniform = -(1 / 6) ∧ value g Q FinDist.uniform = -(1 / 8) := by
  rw [value_d_P, value_d_Q, value_g_P, value_g_Q]
  simp only [uniform_eq]
  norm_num

/-- `Q` is strictly more valuable than `P` in `g` at the uniform prior. -/
theorem value_g_P_lt_value_g_Q : value g P FinDist.uniform < value g Q FinDist.uniform := by
  rw [value_uniform.2.2.1, value_uniform.2.2.2]; norm_num

/-- The ranking is reversed in `g`: `Q` is strictly more valuable at the uniform prior. -/
theorem not_rankGE_g : ¬ P ⪰[g] Q := fun h =>
  absurd (h _ fullSupport_uniform) (not_le.2 value_g_P_lt_value_g_Q)

/-- In `d`, action `a` is optimal in state 1 and `b` in states 2 and 3. -/
theorem lossesAB_eq_zero_iff (k : Fin 2) (i : Fin 3) :
    lossesAB k i = 0 ↔ k = if i = 0 then 0 else 1 := by
  fin_cases i <;> fin_cases k <;> simp [lossesAB]

/-- In `g`, action `a` is optimal in state 1 and `b` in states 2 and 3. -/
theorem losses_eq_zero_iff (k i : Fin 3) : losses k i = 0 ↔ k = if i = 0 then 0 else 1 := by
  fin_cases i <;> fin_cases k <;> simp [losses]

/-- Equal values in either problem imply equal values in the other. -/
theorem sameValue_d_iff_sameValue_g {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {P : Experiment (Fin 3) X}
    {Q : Experiment (Fin 3) Y} :
    P ∼[d] Q ↔ P ∼[g] Q := by
  have hd : d.UniqueOptimal := DecisionProblem.uniqueOptimal_ofLoss lossesAB_nonneg lossesAB_zero
    fun i k k' h h' => by rw [lossesAB_eq_zero_iff] at h h'; rw [h, h']
  have hg : g.UniqueOptimal := DecisionProblem.uniqueOptimal_ofLoss losses_nonneg losses_zero
    fun i k k' h h' => by rw [losses_eq_zero_iff] at h h'; rw [h, h']
  have hcell : ∀ i j, d.SameCell i j ↔ g.SameCell i j := fun i j => by
    rw [d, g, DecisionProblem.sameCell_ofLoss lossesAB_nonneg lossesAB_zero,
      DecisionProblem.sameCell_ofLoss losses_nonneg losses_zero]
    simp only [lossesAB_eq_zero_iff, losses_eq_zero_iff, exists_eq_left]
    fin_cases i <;> fin_cases j <;> simp
  exact ⟨fun h => h.transfer_of_refines hd hg fun i j => (hcell i j).1,
    fun h => h.transfer_of_refines hg hd fun i j => (hcell i j).2⟩

/-! The footnote to Example 4: the losses in state 2 are multiplied by four, so that either mistake
between treating and not treating costs one, and the prior is `(4, 1, 4) / 9`. -/

/-- The losses in the footnote to Example 4. -/
noncomputable def lossesFootnote (k i : Fin 3) : ℝ := losses k i * if i = 1 then 4 else 1

private lemma lossesFootnote_nonneg (k i) : 0 ≤ lossesFootnote k i :=
  mul_nonneg (losses_nonneg k i) (by split_ifs <;> norm_num)

private lemma lossesFootnote_zero (i) : ∃ k, lossesFootnote k i = 0 := by
  obtain ⟨k, hk⟩ := losses_zero i
  exact ⟨k, by rw [lossesFootnote, hk, zero_mul]⟩

/-- The prior `(4, 1, 4) / 9`. -/
noncomputable def priorFootnote : FinDist (Fin 3) :=
  ⟨![4/9, 1/9, 4/9], fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_succ]⟩

/-- At the prior `(4, 1, 4) / 9`, the expected loss of any finite experiment is `4/3` times that in
`g` at the uniform prior. The same holds with only the actions `a` and `b`. -/
private theorem value_ofLoss_priorFootnote {κ G : Type*} [Finite κ] [Nonempty κ]
    [MeasurableSpace κ]
    [DiscreteMeasurableSpace κ] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {lam lam' : κ → Fin 3 → ℝ} (h0 : ∀ k i, 0 ≤ lam k i) (hz : ∀ i, ∃ k, lam k i = 0)
    (h0' : ∀ k i, 0 ≤ lam' k i) (hz' : ∀ i, ∃ k, lam' k i = 0)
    (h : ∀ k i, lam' k i = lam k i * if i = 1 then 4 else 1) {q : G → Fin 3 → ℝ}
    (hq0 : ∀ x i, 0 ≤ q x i) (hq1 : ∀ i, ∑ x, q x i = 1) :
    value (ofLoss lam') (Experiment.ofMatrix q hq0 hq1) priorFootnote
      = 4 / 3 * value (ofLoss lam) (Experiment.ofMatrix q hq0 hq1) FinDist.uniform := by
  rw [value_ofLoss_ofMatrix h0 hz, value_ofLoss_ofMatrix h0' hz', mul_neg,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  -- the losses are minima of the same numbers up to the factor
  have key : ∀ k, lam' k ⬝ᵥ (fun i => priorFootnote i * q x i)
      = 4 / 3 * (lam k ⬝ᵥ fun i => (FinDist.uniform : FinDist (Fin 3)) i * q x i) := fun k => by
    have hp : ∀ i, priorFootnote i = 4 / 3 * (1 / 3) / if i = 1 then 4 else 1 := fun i => by
      change (![4/9, 1/9, 4/9] : Fin 3 → ℝ) i = _
      fin_cases i <;> norm_num
    simp only [dotProduct, h, hp, uniform_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := DecisionProblem.exists_loss_ofLoss_eq h0 hz
      fun i => (FinDist.uniform : FinDist (Fin 3)) i * q x i
    rw [hk, ← key]
    exact DecisionProblem.loss_ofLoss_le h0' hz' _ k
  · obtain ⟨k, hk⟩ := DecisionProblem.exists_loss_ofLoss_eq h0' hz' fun i => priorFootnote i * q x i
    rw [hk, key]
    exact mul_le_mul_of_nonneg_left (DecisionProblem.loss_ofLoss_le h0 hz _ k) (by norm_num)

/-- The reversal remains with the losses in the footnote. -/
theorem value_lossesFootnote_P_lt_value_Q :
    value (ofLoss lossesFootnote) P priorFootnote < value (ofLoss lossesFootnote) Q
      priorFootnote := by
  rw [P, Q, value_ofLoss_priorFootnote losses_nonneg losses_zero lossesFootnote_nonneg
    lossesFootnote_zero fun _ _ => rfl,
    value_ofLoss_priorFootnote losses_nonneg losses_zero lossesFootnote_nonneg
      lossesFootnote_zero fun _ _ => rfl]
  have := value_g_P_lt_value_g_Q
  rw [g, P, Q] at this
  linarith

end ThirdAction

/-! ### Medical tests (Section 3.2) -/

namespace Hospital

/-! The states `0`, `1`, `2` are healthy (`H`), mildly ill (`M`) and severely ill (`S`). -/

/-- The decision to treat: the actions `true` (treat) and `false` (withhold treatment) pay one if
they fit the state. -/
def treat : DecisionProblem (Fin 3) Bool where
  payoff a i := if (a = true ↔ i ≠ 0) then 1 else 0

/-- The choice of a dose: the correct dose is zero in `H`, low in `M` and high in `S`. -/
def dose : DecisionProblem (Fin 3) (Fin 3) := DecisionProblem.guess (Fin 3)

/-- The expected payoff from the better of withholding treatment and treating. -/
lemma maxScore_treat (y : Fin 3 → ℝ) : treat.maxScore y = max (y 0) (y 1 + y 2) := by
  refine le_antisymm (treat.maxScore_le fun a => ?_) (max_le ?_ ?_)
  · change ∑ i, y i * (if (a = true ↔ i ≠ 0) then 1 else 0) ≤ _
    cases a <;> simp [Fin.sum_univ_succ]
  · refine le_trans (le_of_eq ?_) (treat.score_le_maxScore y false)
    change _ = ∑ i, y i * (if (false = true ↔ i ≠ 0) then 1 else 0)
    simp
  · refine le_trans (le_of_eq ?_) (treat.score_le_maxScore y true)
    change _ = ∑ i, y i * (if (true = true ↔ i ≠ 0) then 1 else 0)
    simp [Fin.sum_univ_succ]

/-- The expected payoff from the best dose. -/
lemma maxScore_dose (y : Fin 3 → ℝ) : dose.maxScore y = max (y 0) (max (y 1) (y 2)) := by
  have hs : ∀ a : Fin 3, dose.score y a = y a := fun a => by
    change ∑ i, y i * (if a = i then 1 else 0) = _
    simp
  refine le_antisymm (dose.maxScore_le fun a => ?_) (max_le ?_ (max_le ?_ ?_))
  · rw [hs]; fin_cases a
    exacts [le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)]
  · exact (hs 0).symm.trans_le (dose.score_le_maxScore y _)
  · exact (hs 1).symm.trans_le (dose.score_le_maxScore y _)
  · exact (hs 2).symm.trans_le (dose.score_le_maxScore y _)

/-- The probability of a treatment error for a test with finitely many results. -/
theorem treatment_error {G : Type*} [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {q : G → Fin 3 → ℝ} (hq0 : ∀ x i, 0 ≤ q x i)
    (hq1 : ∀ i, ∑ x, q x i = 1) (π : FinDist (Fin 3)) :
    1 - value treat (Experiment.ofMatrix q hq0 hq1) π
      = ∑ x, min (π 0 * q x 0) (π 1 * q x 1 + π 2 * q x 2) := by
  rw [Experiment.value_ofMatrix]
  have h1 : ∑ x, (π 0 * q x 0 + (π 1 * q x 1 + π 2 * q x 2)) = 1 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hq1, mul_one]
    have := π.2.2
    rw [Fin.sum_univ_three] at this
    change π 0 + π 1 + π 2 = 1 at this
    linarith
  rw [← h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [maxScore_treat, ← min_add_max (π 0 * q x 0)]
  ring

/-- The likelihoods of a test that is inconclusive for half of the patients in each condition and
otherwise shows whether the patient is ill. If the patient is ill, then one of two results occurs,
and the probability of the first is `t` if the illness is mild and `1 - t` if it is severe. -/
noncomputable def mat (t : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![1/2, 1/2, 1/2], ![1/2, 0, 0], ![0, t / 2, (1 - t) / 2], ![0, (1 - t) / 2, t / 2]]

private lemma mat_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (x i) : 0 ≤ mat t x i := by
  fin_cases x <;> fin_cases i <;> simp [mat] <;> linarith

private lemma mat_sum (t : ℝ) (i) : ∑ x, mat t x i = 1 := by
  fin_cases i <;> simp [mat, Fin.sum_univ_succ] <;> ring

/-- The tests in Figure 3. Given a report establishing illness, `t = 1/2` adds no information
about severity and `t = 1` reveals severity. At the uniform prior with `t = 3/4`, the two illness
reports give posterior probabilities `1/4` and `3/4` of severe illness. -/
noncomputable def test {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Experiment (Fin 3) (Fin 4) :=
  Experiment.ofMatrix (mat t) (by exact mat_nonneg h0 h1) (by exact mat_sum t)

/-- All these tests have the same value in the decision to treat at every prior. -/
theorem value_treat {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (π : FinDist (Fin 3)) :
    value treat (test h0 h1) π = 1 - 1 / 2 * min (π 0) (π 1 + π 2) := by
  have e := treatment_error (mat_nonneg h0 h1) (mat_sum t) π
  change 1 - value treat (test h0 h1) π = _ at e
  have p0 := π.2.1 0
  have p1 := π.2.1 1
  have p2 := π.2.1 2
  change 0 ≤ π 0 at p0; change 0 ≤ π 1 at p1; change 0 ≤ π 2 at p2
  have ht : 0 ≤ 1 - t := by linarith
  simp only [Fin.sum_univ_four] at e
  simp only [mat, Fin.isValue, cons_val, mul_zero, add_zero] at e
  rw [min_eq_right (show (0 : ℝ) ≤ π 0 * (1 / 2) by positivity),
    min_eq_left (show (0 : ℝ) ≤ π 1 * (t / 2) + π 2 * ((1 - t) / 2) by positivity),
    min_eq_left (show (0 : ℝ) ≤ π 1 * ((1 - t) / 2) + π 2 * (t / 2) by positivity),
    show π 0 * (1 / 2) = 1 / 2 * π 0 by ring,
    show π 1 * (1 / 2) + π 2 * (1 / 2) = 1 / 2 * (π 1 + π 2) by ring,
    ← mul_min_of_nonneg _ _ (by norm_num)] at e
  linarith

/-- The probability of the right dose if the three conditions are equally common. -/
theorem value_dose {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t ≤ 1) :
    value dose (test (by linarith) h1) FinDist.uniform = 1 / 3 + t / 3 := by
  rw [test, Experiment.value_ofMatrix]
  have hu : ∀ i : Fin 3, (FinDist.uniform : FinDist (Fin 3)) i = 1 / 3 := ThirdAction.uniform_eq
  simp only [maxScore_dose, hu, Fin.sum_univ_four]
  simp only [mat, Fin.isValue, cons_val, mul_zero]
  rw [max_self, max_self, max_self (0 : ℝ),
    max_eq_left (show (0 : ℝ) ≤ 1 / 3 * (1 / 2) by norm_num),
    max_eq_left (show 1 / 3 * ((1 - t) / 2) ≤ 1 / 3 * (t / 2) by linarith),
    max_eq_right (show 1 / 3 * ((1 - t) / 2) ≤ 1 / 3 * (t / 2) by linarith),
    max_eq_right (show 0 ≤ 1 / 3 * (t / 2) by linarith)]
  ring

/-- The three numbers in the caption of Figure 3. -/
theorem value_dose_test :
    value dose (test (t := 1 / 2) (by norm_num) (by norm_num)) FinDist.uniform = 1 / 2 ∧
      value dose (test (t := 3 / 4) (by norm_num) (by norm_num)) FinDist.uniform = 7 / 12 ∧
      value dose (test (t := 1) (by norm_num) (by norm_num)) FinDist.uniform = 2 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [value_dose (by norm_num)] <;> norm_num

end Hospital

end MathEconLibExamples.Information
