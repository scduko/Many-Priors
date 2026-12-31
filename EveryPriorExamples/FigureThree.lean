/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPriorExamples.MainResults

/-!
# The endpoints in Figure 3

The inconclusive report occurs with probability one half in every state. Equation (7)
therefore bounds the gain from learning severity. The tests at 1/2 and 1 attain that
bound in every decision problem and so realize both Blackwell endpoints.
-/

@[expose] public section

open MeasureTheory MathEconLib.Probability MathEconLib.Information

namespace MathEconLibExamples.Information.Hospital

variable {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)

private lemma settleProb_test_le (i : Fin 3) : settleProb treat (test ht0 ht1) i ≤ 1 / 2 := by
  have h0 : ∀ j, (test ht0 ht1).law j {0} = ENNReal.ofReal (1 / 2) := by
    intro j
    rw [test, Experiment.law_ofMatrix_singleton]
    fin_cases j <;> rfl
  have hpos : ∀ j, 0 < (test ht0 ht1).posterior 0 j := by
    have hx : (test ht0 ht1).law 0 {0} ≠ 0 := by rw [h0]; positivity
    intro j
    rw [test, Experiment.posterior_ofMatrix _ _ _ hx]
    fin_cases j <;> norm_num [mat, Fin.sum_univ_three]
  let E := (test ht0 ht1).posterior ⁻¹' treat.undecidedBeliefs
  have hE : MeasurableSet E := (test ht0 ht1).measurable_posterior
    treat.measurableSet_undecidedBeliefs
  have hsub : ({0} : Set (Fin 4)) ⊆ E :=
    Set.singleton_subset_iff.2 ⟨0, 1, hpos 0, hpos 1, by simp [sameCell_treat]⟩
  have hle : (1 : ℝ) / 2 ≤ ((test ht0 ht1).law i).real E := by
    refine le_trans (le_of_eq ?_) (measureReal_mono hsub)
    rw [measureReal_def, h0, ENNReal.toReal_ofReal (by norm_num)]
  rw [settleProb, Experiment.outProb, Set.preimage_compl]
  change ((test ht0 ht1).law i).real Eᶜ ≤ _
  rw [probReal_compl_eq_one_sub hE]
  linarith

open Classical in
private lemma cells_treat : treat.cells = {treat.cell 0, treat.cell 1} := by
  have h21 : treat.cell 2 = treat.cell 1 := uniqueOptimal_treat.cell_eq_iff.2
    (by simp [sameCell_treat])
  rw [DecisionProblem.cells, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  simp [h21]

-- Cancel the two common rows before substituting the numerical test parameters.
private lemma test_gap_of_rows (g : CompactDecisionProblem.{0, 0} (Fin 3)) (π : FinDist (Fin 3))
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hz2 : g.problem.loss (fun i => π i * mat s 2 i) = 0)
    (hz3 : g.problem.loss (fun i => π i * mat s 3 i) = 0)
    (hdup : (fun i => π i * mat t 3 i) = (fun i => π i * mat t 2 i)) :
    value g.problem (test hs0 hs1) π - value g.problem (test ht0 ht1) π =
      2 * g.problem.loss (fun i => π i * mat t 2 i) := by
  have he0 : mat s 0 = mat t 0 := rfl
  have he1 : mat s 1 = mat t 1 := rfl
  rw [test, test, Experiment.value_ofMatrix_eq_sub, Experiment.value_ofMatrix_eq_sub,
    Fin.sum_univ_four, Fin.sum_univ_four, hz2, hz3, hdup, he0, he1]
  ring

-- The two illness rows coincide at 1/2. At 1 they each reveal one state.
private lemma test_gap (g : CompactDecisionProblem.{0, 0} (Fin 3)) (π : FinDist (Fin 3)) :
    value g.problem (test (t := 1) (by norm_num) le_rfl) π -
      value g.problem (test (t := 1 / 2) (by norm_num) (by norm_num)) π =
      2 * g.problem.loss (fun i => π i * mat (1 / 2) 2 i) := by
  let y := fun i => π i * mat (1 / 2) 2 i
  have hdup : (fun i => π i * mat (1 / 2) 3 i) = y := by
    funext i
    fin_cases i <;> norm_num [y, mat]
  have hp : ∀ i, 0 ≤ π i := π.2.1
  have hz : ∀ x : Fin 4, ∀ j : Fin 3, (∀ i, 0 ≤ mat 1 x i) →
      (∀ i, 0 < mat 1 x i → i = j) → g.problem.loss (fun i => π i * mat 1 x i) = 0 := by
    intro x j hnn hsingle
    obtain ⟨a, ha⟩ := g.problem.optimalIn_nonempty j
    refine g.problem.loss_eq_zero_of_common (a := a) (fun i => mul_nonneg (hp i) (hnn i))
      fun i hi => ?_
    rw [hsingle i (pos_of_mul_pos_right hi (hp i))]
    exact ha
  have hz2 := hz 2 1 (by intro i; fin_cases i <;> norm_num [mat])
    (by intro i; fin_cases i <;> norm_num [mat])
  have hz3 := hz 3 2 (by intro i; fin_cases i <;> norm_num [mat])
    (by intro i; fin_cases i <;> norm_num [mat])
  exact test_gap_of_rows g π (s := 1) (t := 1 / 2) (by norm_num) le_rfl
    (by norm_num) (by norm_num) hz2 hz3 hdup

private lemma width_le_test_gap (g : CompactDecisionProblem.{0, 0} (Fin 3))
    (π : FinDist (Fin 3)) :
    value g.problem (upperExperiment treat (test ht0 ht1)) π -
      value g.problem (lowerExperiment treat (test ht0 ht1)) π ≤
    value g.problem (test (t := 1) (by norm_num) le_rfl) π -
      value g.problem (test (t := 1 / 2) (by norm_num) (by norm_num)) π := by
  classical
  have hp : ∀ i, 0 ≤ π i := π.nonneg
  have hne : treat.cell 0 ≠ treat.cell 1 :=
    fun h => (by simp [sameCell_treat] : ¬ treat.SameCell 0 1) (uniqueOptimal_treat.cell_eq_iff.1 h)
  rw [value_upperExperiment_sub_value_lowerExperiment uniqueOptimal_treat, cells_treat,
    Finset.sum_pair hne]
  let z := fun j i => if i ∈ treat.cell j then π i * settleProb treat (test ht0 ht1) i else 0
  have hzero : g.problem.loss (z 0) = 0 := by
    obtain ⟨a, ha⟩ := g.problem.optimalIn_nonempty 0
    refine g.problem.loss_eq_zero_of_common (a := a) (fun i => ?_) fun i hi => ?_
    · unfold z
      split_ifs
      exacts [mul_nonneg (hp i) (settleProb_nonneg i), le_rfl]
    · have hi0 : i = 0 := by
        by_contra h
        simp [z, DecisionProblem.cell, sameCell_treat, h] at hi
      rwa [hi0]
  change g.problem.loss (z 0) + g.problem.loss (z 1) ≤ _
  rw [hzero, zero_add, test_gap, ← g.problem.loss_smul (by norm_num : (0 : ℝ) ≤ 2)]
  refine g.problem.loss_mono fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  have h (j : Fin 3) : π j * settleProb treat (test ht0 ht1) j ≤ 2 * (π j * (1 / 4)) := by
    refine (mul_le_mul_of_nonneg_left (settleProb_test_le ht0 ht1 j) (hp j)).trans_eq ?_
    ring
  fin_cases i <;> norm_num [z, DecisionProblem.cell, sameCell_treat, mat]
  exacts [h 1, h 2]

/-- The tests at 1/2 and 1 realize the lower and upper endpoints, respectively, of
the entire equal-value class in Figure 3. -/
theorem test_endpoints :
    test (t := 1 / 2) (by norm_num) (by norm_num) ∼ᴮ lowerExperiment treat (test ht0 ht1) ∧
    test (t := 1) (by norm_num) le_rfl ∼ᴮ upperExperiment treat (test ht0 ht1) := by
  have hl := (test_between_endpoints (t := 1 / 2) ht0 ht1 (by norm_num) (by norm_num)).2
  have hu := (test_between_endpoints (t := 1) ht0 ht1 (by norm_num) le_rfl).1
  refine ⟨⟨hl, (blackwellGE_iff_forall_value_le fullSupport_uniform).2 ?_⟩,
    ⟨(blackwellGE_iff_forall_value_le fullSupport_uniform).2 ?_, hu⟩⟩
  · intro g
    linarith only [hu.value_le g.problem FinDist.uniform,
      width_le_test_gap ht0 ht1 g FinDist.uniform]
  · intro g
    linarith only [hl.value_le g.problem FinDist.uniform,
      width_le_test_gap ht0 ht1 g FinDist.uniform]

end MathEconLibExamples.Information.Hospital
