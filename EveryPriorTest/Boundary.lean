/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
import EveryPrior.Ranking.PayoffRange
import EveryPriorExamples.MainResults
import EveryPriorExamples.Ties

/-!
# Boundary cases

Checks that the definitions behave as intended at the edge of the hypotheses of the main results,
and that the hypotheses cannot be dropped.
-/

open MeasureTheory ProbabilityTheory
open MathEconLib.Probability MathEconLib.Information MathEconLibExamples.Information

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-! ### Few states -/

-- With one state there is nothing to learn, and every experiment is a garbling of every other.
example (P : Experiment Unit X) (Q : Experiment Unit Y) : P ⪰ᴮ Q :=
  ⟨Kernel.const X (Q.law ()), inferInstance, fun _ => by simp [Measure.const_comp]⟩

-- Theorem 2(ii) needs three states. With two, the ranking in one problem is Blackwell's ranking.
example : ¬ ∃ (m n : ℕ) (P : Experiment (Fin 2) (Fin m)) (Q : Experiment (Fin 2) (Fin n)),
    P ⪰[DecisionProblem.guess (Fin 2)] Q ∧ ¬ P ⪰ᴮ Q :=
  fun ⟨_, _, _, _, h, hne⟩ => hne (blackwellGE_of_rankGE_guess_two h)

/-! ### Ties in known states -/

-- Equal values identify the experiment if no two states share an optimal action. Without a unique
-- optimal action in each known state this fails, so `UniqueOptimal` cannot be dropped.
example : (∀ i j, Ties.pairProblem.SameCell i j → i = j) ∧
    ThirdAction.P ∼[Ties.pairProblem] ThirdAction.Q ∧ ¬ ThirdAction.P ∼ᴮ ThirdAction.Q :=
  ⟨fun _ _ h => by_contra fun hne => Ties.not_sameCell_pairProblem hne h,
    Ties.sameValue_pairProblem, Ties.not_blackwellEquiv⟩

/-! ### The number of actions -/

-- `ENat.card` counts an infinite action space as `⊤`, which is not at most `K` for any `K`.
example (K : ℕ) : ¬ ENat.card (Set.Icc (0 : ℝ) 1) ≤ K := by
  have : Infinite (Set.Icc (0 : ℝ) 1) := (Set.Icc_infinite one_pos).to_subtype
  simp

/-! ### Suprema that do not exist

`value` and `DecisionProblem.maxScore` are real suprema, which are zero for sets that are not
bounded above. The theorems assume a compact action space and a continuous payoff, and then the
suprema are attained. The following problem, in which every action pays its own size, has an action
space that is not compact. -/

/-- Every action pays its own size. -/
def EveryPriorTest.payOwnSize : DecisionProblem Unit ℝ where
  payoff a _ := a

example (y : ℝ) (hy : 0 < y) : EveryPriorTest.payOwnSize.maxScore (fun _ => y) = 0 := by
  refine Real.iSup_of_not_bddAbove fun ⟨B, hB⟩ => ?_
  have h := hB ⟨(|B| + 1) / y, rfl⟩
  simp only [DecisionProblem.score, EveryPriorTest.payOwnSize, Finset.univ_unique,
    Finset.sum_singleton] at h
  rw [mul_div_cancel₀ _ hy.ne'] at h
  linarith [le_abs_self B]

example {Ω A : Type*} [Fintype Ω] [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (d : DecisionProblem Ω A) [d.Continuous] (y : Ω → ℝ) : ∃ a, d.score y a = d.maxScore y :=
  d.exists_score_eq_maxScore y

namespace EveryPriorTest

/-! ### Splitting a signal and adding an impossible report -/

-- Reports 0 and 1 split state 0 in proportions 1:2. Report 2 reveals state 1.
-- Report 3 never occurs, so the arbitrary posterior there must not create a third atom.
private def stateOf (x : Fin 4) : Fin 2 := if x = 2 then 1 else 0

private noncomputable def splitMatrix (x : Fin 4) (i : Fin 2) : ℝ :=
  if stateOf x = i then ![1 / 3, 2 / 3, 1, 0] x else 0

private lemma splitMatrix_nonneg (x i) : 0 ≤ splitMatrix x i := by
  fin_cases x <;> fin_cases i <;> norm_num [splitMatrix, stateOf]

private noncomputable def splitReport : Experiment (Fin 2) (Fin 4) :=
  .ofMatrix splitMatrix splitMatrix_nonneg
    (by intro i; fin_cases i <;> norm_num [Fin.sum_univ_four, splitMatrix, stateOf])

private lemma splitReport_equiv : splitReport ∼ᴮ Experiment.revealing (Fin 2) := by
  refine SameValue.blackwellEquiv DecisionProblem.uniqueOptimal_guess
    (fun _ _ => DecisionProblem.sameCell_guess.1) fun π _ => ?_
  rw [splitReport, Experiment.value_ofMatrix_eq_sub, Experiment.value_revealing, sub_eq_self]
  refine Finset.sum_eq_zero fun x _ => ?_
  refine (DecisionProblem.guess (Fin 2)).loss_eq_zero_of_common (a := stateOf x)
    (fun i => mul_nonneg (π.2.1 i) (splitMatrix_nonneg x i)) fun i hi => ?_
  by_cases he : stateOf x = i
  · simp [he]
  · simp [splitMatrix, he] at hi

example : splitReport.beliefs.ncard = 2 := by
  rw [Experiment.beliefs, splitReport_equiv.signalDist_eq]
  let Q := Experiment.revealing (Fin 2)
  change Q.beliefs.ncard = 2
  have hinj : Function.Injective Q.posterior := by
    intro i j h
    have he := congrArg (fun b : FinDist (Fin 2) => b i) h
    by_contra hne
    simp [Q, Experiment.posterior_revealing, Ne.symm hne] at he
  have hpos : ∀ x, ∃ i, Q.law i {x} ≠ 0 := fun x => ⟨x, by simp [Q, Experiment.revealing]⟩
  rw [Q.beliefs_eq_range hpos, ← Set.image_univ, Set.ncard_image_of_injective _ hinj,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### Pairwise agreement without a common optimum -/

-- Ruling out the third state is optimal on any pair. No action is optimal in all three.
private abbrev allThree := (Finset.univ : Finset (Fin 3))

private lemma optimal_ruleOut (i : Fin 3) (a : allThree) :
    a ∈ (Ties.ruleOutOne allThree).optimalIn i ↔ a.val ≠ i := by
  constructor
  · intro ha he
    obtain ⟨j, hj⟩ := exists_ne i
    have h := ha ⟨j, Finset.mem_univ _⟩
    norm_num [Ties.ruleOutOne, hj, he] at h
  · intro h b
    simp only [Ties.ruleOutOne, h, ite_false]
    split_ifs <;> norm_num

example (P : Experiment (Fin 3) X) :
    (Ties.ruleOutOne allThree).undecidedBeliefs = ∅ ∧
    (∀ i, settleProb (Ties.ruleOutOne allThree) P i = 1) ∧
    ¬ (∃ a, ∀ i, a ∈ (Ties.ruleOutOne allThree).optimalIn i) ∧
    (Ties.ruleOutOne allThree).loss FinDist.uniform = 1 / 3 := by
  have : Nonempty allThree := ⟨⟨0, Finset.mem_univ _⟩⟩
  have hpair : ∀ i j, (Ties.ruleOutOne allThree).SameCell i j := by
    have hex : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
    intro i j
    obtain ⟨k, hki, hkj⟩ := hex i j
    exact ⟨⟨k, Finset.mem_univ _⟩, (optimal_ruleOut _ _).2 hki, (optimal_ruleOut _ _).2 hkj⟩
  have hu : (Ties.ruleOutOne allThree).undecidedBeliefs = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨i, j, _, _, h⟩ => h (hpair i j)
  refine ⟨hu, fun i => ?_, fun ⟨a, ha⟩ => (optimal_ruleOut a.val a).1 (ha a.val) rfl, ?_⟩
  · simp [settleProb, Experiment.outProb, hu]
  · have hb : ∀ i, (Ties.ruleOutOne allThree).bestPayoff i = 0 := by
      intro i
      obtain ⟨a, ha, _⟩ := hpair i i
      rw [← (Ties.ruleOutOne allThree).mem_optimalIn_iff.1 ha]
      simp [Ties.ruleOutOne, (optimal_ruleOut i a).1 ha]
    obtain ⟨a, ha⟩ := (Ties.ruleOutOne allThree).exists_loss_eq FinDist.uniform
    rw [ha, Finset.sum_eq_single a.val]
    · simp only [DecisionProblem.regret, hb]
      norm_num [Ties.ruleOutOne, FinDist.uniform_apply]
    · intro i _ hi
      simp only [DecisionProblem.regret, hb]
      simp [Ties.ruleOutOne, Ne.symm hi]
    · simp

/-! ### Distinct labels with the same payoff -/

-- Guessing state 0 has two labels. The three actions give just two payoff vectors.
private def duplicateGuess : DecisionProblem (Fin 2) (Fin 3) where
  payoff a := (DecisionProblem.guess (Fin 2)).payoff (if a = 2 then 1 else 0)

private lemma duplicateGuess_range :
    Set.range duplicateGuess.payoff = Set.range (DecisionProblem.guess (Fin 2)).payoff := by
  ext p
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨if a = 2 then 1 else 0, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [⟨0, rfl⟩, ⟨2, rfl⟩]

example (P : Experiment (Fin 2) X) (π : FinDist (Fin 2)) :
    duplicateGuess.UniqueOptimal ∧ ENat.card (Fin 3) > 2 ∧
    ENat.card (Set.range duplicateGuess.payoff) = 2 ∧
    duplicateGuess.loss = (DecisionProblem.guess (Fin 2)).loss ∧
    value duplicateGuess P π = value (DecisionProblem.guess (Fin 2)) P π := by
  classical
  refine ⟨DecisionProblem.uniqueOptimal_guess.of_range_payoff_eq duplicateGuess_range.symm,
    ?_, ?_, funext (DecisionProblem.loss_eq_of_range_payoff_eq duplicateGuess_range),
    DecisionProblem.value_eq_of_range_payoff_eq duplicateGuess_range P π⟩
  · norm_num [ENat.card_eq_coe_fintype_card]
  · have hi : Function.Injective (DecisionProblem.guess (Fin 2)).payoff := by
      intro i j h
      by_contra hne
      have he := congrFun h i
      simp [DecisionProblem.guess, Ne.symm hne] at he
    rw [duplicateGuess_range, ENat.card_eq_coe_fintype_card,
      ← Fintype.card_congr (Equiv.ofInjective _ hi), Fintype.card_fin]
    norm_num

end EveryPriorTest

/-! ### Transfer to binary decisions with ties -/

-- Exercise zero stakes and a tie in one state. The prior may be on the boundary.
example {P : Experiment (Fin 3) X} {Q : Experiment (Fin 3) Y} {S : Finset (Fin 3)}
    {d g : DecisionProblem (Fin 3) Bool} (h : P ⪰[d] Q)
    (hd : d.HasBinaryLoss S (fun _ => 1)) (hg : g.HasBinaryLoss S ![1, 0, 1])
    (π : FinDist (Fin 3)) :
    value g Q π ≤ value g P π ∧
    ∀ z : DecisionProblem (Fin 3) Bool, z.HasBinaryLoss S (fun _ => 0) → P ⪰[z] Q := by
  have h1 : ∀ i : Fin 3, 0 ≤ (![1, 0, 1] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  exact ⟨(h.of_hasBinaryLoss hd hg (fun _ => one_pos) h1).value_le π,
    fun _ hz => h.of_hasBinaryLoss hd hz (fun _ => one_pos) (fun _ => le_rfl)⟩
