/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Prior.Approximation
public import EveryPrior.Prior.ChoiceCount
public import EveryPrior.Ranking.BoundedRatios
public import EveryPrior.Ranking.Monotone
public import EveryPrior.Ranking.OneProblem
public import EveryPrior.Ranking.Strict
public import EveryPrior.Ranking.TwoStates
public import EveryPriorExamples.Waiting

/-!
# The main results applied to the medical tests

We apply the main results to concrete problems from Section 3.2: the decision `treat`, the choice of
a `dose`, and the diagnosis of `severe` illness, for patients who are healthy (state `0`), mildly
ill (`1`) or severely ill (`2`). Each application proves the assumptions of the theorem that it
uses. For Proposition 1(ii) see `EveryPriorExamples/Waiting.lean`, and for Propositions S1 and S2
`EveryPriorExamples/Ties.lean` and `EveryPriorExamples/CompactStates.lean`.

## Main definitions

* `Hospital.severe`: the diagnosis of severe illness.
* `Hospital.gradedTest`: a test with three results, each of which points to one condition and is
  possible in every condition.
* `Hospital.screeningTest`: a test whose negative result rules out illness.

## Main statements

* `Hospital.test_between_endpoints` (Theorem 1): every test in Figure 3 lies between the endpoints
  of the interval of every other.
* `Hospital.blackwellEquiv_of_sameValue_dose`: value in the choice of a dose identifies a test.
* `Hospital.blackwellEquiv_of_sameValue_treat_severe` (Remark 1): so do values in the two binary
  decisions together.
* `Hospital.isLeast_card_identify`, `Hospital.isLeast_card_rank_binary` (Corollary 2): with three
  conditions, two binary decisions identify a test, and it takes three to rank tests in all binary
  decisions.
* `Hospital.not_blackwellGE_test`: a test that is worse in the choice of a dose is not more
  informative in Blackwell's sense.
* `Hospital.exists_reversal_severe`, `Hospital.exists_reversal_dose` (Theorem 2(i)): a test can be
  at least as valuable in the decision to treat at every prior, but not in the diagnosis of severe
  illness. The same holds for the choice of a dose and the decision to treat.
* `Hospital.exists_better_not_blackwellGE` (Theorem 2(ii)): a test can be at least as valuable in
  the decision to treat, in the choice of a dose and in every decision with at most `K` actions
  without being more informative.
* `Hospital.exists_better_than_gradedTest` (Theorem 2(iii)): some test is at least as valuable as
  `gradedTest` in both decisions and in every binary decision without being more informative.
* `Hospital.not_approximable_dose` (Proposition 1(i)): the loss in the choice of a dose is not a
  limit of sums of rescaled losses in the decision to treat, whatever the signs of the weights.
* `blackwellGE_of_rankGE_guess_two` (Remark 4): with two states, the ranking in guessing the
  state is Blackwell's ranking.
* `Hospital.exists_better_not_blackwellGE_ratioBounded` (Proposition S3): the conclusion of
  Theorem 2(ii) holds among tests with likelihood ratios of at most `R`, for any `R > 1`.
* `Hospital.exists_countable_problem_gradedTest`, `Hospital.exists_countable_problem_screeningTest`
  (Proposition S4): for each of these tests, the ranking against any other test in a single problem
  with countably many actions is Blackwell's. For `gradedTest` the problem has infinitely many
  actions, by Proposition S3.
* `Hospital.rankGE_treat_of_rankGE_dose` (Proposition S5): for tests with the monotone likelihood
  ratio property, the ranking in the choice of a dose carries over to the decision to treat.
* `Hospital.choiceProb_test_eq` (Proposition S6): all tests in Figure 3 lead to the same share of
  treated patients at every prior.
* `Hospital.exists_priors_treatOrWait` (Proposition S7): approximately equal values at finitely many
  priors in the decision to treat bound the difference in value at all priors for a hospital that
  can wait.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Sections 3.2, 4 and S.3 to S.4.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLibExamples.Information

open MathEconLib.Information

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Hospital

/-! ### Equal values -/

section EqualValues

variable {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)

/-- The tests in Figure 3 have the same value in the decision to treat at every prior. -/
theorem sameValue_treat_test : test hs0 hs1 ∼[treat] test ht0 ht1 := fun π _ =>
  (value_treat hs0 hs1 π).trans (value_treat ht0 ht1 π).symm

/-- **Theorem 1** for the tests in Figure 3. A report of the condition or of the correct decision in
place of a result that settles the decision gives the endpoints of the interval. -/
theorem test_between_endpoints : upperExperiment treat (test hs0 hs1) ⪰ᴮ test ht0 ht1 ∧
    test ht0 ht1 ⪰ᴮ lowerExperiment treat (test hs0 hs1) :=
  ((sameValue_tfae uniqueOptimal_treat _ _).out 1 3).1 (sameValue_treat_test hs0 hs1 ht0 ht1)

/-- **Proposition S6** for the tests in Figure 3: they lead to the same share of treated patients at
every prior. -/
theorem choiceProb_test_eq (π : FinDist (Fin 3)) :
    choiceProb treat false true (test hs0 hs1) π = choiceProb treat false true (test ht0 ht1) π :=
  (choiceProb_eq_iff_value_eq treat (fun a => by cases a <;> simp)
    fun i => by fin_cases i <;> simp [payoffGain, treat]).2
    (fun ρ => (value_treat hs0 hs1 ρ).trans (value_treat ht0 ht1 ρ).symm) π

/-- A test in Figure 3 is not a garbling of one that says less about severity, because it is
more valuable in the choice of a dose. -/
theorem not_blackwellGE_test (h : 1 / 2 ≤ s) (hst : s < t) :
    ¬ test hs0 hs1 ⪰ᴮ test ht0 ht1 := fun hB => by
  have h1 := hB.value_le dose FinDist.uniform
  rw [value_dose h hs1, value_dose (h.trans hst.le) ht1] at h1
  linarith

end EqualValues

/-- The value of a test in the choice of a dose, as a function of the prior, identifies the test up
to equivalence. -/
theorem blackwellEquiv_of_sameValue_dose [StandardBorelSpace X] [StandardBorelSpace Y]
    {P : Experiment (Fin 3) X} {Q : Experiment (Fin 3) Y} (h : P ∼[dose] Q) : P ∼ᴮ Q :=
  h.blackwellEquiv DecisionProblem.uniqueOptimal_guess fun _ _ => DecisionProblem.sameCell_guess.1

/-- The diagnosis of severe illness: `true` is right in state `2`, and `false` in the others. -/
def severe : DecisionProblem (Fin 3) Bool := DecisionProblem.label fun i => decide (i = 2)

/-- **Remark 1** for the two binary decisions: together, the values in the decision to treat and in
the diagnosis of severe illness identify a test. -/
theorem blackwellEquiv_of_sameValue_treat_severe [StandardBorelSpace X] [StandardBorelSpace Y]
    {P : Experiment (Fin 3) X} {Q : Experiment (Fin 3) Y} (h₁ : P ∼[treat] Q)
    (h₂ : P ∼[severe] Q) : P ∼ᴮ Q := by
  have hU : ∀ k, (![treat, severe] k).UniqueOptimal :=
    Fin.forall_fin_two.2 ⟨uniqueOptimal_treat, DecisionProblem.uniqueOptimal_label _⟩
  refine SameValue.blackwellEquiv (DecisionProblem.uniqueOptimal_sum _ hU) (fun i j hij => ?_)
    ((sameValue_sum_iff hU P Q).2 (Fin.forall_fin_two.2 ⟨h₁, h₂⟩))
  have h := (DecisionProblem.sameCell_sum _).1 hij
  have h1 := sameCell_treat.1 (h 0)
  have h2 := (DecisionProblem.sameCell_label _).1 (h 1)
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Corollary 2(i)** for three conditions: two binary decisions identify a test, and one is not
enough. -/
theorem isLeast_card_identify : IsLeast {k : ℕ | ∃ D : Fin k → DecisionProblem (Fin 3) Bool,
    ∀ (X Y : Type) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment (Fin 3) X) (Q : Experiment (Fin 3) Y),
      (∀ j, P ∼[D j] Q) → P ∼ᴮ Q} 2 := by
  have h := MathEconLib.Information.isLeast_card_identify.{0, 0} (Ω := Fin 3)
  rwa [Fintype.card_fin, show Nat.clog 2 3 = 2 by decide] at h

/-- **Corollary 2(ii)** for three conditions: the rankings in three binary decisions imply the
rankings in all of them, and two decisions are not enough. -/
theorem isLeast_card_rank_binary : IsLeast {k : ℕ | ∃ D : Fin k → DecisionProblem (Fin 3) Bool,
    ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (P : Experiment (Fin 3) X)
      (Q : Experiment (Fin 3) Y), (∀ j, P ⪰[D j] Q) →
      ∀ g : DecisionProblem (Fin 3) Bool, P ⪰[g] Q} 3 := by
  simpa using MathEconLib.Information.isLeast_card_rank_binary.{0, 0} (Ω := Fin 3)

/-! ### Rankings -/

/-- The loss in the decision to treat is not a binary loss with the division of `severe`: if only
the first two states are possible, then the decision to treat is still open. -/
private lemma not_hasBinaryLoss_treat (c : Fin 3 → ℝ) : ¬ treat.HasBinaryLoss {2} c := fun h => by
  have h1 := h ![1, 1, 0] fun i => by fin_cases i <;> simp
  have h2 : ({2} : Finset (Fin 3))ᶜ = {0, 1} := by decide
  rw [loss_treat, h2] at h1
  simp only [Finset.sum_singleton, Matrix.cons_val, mul_zero, add_zero, min_self] at h1
  exact absurd (h1.trans_le (min_le_left _ _)) (by norm_num)

/-- **Theorem 2(i)** for the two binary decisions: a finite test can be at least as valuable as
another in the decision to treat at every prior, but not in the diagnosis of severe illness. -/
theorem exists_reversal_severe :
    ∃ (m n : ℕ) (P : Experiment (Fin 3) (Fin m)) (Q : Experiment (Fin 3) (Fin n)),
      P ⪰[treat] Q ∧ ¬ P ⪰[severe] Q := by
  obtain ⟨m, n, P, Q, h, hne⟩ := exists_finite_reversal_binary (𝒟 := {treat.toCompact})
    (Set.finite_singleton _) (g := severe) (S := {2}) (by simp)
    (DecisionProblem.uniqueOptimal_label _) (by simp) ⟨0, by simp⟩
    (fun i j => (DecisionProblem.sameCell_label _).trans (by simp)) fun ⟨d, hd, c, _, hc⟩ => by
      rw [Set.mem_singleton_iff.1 hd] at hc
      exact not_hasBinaryLoss_treat c hc
  exact ⟨m, n, P, Q, h _ rfl, hne⟩

/-- **Theorem 2(i)** for the choice of a dose and the decision to treat: a finite test can be at
least as valuable as another in the choice of a dose at every prior, but not in the decision to
treat. -/
theorem exists_reversal_dose :
    ∃ (m n : ℕ) (P : Experiment (Fin 3) (Fin m)) (Q : Experiment (Fin 3) (Fin n)),
      P ⪰[dose] Q ∧ ¬ P ⪰[treat] Q := by
  obtain ⟨m, n, P, Q, h, hne⟩ := exists_finite_reversal_binary (𝒟 := {dose.toCompact})
    (Set.finite_singleton _) (g := treat) (S := {0}) (by simp) uniqueOptimal_treat (by simp)
    ⟨1, by simp⟩ (fun i j => sameCell_treat.trans (by simp)) fun ⟨d, hd, c, _, hc⟩ => by
      rw [Set.mem_singleton_iff.1 hd] at hc
      have h1 := hc ![0, 1, 1] fun i => by fin_cases i <;> simp
      have h2 : dose.loss ![0, 1, 1] = 1 := by
        have h3 := dose.maxScore_eq_sub_loss ![0, 1, 1]
        have h4 : ∀ i, dose.bestPayoff i = 1 := DecisionProblem.bestPayoff_guess
        rw [maxScore_dose] at h3
        simp [h4, Fin.sum_univ_succ] at h3
        linarith
      refine absurd (h2.symm.trans_le (h1.trans_le (min_le_left _ _))) ?_
      simp
  exact ⟨m, n, P, Q, h _ rfl, hne⟩

/-- **Theorem 2(ii)** for the decision to treat and the choice of a dose: whatever `K`, some test is
at least as valuable as another in both and in every decision with at most `K` actions, at every
prior, without being more informative. -/
theorem exists_better_not_blackwellGE (K : ℕ) :
    ∃ (m n : ℕ) (P : Experiment (Fin 3) (Fin m)) (Q : Experiment (Fin 3) (Fin n)),
      P ⪰[treat] Q ∧ P ⪰[dose] Q ∧
      (∀ g : CompactDecisionProblem.{0, 0} (Fin 3), ENat.card g.Action ≤ K → P ⪰[g.problem] Q) ∧
      ¬ P ⪰ᴮ Q := by
  obtain ⟨m, n, P, Q, h, hK, hne⟩ := exists_rankGE_not_blackwellGE (Ω := Fin 3) (by simp)
    (𝒟 := {treat.toCompact, dose.toCompact}) (Set.toFinite _) K
  exact ⟨m, n, P, Q, h _ (.inl rfl), h _ (.inr rfl), hK, hne⟩

/-- The likelihoods of a test with three results. Result `x` has probability `1/2` in condition `x`
and `1/4` in the others. -/
noncomputable def gradedMatrix (x i : Fin 3) : ℝ := if x = i then 1 / 2 else 1 / 4

private lemma gradedMatrix_pos (x i) : 0 < gradedMatrix x i := by
  unfold gradedMatrix; split_ifs <;> norm_num

private lemma gradedMatrix_sum (i) : ∑ x, gradedMatrix x i = 1 := by
  fin_cases i <;> simp [gradedMatrix, Fin.sum_univ_succ] <;> norm_num

/-- A test with three results, each of which points to one condition without ruling out the
others. -/
noncomputable def gradedTest : Experiment (Fin 3) (Fin 3) :=
  Experiment.ofMatrix gradedMatrix (fun x i => by exact (gradedMatrix_pos x i).le)
    (by exact gradedMatrix_sum)

private lemma law_gradedTest_ne_zero (x i) : gradedTest.law i {x} ≠ 0 := by
  rw [gradedTest, Experiment.law_ofMatrix_singleton]
  exact (ENNReal.ofReal_pos.2 (gradedMatrix_pos x i)).ne'

private lemma posterior_gradedTest (x i) : gradedTest.posterior x i = gradedMatrix x i := by
  have h := Experiment.posterior_ofMatrix (fun x i => (gradedMatrix_pos x i).le) gradedMatrix_sum
    x (law_gradedTest_ne_zero x 0) i
  refine h.trans ?_
  rw [show ∑ j, gradedMatrix x j = 1 by
    simpa [gradedMatrix, eq_comm] using gradedMatrix_sum x, div_one]

/-- The three results lead to different beliefs. -/
private lemma ncard_beliefs_gradedTest : gradedTest.beliefs.ncard = 3 := by
  have hinj : Function.Injective gradedTest.posterior := fun x x' h => by
    have h1 := congrArg (fun b : FinDist (Fin 3) => b x) h
    simp only [posterior_gradedTest, gradedMatrix] at h1
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at h1
    norm_num at h1
  rw [gradedTest.beliefs_eq_range fun x => ⟨0, law_gradedTest_ne_zero x 0⟩, ← Set.image_univ,
    Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **Strict rankings for the graded test.** One margin works for treatment, dose,
and every binary decision. The treatment ranking is strict precisely when illness
and health are both possible, including on the boundary of the simplex. -/
theorem exists_better_than_gradedTest_with_margin :
    ∃ (n : ℕ) (P : Experiment (Fin 3) (Fin n)) (ε : ℝ), 0 < ε ∧
      (∀ π : FinDist (Fin 3), ε * treat.loss π ≤ value treat P π - value treat gradedTest π) ∧
      (∀ π : FinDist (Fin 3), ε * dose.loss π ≤ value dose P π - value dose gradedTest π) ∧
      (∀ (g : DecisionProblem (Fin 3) Bool) (π : FinDist (Fin 3)),
        ε * g.loss π ≤ value g P π - value g gradedTest π) ∧
      (∀ π : FinDist (Fin 3), value treat gradedTest π < value treat P π ↔
        0 < π 0 ∧ 0 < π 1 + π 2) ∧ ¬ P ⪰ᴮ gradedTest := by
  obtain ⟨n, P, ε, hε, h, h2, hne⟩ := exists_better_not_blackwellGE_with_margin (Ω := Fin 3)
    (by simp) (𝒟 := {treat.toCompact, dose.toCompact}) (Set.toFinite _) gradedTest
    law_gradedTest_ne_zero ncard_beliefs_gradedTest.ge
  have ht : ∀ π : FinDist (Fin 3), ε * treat.loss π ≤ value treat P π - value treat gradedTest π :=
    h _ (.inl rfl)
  refine ⟨n, P, ε, hε, ht, h _ (.inr rfl), fun g => h2 g.toCompact ?_, ?_, hne⟩
  · rw [ncard_beliefs_gradedTest]
    change ENat.card Bool < 3
    simp
    norm_num
  · intro π
    have hl : (¬ treat.loss π = 0) ↔ 0 < treat.loss π :=
      ⟨fun he => (treat.loss_nonneg (y := π) π.nonneg).lt_of_ne (Ne.symm he), fun hp => hp.ne'⟩
    rw [value_lt_iff_of_loss_bound hε (ht π), ← treat.loss_eq_zero_iff (y := π) π.nonneg,
      hl, loss_treat, lt_min_iff]

/-- **Theorem 2(iii)** for a given test: some test is at least as valuable as `gradedTest` in the
decision to treat, in the choice of a dose and in every binary decision, at every prior, without
being more informative. -/
theorem exists_better_than_gradedTest : ∃ (n : ℕ) (P : Experiment (Fin 3) (Fin n)),
    P ⪰[treat] gradedTest ∧ P ⪰[dose] gradedTest ∧
    (∀ g : DecisionProblem (Fin 3) Bool, P ⪰[g] gradedTest) ∧ ¬ P ⪰ᴮ gradedTest := by
  obtain ⟨n, P, ε, hε, ht, hd, hg, -, hne⟩ := exists_better_than_gradedTest_with_margin
  refine ⟨n, P, fun π _ => ?_, fun π _ => ?_, fun g π _ => ?_, hne⟩
  · exact sub_nonneg.mp ((mul_nonneg hε.le (treat.loss_nonneg (y := π) π.nonneg)).trans (ht π))
  · exact sub_nonneg.mp ((mul_nonneg hε.le (dose.loss_nonneg (y := π) π.nonneg)).trans (hd π))
  · exact sub_nonneg.mp ((mul_nonneg hε.le (g.loss_nonneg (y := π) π.nonneg)).trans (hg g π))

/-! ### Tests with bounded likelihood ratios -/

/-- No result of `gradedTest` is more than twice as likely in one condition as in another. -/
lemma ratioBounded_gradedTest : gradedTest.RatioBounded 2 := by
  filter_upwards [gradedTest.posterior_eq_likelihood] with x hx i j
  rw [← hx i, ← hx j, posterior_gradedTest, posterior_gradedTest]
  unfold gradedMatrix
  split_ifs <;> norm_num

/-- **Proposition S3** for the decision to treat and the choice of a dose. The conclusion of
Theorem 2(ii) holds even among tests that say little: whatever the bound `R > 1` on the likelihood
ratios, some test is at least as valuable as another in both decisions and in every decision with at
most `K` actions, at every prior, without being more informative. -/
theorem exists_better_not_blackwellGE_ratioBounded (K : ℕ) {R : ℝ} (hR : 1 < R) :
    ∃ (m n : ℕ) (P : Experiment (Fin 3) (Fin m)) (Q : Experiment (Fin 3) (Fin n)),
      P.RatioBounded R ∧ Q.RatioBounded R ∧ P ⪰[treat] Q ∧ P ⪰[dose] Q ∧
      (∀ g : CompactDecisionProblem.{0, 0} (Fin 3), ENat.card g.Action ≤ K → P ⪰[g.problem] Q) ∧
      ¬ P ⪰ᴮ Q := by
  obtain ⟨m, n, P, Q, hP, hQ, h, hne⟩ :=
    exists_rankGE_not_blackwellGE_ratioBounded (Ω := Fin 3) (by simp) (max K 3) hR
  refine ⟨m, n, P, Q, hP, hQ, h treat.toCompact ?_, h dose.toCompact ?_, fun g hg => h g ?_, hne⟩
  · change ENat.card Bool ≤ _
    refine le_trans ?_ (Nat.cast_le.2 (le_max_right K 3))
    simp
    norm_num
  · change ENat.card (Fin 3) ≤ _
    refine le_trans ?_ (Nat.cast_le.2 (le_max_right K 3))
    simp
  · exact hg.trans (Nat.cast_le.2 (le_max_left K 3))

/-- **Proposition S4** for `gradedTest`: in a single problem with countably many actions, the
ranking of `gradedTest` against any other test is Blackwell's. The same problem ranks all tests with
bounded likelihood ratios in this way, so by Proposition S3 it has infinitely many actions. -/
theorem exists_countable_problem_gradedTest : ∃ d : CompactDecisionProblem.{0, 0} (Fin 3),
    Countable d.Action ∧ Infinite d.Action ∧
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (Q : Experiment (Fin 3) Y),
      gradedTest ⪰[d.problem] Q ↔ gradedTest ⪰ᴮ Q := by
  obtain ⟨d, hd, h⟩ := exists_countable_problem_of_ratioBounded.{0, 0} (Ω := Fin 3)
  refine ⟨d, hd, not_finite_iff_infinite.1 fun hfin => ?_, fun Y _ _ Q =>
    h _ Y gradedTest Q ⟨2, ratioBounded_gradedTest⟩⟩
  obtain ⟨m, n, P, Q, hP, -, -, -, hK, hne⟩ :=
    exists_better_not_blackwellGE_ratioBounded (Nat.card d.Action) one_lt_two
  exact hne ((h _ _ P Q ⟨2, hP⟩).1 (hK d (ENat.card_eq_coe_natCard _).le))

/-- The likelihoods of a screening test. The result is negative (`false`) for half of the healthy
patients and positive (`true`) for all others. -/
noncomputable def screeningMatrix (x : Bool) (i : Fin 3) : ℝ :=
  if i = 0 then 1 / 2 else if x then 1 else 0

private lemma screeningMatrix_nonneg (x i) : 0 ≤ screeningMatrix x i := by
  unfold screeningMatrix; split_ifs <;> norm_num

private lemma screeningMatrix_sum (i) : ∑ x, screeningMatrix x i = 1 := by
  fin_cases i <;> simp [screeningMatrix]

/-- A screening test: a negative result rules out illness, and a positive result is possible in
every condition. -/
noncomputable def screeningTest : Experiment (Fin 3) Bool :=
  Experiment.ofMatrix screeningMatrix (by exact screeningMatrix_nonneg)
    (by exact screeningMatrix_sum)

private lemma posterior_screeningTest (x i) :
    screeningTest.posterior x i = screeningMatrix x i / ∑ j, screeningMatrix x j := by
  refine Experiment.posterior_ofMatrix screeningMatrix_nonneg screeningMatrix_sum x (i₀ := 0) ?_ i
  rw [Experiment.law_ofMatrix_singleton]
  simp [screeningMatrix]

/-- The likelihood ratios of `screeningTest` are unbounded, because a negative result is impossible
if the patient is ill. -/
lemma not_ratioBounded_screeningTest (R : ℝ) : ¬ screeningTest.RatioBounded R := fun h => by
  have h1 : screeningTest.sumLaw {false} ≠ 0 :=
    screeningTest.sumLaw_singleton_ne_zero (i := 0) (by
      rw [screeningTest, Experiment.law_ofMatrix_singleton]
      simp [screeningMatrix])
  refine h1 (MeasureTheory.measure_mono_null ?_ (h.and screeningTest.posterior_eq_likelihood))
  rintro _ rfl ⟨h2, h3⟩
  have h4 := h2 0 1
  rw [← h3, ← h3, posterior_screeningTest, posterior_screeningTest] at h4
  norm_num [screeningMatrix, Fin.sum_univ_succ] at h4

/-- **Proposition S4** for `screeningTest`, whose likelihood ratios are unbounded: both results are
possible if the patient is healthy, and that is enough for a single problem with countably many
actions in which the ranking of `screeningTest` against any other test is Blackwell's. -/
theorem exists_countable_problem_screeningTest : ∃ d : CompactDecisionProblem.{0, 0} (Fin 3),
    Countable d.Action ∧
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (Q : Experiment (Fin 3) Y),
      screeningTest ⪰[d.problem] Q ↔ screeningTest ⪰ᴮ Q := by
  obtain ⟨d, hd, h⟩ := exists_countable_problem.{0, 0} (0 : Fin 3)
  refine ⟨d, hd, fun Y _ _ Q => h _ Y screeningTest Q ⟨1 / 5, by norm_num, ?_⟩⟩
  filter_upwards [screeningTest.posterior_eq_likelihood] with x hx
  rw [← hx, posterior_screeningTest]
  cases x <;> norm_num [screeningMatrix, Fin.sum_univ_succ]

/-! ### Approximation of losses -/

/-- **Proposition 1(i)** for the decision to treat and the choice of a dose: the tests in Figure 3
have the same value in the former but not in the latter, so the loss in the latter is not a limit of
sums of rescaled losses in the former, whatever the signs of the weights. -/
theorem not_approximable_dose : ¬ Approximable {treat.toCompact} Set.univ dose.loss := fun h => by
  have h1 := (sameValue_imp_iff_approximable _ _).2 h _ _
    (test (t := 1 / 2) (by norm_num) (by norm_num)) (test zero_le_one le_rfl) fun d hd => by
      rw [Set.mem_singleton_iff.1 hd]
      exact sameValue_treat_test _ _ _ _
  have h2 := h1 FinDist.uniform fun i => by rw [ThirdAction.uniform_eq]; norm_num
  rw [value_dose le_rfl, value_dose (by norm_num)] at h2
  norm_num at h2

/-! ### Monotone decisions and finitely many priors -/

/-- **Proposition S5** for the choice of a dose and the decision to treat. Between tests with the
monotone likelihood ratio property, the ranking in the former implies the ranking in the latter.
Without that property it does not, by `exists_reversal_dose`. -/
theorem rankGE_treat_of_rankGE_dose {P : Experiment (Fin 3) X} {Q : Experiment (Fin 3) Y}
    (hP : P.MonotoneLikelihood) (hQ : Q.MonotoneLikelihood) (h : P ⪰[dose] Q) : P ⪰[treat] Q := by
  have : OrderClosedTopology Bool := ⟨isClosed_discrete _⟩
  refine rankGE_of_monotone hP hQ (fun i j hij => ?_) h fun a a' ha i j hij hle => ?_
  · exact isDichotomy_guess (r := fun _ => 1) (fun _ => one_pos) hij.lt.ne
  · obtain ⟨rfl, rfl⟩ : a = false ∧ a' = true := by
      clear hle; revert ha; cases a <;> cases a' <;> simp
    have hi : i ≠ 0 := by
      rintro rfl
      norm_num [treat] at hle
    have hj : j ≠ 0 := fun h => by simp [h] at hij
    simp [treat, hj]

/-- **Proposition S7** for a hospital that can wait. Equal values in the decision to treat carry
over to it, so approximately equal values at finitely many priors in the decision to treat keep the
difference in value below `ε` at all priors for that hospital. -/
theorem exists_priors_treatOrWait {w : Fin 3 → ℝ} (hw : ∀ i, w i < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset (FinDist (Fin 3))) (δ : ℝ), (∀ π ∈ F, FullSupport π) ∧ 0 < δ ∧
      ∀ (X Y : Type) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
        [StandardBorelSpace Y] (P : Experiment (Fin 3) X) (Q : Experiment (Fin 3) Y),
        (∀ π ∈ F, |value treat P π - value treat Q π| ≤ δ) →
        ⨆ ρ, |value (treatOrWait w) P ρ - value (treatOrWait w) Q ρ| < ε :=
  (uniform_approximation_iff uniqueOptimal_treat (treatOrWait w)).1
    ((sameValue_transfer_iff uniqueOptimal_treat (treatOrWait w)).1
      fun _ _ _ _ _ _ _ _ h => sameValue_treatOrWait hw h) ε hε

end Hospital

/-! ### Two states -/

/-- **Remark 4** for guessing which of two states holds: the ranking in this one decision is
Blackwell's ranking. -/
theorem blackwellGE_of_rankGE_guess_two {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {P : Experiment (Fin 2) X} {Q : Experiment (Fin 2) Y}
    (h : P ⪰[DecisionProblem.guess (Fin 2)] Q) : P ⪰ᴮ Q := by
  refine (blackwell_iff_of_card_eq_two (by simp) 0
    (𝒟 := {(DecisionProblem.guess (Fin 2)).toCompact}) (Set.finite_singleton _)).2
    ⟨_, rfl, ?_⟩ X Y P Q fun d hd => by rw [Set.mem_singleton_iff.1 hd]; exact h
  exact DecisionProblem.exists_hasBinaryLoss (by simp) DecisionProblem.uniqueOptimal_guess (by simp)
    ⟨1, by simp⟩ fun i j => DecisionProblem.sameCell_guess.trans (by
      fin_cases i <;> fin_cases j <;> simp)

end MathEconLibExamples.Information
