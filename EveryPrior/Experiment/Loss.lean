/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Basic
public import Mathlib.Analysis.Convex.Function

/-!
# The functions `h_d` and `ℓ_d`

Elementary properties of the support function `DecisionProblem.maxScore` and the loss
`DecisionProblem.loss` of a decision problem (eq. (2)).

## Main definitions

* `DecisionProblem.regret d a i`: the payoff that action `a` gives up in state `i`.

## Main statements

* `DecisionProblem.exists_score_eq_maxScore`, `DecisionProblem.exists_loss_eq`: the maximum is
  attained.
* `DecisionProblem.maxScore_smul`, `DecisionProblem.loss_smul`: positive homogeneity.
* `DecisionProblem.exists_loss_lipschitz`: the loss is Lipschitz.
* `DecisionProblem.loss_nonneg`, `DecisionProblem.loss_add_le`, `DecisionProblem.loss_mono`,
  `DecisionProblem.concaveOn_loss`: on nonnegative weights, the loss is nonnegative, superadditive,
  monotone and concave.
* `DecisionProblem.UniqueOptimal.notMem_undecidedBeliefs_iff`: a signal settles the decision if and
  only if some action is optimal after it at every full-support prior.
* `DecisionProblem.loss_eq_zero_of_common`, `DecisionProblem.exists_common_of_loss_eq_zero`: the
  loss is zero exactly at weights whose support has a common optimal action.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Sections 2 and 3.
-/

@[expose] public section

open MeasureTheory MathEconLib.Probability

namespace MathEconLib.Information.DecisionProblem

variable {Ω A : Type*}

/-! ### Properties that need no regularity -/

section Algebra

variable (d : DecisionProblem Ω A)

/-- The regret `u_i^* - u(a, i)` of action `a` in state `i`. -/
noncomputable def regret (a : A) (i : Ω) : ℝ := d.bestPayoff i - d.payoff a i

variable {d}

/-- Having an optimal action in common is symmetric. -/
lemma SameCell.symm {i j : Ω} (h : d.SameCell i j) : d.SameCell j i := by
  rw [SameCell, Set.inter_comm]; exact h

/-- Optimality in a known state depends on an action only through its payoffs. -/
private lemma mem_optimalIn_congr {i : Ω} {a a' : A} (h : d.payoff a = d.payoff a') :
    a ∈ d.optimalIn i ↔ a' ∈ d.optimalIn i := by
  simp [optimalIn, h]

/-- If optimal actions are unique, then the optimal action in state `i` decides which states are in
its cell. -/
lemma UniqueOptimal.sameCell_iff (hd : d.UniqueOptimal) {i j : Ω} {a : A}
    (ha : a ∈ d.optimalIn i) : d.SameCell i j ↔ a ∈ d.optimalIn j := by
  constructor
  · rintro ⟨a', hi, hj⟩
    exact (mem_optimalIn_congr (hd i a ha a' hi)).2 hj
  · exact fun hj => ⟨a, ha, hj⟩

/-- If optimal actions are unique, then having one in common is transitive. -/
lemma UniqueOptimal.sameCell_trans (hd : d.UniqueOptimal) {i j k : Ω}
    (h₁ : d.SameCell i j) (h₂ : d.SameCell j k) : d.SameCell i k := by
  obtain ⟨a, hi, hj⟩ := h₁
  exact (hd.sameCell_iff hi).2 ((hd.sameCell_iff hj).1 h₂)

variable [Fintype Ω]

/-- The set `U_d` is relatively open, hence measurable. -/
lemma isOpen_undecidedBeliefs : IsOpen d.undecidedBeliefs := by
  have : d.undecidedBeliefs
      = ⋃ i, ⋃ j, ⋃ _ : ¬ d.SameCell i j, {b : FinDist Ω | 0 < b i ∧ 0 < b j} := by
    ext b; simp [undecidedBeliefs]; grind
  rw [this]
  refine isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_iUnion fun _ => ?_
  have hc : ∀ i : Ω, Continuous fun b : FinDist Ω => b i := fun i =>
    FinDist.continuous_apply i
  exact (isOpen_lt continuous_const (hc i)).inter (isOpen_lt continuous_const (hc j))

variable (d)

/-- The weighted regret of an action. -/
lemma sum_mul_regret (y : Ω → ℝ) (a : A) :
    ∑ i, y i * d.regret a i = ∑ i, y i * d.bestPayoff i - d.score y a := by
  simp [regret, score, mul_sub]

/-- `h_d(y) = ∑ i, y_i u_i^* - ℓ_d(y)`. -/
lemma maxScore_eq_sub_loss (y : Ω → ℝ) : d.maxScore y = ∑ i, y i * d.bestPayoff i - d.loss y := by
  rw [loss]; ring

private lemma score_smul (t : ℝ) (y : Ω → ℝ) (a : A) : d.score (t • y) a = t * d.score y a := by
  simp [score, Finset.mul_sum, mul_assoc]

/-- `h_d` is positively homogeneous. -/
lemma maxScore_smul {t : ℝ} (ht : 0 ≤ t) (y : Ω → ℝ) : d.maxScore (t • y) = t * d.maxScore y := by
  simp only [maxScore, score_smul]
  exact (Real.mul_iSup_of_nonneg ht _).symm

/-- An upper bound on the score of every action is one on `h_d`. -/
lemma maxScore_le [Nonempty A] {y : Ω → ℝ} {c : ℝ} (hc : ∀ a, d.score y a ≤ c) :
    d.maxScore y ≤ c := ciSup_le hc

/-- The actions that are optimal at `e_i` are those that are optimal in state `i`. -/
@[simp] lemma optimal_single [DecidableEq Ω] (i : Ω) :
    d.optimal (Pi.single i 1) = d.optimalIn i := by
  ext a
  simp [optimal, optimalIn, score, Pi.single_apply]

/-- `ℓ_d` is positively homogeneous. -/
lemma loss_smul {t : ℝ} (ht : 0 ≤ t) (y : Ω → ℝ) : d.loss (t • y) = t * d.loss y := by
  rw [loss, loss, d.maxScore_smul ht, mul_sub, Finset.mul_sum]
  simp [mul_assoc]

/-- There is no loss at zero weights. -/
@[simp] lemma loss_zero : d.loss 0 = 0 := by
  simpa using d.loss_smul le_rfl 0

end Algebra

/-! ### Known states -/

section KnownState

variable [TopologicalSpace A] (d : DecisionProblem Ω A) [d.Continuous]

/-- The payoff that an action gives up is continuous in the action. -/
lemma continuous_regret (i : Ω) : Continuous fun a => d.regret a i :=
  continuous_const.sub (d.continuous_payoff i)

/-- The payoff of a measurable decision rule is measurable in the signal. -/
lemma measurable_payoff_comp [MeasurableSpace A] [OpensMeasurableSpace A] {X : Type*}
    [MeasurableSpace X] {δ : X → A} (hδ : Measurable δ) (i : Ω) :
    Measurable fun x => d.payoff (δ x) i := (d.continuous_payoff i).measurable.comp hδ

variable [CompactSpace A]

private lemma bddAbove_payoff (i : Ω) : BddAbove (Set.range fun a => d.payoff a i) :=
  (isCompact_range (d.continuous_payoff i)).bddAbove

/-- No action pays more than `u_i^*` in state `i`. -/
lemma payoff_le_bestPayoff (a : A) (i : Ω) : d.payoff a i ≤ d.bestPayoff i :=
  le_ciSup (d.bddAbove_payoff i) a

/-- No action gives up a negative payoff. -/
lemma regret_nonneg (a : A) (i : Ω) : 0 ≤ d.regret a i := by
  exact sub_nonneg.2 (d.payoff_le_bestPayoff a i)

/-- Payoffs are bounded. -/
lemma exists_payoff_bound [Finite Ω] : ∃ B : ℝ, ∀ a i, |d.payoff a i| ≤ B := by
  have := Fintype.ofFinite Ω
  have h1 : ∀ i, ∃ B, ∀ a, |d.payoff a i| ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (isCompact_range (d.continuous_payoff i).abs).bddAbove
    exact ⟨B, fun a => hB ⟨a, rfl⟩⟩
  choose B hB using h1
  exact ⟨∑ i, |B i|, fun a i => ((hB i a).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))⟩

/-- The payoffs that actions give up are bounded. -/
lemma exists_regret_bound [Finite Ω] : ∃ B : ℝ, 0 ≤ B ∧ ∀ a i, d.regret a i ≤ B := by
  have := Fintype.ofFinite Ω
  have h1 : ∀ i, ∃ B, ∀ a, d.regret a i ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (isCompact_range (d.continuous_regret i)).bddAbove
    exact ⟨B, fun a => hB ⟨a, rfl⟩⟩
  choose B hB using h1
  refine ⟨∑ i, |B i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun a i => ?_⟩
  exact ((hB i a).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))

variable [Nonempty A]

/-- Some action pays `u_i^*` in state `i`. -/
lemma exists_payoff_eq_bestPayoff (i : Ω) : ∃ a, d.payoff a i = d.bestPayoff i := by
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (d.continuous_payoff i).continuousOn
  exact ⟨a, le_antisymm (d.payoff_le_bestPayoff a i) (ciSup_le fun a' => ha (Set.mem_univ a'))⟩

/-- An action is optimal in state `i` if and only if it pays `u_i^*`. -/
lemma mem_optimalIn_iff {i : Ω} {a : A} :
    a ∈ d.optimalIn i ↔ d.payoff a i = d.bestPayoff i := by
  constructor
  · exact fun ha => le_antisymm (d.payoff_le_bestPayoff a i) (ciSup_le ha)
  · exact fun ha a' => ha ▸ d.payoff_le_bestPayoff a' i

/-- Some action is optimal in state `i`. -/
lemma optimalIn_nonempty (i : Ω) : (d.optimalIn i).Nonempty := by
  obtain ⟨a, ha⟩ := d.exists_payoff_eq_bestPayoff i
  exact ⟨a, d.mem_optimalIn_iff.2 ha⟩

/-- An action gives up nothing in state `i` if and only if it is optimal there. -/
lemma regret_eq_zero_iff {a : A} {i : Ω} : d.regret a i = 0 ↔ a ∈ d.optimalIn i := by
  rw [mem_optimalIn_iff, regret, sub_eq_zero, eq_comm]

/-- Every state is in its own cell. -/
lemma sameCell_self (i : Ω) : d.SameCell i i := by
  simpa [SameCell] using d.optimalIn_nonempty i

variable {d}

/-- If optimal actions are unique, then the cells form a partition. -/
lemma UniqueOptimal.cell_eq_iff (hd : d.UniqueOptimal) {i j : Ω} :
    d.cell i = d.cell j ↔ d.SameCell i j := by
  constructor
  · intro h
    have : j ∈ d.cell i := h ▸ d.sameCell_self j
    exact this
  · intro h
    ext k
    exact ⟨fun hk => hd.sameCell_trans h.symm hk, fun hk => hd.sameCell_trans h hk⟩

end KnownState

/-! ### State weights -/

section Weights

variable [Fintype Ω] [TopologicalSpace A] (d : DecisionProblem Ω A) [d.Continuous]

/-- The score is continuous in the action. -/
lemma continuous_score (y : Ω → ℝ) : Continuous (d.score y) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (d.continuous_payoff i)

/-- The score is jointly continuous in the weights and the action. -/
lemma continuous_score_uncurry : Continuous fun p : (Ω → ℝ) × A => d.score p.1 p.2 :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((d.continuous_payoff i).comp continuous_snd)

variable [CompactSpace A]

private lemma bddAbove_score (y : Ω → ℝ) : BddAbove (Set.range (d.score y)) :=
  (isCompact_range (d.continuous_score y)).bddAbove

/-- No action has a higher score than `h_d(y)`. -/
lemma score_le_maxScore (y : Ω → ℝ) (a : A) : d.score y a ≤ d.maxScore y :=
  le_ciSup (d.bddAbove_score y) a

/-- `ℓ_d(y)` is at most the weighted loss of any action. -/
lemma loss_le (y : Ω → ℝ) (a : A) : d.loss y ≤ ∑ i, y i * d.regret a i := by
  rw [sum_mul_regret, loss]
  linarith [d.score_le_maxScore y a]

variable [Nonempty A]

/-- The maximum in the definition of `h_d` is attained. -/
lemma exists_score_eq_maxScore (y : Ω → ℝ) : ∃ a, d.score y a = d.maxScore y := by
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (d.continuous_score y).continuousOn
  exact ⟨a, le_antisymm (d.score_le_maxScore y a) (ciSup_le fun a' => ha (Set.mem_univ a'))⟩

/-- An action is optimal at weights `y` if and only if its score is `h_d(y)`. -/
lemma mem_optimal_iff {y : Ω → ℝ} {a : A} : a ∈ d.optimal y ↔ d.score y a = d.maxScore y := by
  constructor
  · exact fun ha => le_antisymm (d.score_le_maxScore y a) (ciSup_le ha)
  · exact fun ha a' => ha ▸ d.score_le_maxScore y a'

/-- The minimum in `ℓ_d(y) = min_a ∑ i, y i * [u_i^* - u(a, i)]` is attained. -/
lemma exists_loss_eq (y : Ω → ℝ) : ∃ a, d.loss y = ∑ i, y i * d.regret a i := by
  obtain ⟨a, ha⟩ := d.exists_score_eq_maxScore y
  exact ⟨a, by rw [sum_mul_regret, loss, ha]⟩

/-- The loss is nonnegative. -/
lemma loss_nonneg {y : Ω → ℝ} (hy : ∀ i, 0 ≤ y i) : 0 ≤ d.loss y := by
  obtain ⟨a, ha⟩ := d.exists_loss_eq y
  rw [ha]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (d.regret_nonneg a i)

/-- The loss is superadditive (it is concave and homogeneous). -/
lemma loss_add_le (y y' : Ω → ℝ) : d.loss y + d.loss y' ≤ d.loss (y + y') := by
  obtain ⟨a, ha⟩ := d.exists_loss_eq (y + y')
  rw [ha]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  exact add_le_add (d.loss_le y a) (d.loss_le y' a)

/-- The loss is monotone in the weights. -/
lemma loss_mono {y y' : Ω → ℝ} (hle : ∀ i, y i ≤ y' i) : d.loss y ≤ d.loss y' := by
  obtain ⟨a, ha⟩ := d.exists_loss_eq y'
  rw [ha]
  exact (d.loss_le y a).trans
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (d.regret_nonneg a i))

/-- The loss is concave. -/
lemma concaveOn_loss : ConcaveOn ℝ Set.univ d.loss := by
  refine ⟨convex_univ, fun y _ y' _ s t hs ht _ => ?_⟩
  simp only [smul_eq_mul]
  rw [← d.loss_smul hs, ← d.loss_smul ht]
  exact d.loss_add_le _ _

/-- If all states with a positive weight share an optimal action, then the loss is zero. -/
lemma loss_eq_zero_of_common {y : Ω → ℝ} (hy : ∀ i, 0 ≤ y i) {a : A}
    (ha : ∀ i, 0 < y i → a ∈ d.optimalIn i) : d.loss y = 0 := by
  refine le_antisymm ((d.loss_le y a).trans_eq ?_) (d.loss_nonneg hy)
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases (hy i).eq_or_lt with h0 | h0
  · simp [← h0]
  · simp [d.regret_eq_zero_iff.2 (ha i h0)]

/-- If the loss is zero, then some action is optimal in each state with positive weight. -/
lemma exists_common_of_loss_eq_zero {y : Ω → ℝ} (hy : ∀ i, 0 ≤ y i)
    (h : d.loss y = 0) : ∃ a, ∀ i, 0 < y i → a ∈ d.optimalIn i := by
  obtain ⟨a, ha⟩ := d.exists_loss_eq y
  refine ⟨a, fun i hi => ?_⟩
  rw [h] at ha
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hy i) (d.regret_nonneg a i)).1
    ha.symm i (Finset.mem_univ i)
  exact d.regret_eq_zero_iff.1 ((mul_eq_zero.1 this).resolve_left hi.ne')

/-- For arbitrary ties, loss vanishes exactly when a single action is optimal on the
support of the weights. -/
lemma loss_eq_zero_iff {y : Ω → ℝ} (hy : ∀ i, 0 ≤ y i) :
    d.loss y = 0 ↔ ∃ a, ∀ i, 0 < y i → a ∈ d.optimalIn i :=
  ⟨d.exists_common_of_loss_eq_zero hy, fun ⟨_, ha⟩ => d.loss_eq_zero_of_common hy ha⟩

/-- The loss is Lipschitz. -/
lemma exists_loss_lipschitz :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y y' : Ω → ℝ, |d.loss y - d.loss y'| ≤ C * ∑ i, |y i - y' i| := by
  obtain ⟨B, hB0, hB⟩ := d.exists_regret_bound
  have key : ∀ y y' : Ω → ℝ, d.loss y - d.loss y' ≤ B * ∑ i, |y i - y' i| := fun y y' => by
    obtain ⟨a, ha⟩ := d.exists_loss_eq y'
    rw [ha, Finset.mul_sum]
    refine (sub_le_sub_right (d.loss_le y a) _).trans ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sub_mul, mul_comm B]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (d.regret_nonneg a i)).trans
      (mul_le_mul_of_nonneg_left (hB a i) (abs_nonneg _))
  refine ⟨B, hB0, fun y y' => abs_sub_le_iff.2 ⟨key y y', ?_⟩⟩
  simpa only [abs_sub_comm] using key y' y

/-- The loss is continuous. -/
lemma continuous_loss : Continuous d.loss := by
  obtain ⟨C, -, hC⟩ := d.exists_loss_lipschitz
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun y' => by simpa [Real.dist_eq] using hC y' y) ?_
  have : Continuous fun y' : Ω → ℝ => C * ∑ i, |y' i - y i| := by fun_prop
  simpa using this.tendsto y

/-- `h_d` is continuous. -/
lemma continuous_maxScore : Continuous d.maxScore := by
  have : d.maxScore = fun y => ∑ i, y i * d.bestPayoff i - d.loss y := funext d.maxScore_eq_sub_loss
  rw [this]
  have := d.continuous_loss
  fun_prop

/-- **Section 3.** A signal `b` settles the decision, that is, some action is optimal after it at
every full-support prior, if and only if all the states that it leaves possible have the same
optimal action. So `U_d` is the set of signals that leave the decision open. -/
theorem UniqueOptimal.notMem_undecidedBeliefs_iff {d : DecisionProblem Ω A} [d.Continuous]
    (hd : d.UniqueOptimal) {b : FinDist Ω} :
    b ∉ d.undecidedBeliefs ↔
      ∃ a, ∀ π : FinDist Ω, FullSupport π → a ∈ d.optimal fun i => π i * b i := by
  classical
  constructor
  · intro hb
    obtain ⟨i₀, hi₀⟩ := b.exists_pmf_pos
    obtain ⟨a, ha⟩ := d.optimalIn_nonempty i₀
    refine ⟨a, fun π _ a' => Finset.sum_le_sum fun i _ => ?_⟩
    rcases (show 0 ≤ b i from b.2.1 i).eq_or_lt with hi | hi
    · simp [← hi]
    · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (π.2.1 i) hi.le)
      refine (hd.sameCell_iff ha).1 ?_ a'
      by_contra h
      exact hb ⟨i₀, i, hi₀, hi, h⟩
  · rintro ⟨a, ha⟩ ⟨i, j, hi, hj, hij⟩
    -- let the prior concentrate on a state `k` that `b` leaves possible
    have key : ∀ k, 0 < b k → a ∈ d.optimalIn k := fun k hk a' => by
      by_contra! hlt
      let g : Ω → ℝ := fun l => d.payoff a' l - d.payoff a l
      have hg : 0 < b k * g k := mul_pos hk (sub_pos.2 hlt)
      obtain ⟨N, hN⟩ := exists_nat_gt ((-∑ l, b l * g l) / (b k * g k))
      let w : Ω → ℝ := fun l => 1 + if l = k then (N : ℝ) else 0
      have hw : ∀ l, 0 < w l := fun l => by positivity
      have hW : 0 < ∑ l, w l := Finset.sum_pos (fun l _ => hw l) ⟨k, Finset.mem_univ k⟩
      have h := ha ⟨fun l => w l / ∑ l, w l, fun l => (div_pos (hw l) hW).le, by
        rw [← Finset.sum_div, div_self hW.ne']⟩ (fun l => div_pos (hw l) hW) a'
      have h1 : ∑ l, w l * b l * g l ≤ 0 := by
        have h2 : ∑ l, w l / (∑ l, w l) * b l * g l ≤ 0 := by
          simp only [g, mul_sub, Finset.sum_sub_distrib]
          exact sub_nonpos.2 h
        have h3 : ∑ l, w l * b l * g l = (∑ l, w l) * ∑ l, w l / (∑ l, w l) * b l * g l := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by field_simp
        rw [h3]
        exact mul_nonpos_of_nonneg_of_nonpos hW.le h2
      have h4 : ∑ l, w l * b l * g l = ∑ l, b l * g l + N * (b k * g k) := by
        simp only [w, add_mul, one_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc]
      rw [div_lt_iff₀ hg] at hN
      linarith
    exact hij ⟨a, key i hi, key j hj⟩

end Weights

end MathEconLib.Information.DecisionProblem
