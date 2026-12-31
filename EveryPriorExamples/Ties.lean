/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.EqualValues.PosteriorPayoffs
public import EveryPriorExamples.MedicalTests

/-!
# Ties in known states, and unbounded losses

## Main statements

* `Ties.jointSets_ruleOut` (**Example S1**, second paragraph): every collection `𝒮` of sets of at
  least two states is the collection of the sets on which the optimized payoff of some decision
  problem depends jointly.
* `Ties.univ_notMem_jointSets_pairProblem`, `Ties.sameValue_pairProblem` (**Example S1**): the
  problem of guessing which of two states is the true one, for each pair out of three states. No
  action is optimal in two known states, yet the two experiments in Example 4, which are not
  equivalent, have the same value at every prior.
* `Ties.value_guessUntilFound`, `Ties.sameValue_guessUntilFound`: the same holds for the expected
  number of guesses needed to find the state.
* `Unbounded.univ_mem_jointSets`, `Unbounded.not_blackwellEquiv` (**Example S3**): with two states
  and the payoff `v(p) = -2 √(p₁ p₂)`, which is Hölder continuous of exponent `1/2 = 1 - 1/n`, two
  experiments that are not equivalent have the same value at every prior, although `v` depends
  jointly on the two states. So the condition on the exponent in Proposition S1 cannot be dropped.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section S.1.
-/

@[expose] public section

open MeasureTheory Filter Topology MathEconLib.Probability
open scoped ENNReal NNReal

namespace MathEconLibExamples.Information

open MathEconLib.Information

namespace Ties

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ### Ruling out a state in each set -/

/-- Choose a state in `S` to rule out, and lose one if it is the true state. -/
def ruleOutOne (S : Finset Ω) : DecisionProblem Ω S where
  payoff a i := if (a : Ω) = i then -1 else 0

private lemma maxScore_ruleOutOne (S : Finset Ω) [hS : Nonempty S] (y : Ω → ℝ) :
    (ruleOutOne S).maxScore y = -S.inf' (Finset.nonempty_coe_sort.1 hS) y := by
  let : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  have hs : ∀ a : S, (ruleOutOne S).score y a = -y a := fun a => by
    change ∑ i, y i * (if (a : Ω) = i then -1 else 0) = -y a
    simp
  refine le_antisymm ((ruleOutOne S).maxScore_le fun a => ?_) ?_
  · rw [hs a, neg_le_neg_iff]
    exact Finset.inf'_le _ a.2
  · obtain ⟨i, hi, h⟩ := S.exists_mem_eq_inf' (Finset.nonempty_coe_sort.1 hS) y
    rw [h, ← hs ⟨i, hi⟩]
    exact (ruleOutOne S).score_le_maxScore y _

variable (𝒮 : Finset (Finset Ω))

/-- For each `S` in the collection, choose a state in `S` to rule out, independently of the other
choices, and lose one if it is the true state. -/
def ruleOut : DecisionProblem Ω (∀ S : 𝒮, (S : Finset Ω)) :=
  DecisionProblem.sum fun S : 𝒮 => ruleOutOne (S : Finset Ω)

omit [Fintype Ω] in
/-- The joint part of `min_{i ∈ S} y_i` on another set vanishes. -/
private lemma interaction_inf' {S : Finset Ω} (hS : S.Nonempty) {T : Finset Ω} (hST : S ≠ T)
    {y : Ω → ℝ} (hy : ∀ i, 0 ≤ y i) : interaction (S.inf' hS) T y = 0 := by
  by_cases hsub : S ⊆ T
  · -- a coordinate outside `S` cancels
    obtain ⟨j, hjT, hjS⟩ : ∃ j ∈ T, j ∉ S := by
      by_contra! h; exact hST (hsub.antisymm h)
    rw [interaction_eq_sum_erase _ hjT]
    refine Finset.sum_eq_zero fun R _ => ?_
    rw [Finset.inf'_congr hS rfl fun i hi => ?_, sub_self, mul_zero]
    have : i ≠ j := fun h => hjS (h ▸ hi)
    simp [Set.indicator, this]
  · -- all restrictions vanish
    refine Finset.sum_eq_zero fun R hR => ?_
    obtain ⟨i, hi, hiT⟩ := Finset.not_subset.1 hsub
    have hiR : i ∉ R := fun h => hiT (Finset.mem_powerset.1 hR h)
    have h1 : S.inf' hS (Set.indicator ↑R y) = 0 := by
      refine le_antisymm ((Finset.inf'_le _ hi).trans_eq (by simp [Set.indicator, hiR])) ?_
      exact Finset.le_inf' _ _ fun k _ => Set.indicator_nonneg (fun i _ => hy i) k
    rw [h1, mul_zero]

omit [Fintype Ω] in
/-- The joint part of `min_{i ∈ S} y_i` on `S` is the function itself. -/
private lemma interaction_inf'_self {S : Finset Ω} (hS : S.Nonempty) {y : Ω → ℝ}
    (hy : ∀ i, 0 ≤ y i) :
    interaction (S.inf' hS) S y = S.inf' hS y := by
  rw [interaction, Finset.sum_eq_single S]
  · simp only [Finset.sdiff_self, Finset.card_empty, pow_zero, one_mul]
    exact Finset.inf'_congr hS rfl fun i hi => by simp [Set.indicator, hi]
  · intro R hR hne
    obtain ⟨i, hi, hiR⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.2 ⟨Finset.mem_powerset.1 hR, hne⟩)
    have h1 : S.inf' hS (Set.indicator ↑R y) = 0 := by
      refine le_antisymm ((Finset.inf'_le _ hi).trans_eq (by simp [Set.indicator, hiR])) ?_
      exact Finset.le_inf' _ _ fun k _ => Set.indicator_nonneg (fun i _ => hy i) k
    rw [h1, mul_zero]
  · intro h; exact absurd (Finset.mem_powerset_self S) h

/-- Every collection of sets of at least two states can occur as `𝓘(v)` for the optimized payoff
`v = h_d` of a decision problem. -/
theorem jointSets_ruleOut [Nonempty Ω] (h𝒮 : ∀ S ∈ 𝒮, 2 ≤ S.card) :
    jointSets (fun b => (ruleOut 𝒮).maxScore b) = (𝒮 : Set (Finset Ω)) := by
  let : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  have hne : ∀ S : 𝒮, (S : Finset Ω).Nonempty := fun S =>
    Finset.card_pos.1 (two_pos.trans_le (h𝒮 S S.2))
  have : ∀ S : 𝒮, Nonempty (S : Finset Ω) := fun S => (hne S).to_subtype
  have h1 : ∀ T : Finset Ω, ∀ y ∈ Set.Ici 0,
      interaction (homExt fun b => (ruleOut 𝒮).maxScore b) T y
        = -∑ S : 𝒮, interaction ((S : Finset Ω).inf' (hne S)) T y := by
    intro T y hy
    simp only [interaction]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [homExt_eq (fun t ht y _ => (ruleOut 𝒮).maxScore_smul ht y) (Set.indicator_nonneg fun i _ =>
      hy i), ruleOut,
      DecisionProblem.maxScore_sum, ← Finset.mul_sum, ← mul_neg, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun S _ => maxScore_ruleOutOne _ _)
  ext T
  constructor
  · rintro ⟨-, y, hy, hT⟩
    by_contra hmem
    refine hT ?_
    rw [h1 T y hy, neg_eq_zero]
    exact Finset.sum_eq_zero fun S _ => interaction_inf' (hne S)
      (fun h => hmem (by rw [← h]; exact S.2)) hy
  · intro hT
    refine ⟨h𝒮 T hT, fun _ => 1, fun _ => zero_le_one, ?_⟩
    rw [h1 T _ fun _ => zero_le_one, neg_ne_zero, Finset.sum_eq_single ⟨T, hT⟩]
    · rw [interaction_inf'_self _ fun _ => zero_le_one]
      simp
    · intro S _ hS
      exact interaction_inf' (hne S) (fun h => hS (Subtype.ext h)) fun _ => zero_le_one
    · simp

/-! ### Guessing one of two states out of three -/

/-- Guess one of the states in `S`, and earn one if the guess is correct. -/
def pickOne (S : Finset Ω) : DecisionProblem Ω S where
  payoff a i := if (a : Ω) = i then 1 else 0

private lemma maxScore_pickOne (S : Finset Ω) [hS : Nonempty S] (y : Ω → ℝ) :
    (pickOne S).maxScore y = S.sup' (Finset.nonempty_coe_sort.1 hS) y := by
  let : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  have hs : ∀ a : S, (pickOne S).score y a = y a := fun a => by
    change ∑ i, y i * (if (a : Ω) = i then 1 else 0) = y a
    simp
  refine le_antisymm ((pickOne S).maxScore_le fun a => ?_) ?_
  · rw [hs a]; exact Finset.le_sup' _ a.2
  · obtain ⟨i, hi, h⟩ := S.exists_mem_eq_sup' (Finset.nonempty_coe_sort.1 hS) y
    rw [h, ← hs ⟨i, hi⟩]
    exact (pickOne S).score_le_maxScore y _

omit [Fintype Ω] in
private lemma eq_of_mem_optimalIn_pickOne {S : Finset Ω} {a : S} {i : Ω} (hi : i ∈ S)
    (ha : a ∈ (pickOne S).optimalIn i) : (a : Ω) = i := by
  by_contra hne
  have h2 := ha ⟨i, hi⟩
  simp only [pickOne, ite_eq_left, ite_eq_right hne] at h2
  linarith

/-- The three pairs of states. -/
def pairs : Fin 3 → Finset (Fin 3) := ![{0, 1}, {0, 2}, {1, 2}]

instance (k : Fin 3) : Nonempty (pairs k) := by
  fin_cases k
  exacts [⟨⟨0, by simp [pairs]⟩⟩, ⟨⟨0, by simp [pairs]⟩⟩, ⟨⟨1, by simp [pairs]⟩⟩]

/-- For each pair of states, pick one of the two, and earn one if the pair contains the true state
and the guess is correct. -/
def pairProblem : DecisionProblem (Fin 3) (∀ k, pairs k) :=
  DecisionProblem.sum fun k => pickOne (pairs k)

/-- `h(y) = ∑_{i < j} max {y_i, y_j}`. -/
private lemma maxScore_pairProblem (y : Fin 3 → ℝ) :
    pairProblem.maxScore y = max (y 0) (y 1) + max (y 0) (y 2) + max (y 1) (y 2) := by
  rw [pairProblem, DecisionProblem.maxScore_sum, Fin.sum_univ_three, maxScore_pickOne,
    maxScore_pickOne, maxScore_pickOne]
  simp only [pairs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_insert
    (Finset.singleton_nonempty _), Finset.sup'_insert (Finset.singleton_nonempty _)]
  simp only [Finset.sup'_singleton]

/-- No action is optimal in two known states. -/
lemma not_sameCell_pairProblem {i j : Fin 3} (hij : i ≠ j) : ¬ pairProblem.SameCell i j := by
  rintro ⟨a, hi, hj⟩
  replace hi := (DecisionProblem.mem_optimalIn_sum fun k => pickOne (pairs k)).1 hi
  replace hj := (DecisionProblem.mem_optimalIn_sum fun k => pickOne (pairs k)).1 hj
  -- the pair that consists of `i` and `j`
  have h : ∀ i j : Fin 3, i ≠ j → ∃ k, i ∈ pairs k ∧ j ∈ pairs k := by decide
  obtain ⟨k, hik, hjk⟩ := h i j hij
  exact hij ((eq_of_mem_optimalIn_pickOne hik (hi k)).symm.trans
    (eq_of_mem_optimalIn_pickOne hjk (hj k)))

/-- The three-way difference is zero: value only depends on what an experiment says if the state is
one of two. -/
lemma univ_notMem_jointSets_pairProblem :
    (Finset.univ : Finset (Fin 3)) ∉ jointSets fun b => pairProblem.maxScore b := by
  rintro ⟨-, y, hy, hne⟩
  refine hne ?_
  have h1 : ∀ T : Finset (Fin 3), homExt (fun b => pairProblem.maxScore b) (Set.indicator ↑T y)
      = pairProblem.maxScore (Set.indicator ↑T y) := fun T =>
    homExt_eq (fun t ht y _ => pairProblem.maxScore_smul ht y)
      (Set.indicator_nonneg fun i _ => hy i)
  have hps : (Finset.univ : Finset (Fin 3)).powerset
      = {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have h0 : 0 ≤ y 0 := hy 0
  have h1' : 0 ≤ y 1 := hy 1
  have h2 : 0 ≤ y 2 := hy 2
  simp only [interaction, h1, hps]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  rw [show ((Finset.univ : Finset (Fin 3)) \ ∅).card = 3 by decide,
    show ((Finset.univ : Finset (Fin 3)) \ {0}).card = 2 by decide,
    show ((Finset.univ : Finset (Fin 3)) \ {1}).card = 2 by decide,
    show ((Finset.univ : Finset (Fin 3)) \ {2}).card = 2 by decide,
    show ((Finset.univ : Finset (Fin 3)) \ {0, 1}).card = 1 by decide,
    show ((Finset.univ : Finset (Fin 3)) \ {0, 2}).card = 1 by decide,
    show ((Finset.univ : Finset (Fin 3)) \ {1, 2}).card = 1 by decide,
    show ((Finset.univ : Finset (Fin 3)) \ {0, 1, 2}).card = 0 by decide]
  simp only [maxScore_pairProblem]
  simp [Set.indicator, h0, h1', h2]
  ring

/-- Both experiments in Example 4 have the same value in this problem at every prior. -/
theorem sameValue_pairProblem : ThirdAction.P ∼[pairProblem] ThirdAction.Q := by
  intro π _
  have h0 : 0 ≤ π 0 := π.2.1 0
  have h1 : 0 ≤ π 1 := π.2.1 1
  have h2 : 0 ≤ π 2 := π.2.1 2
  rw [ThirdAction.P, ThirdAction.Q, Experiment.value_ofMatrix, Experiment.value_ofMatrix]
  simp only [maxScore_pairProblem, ThirdAction.matrixP, ThirdAction.matrixQ,
    Fin.sum_univ_succ]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_succ, add_zero, mul_zero]
  simp only [← max_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num [h0, h1, h2]
  ring

/-- The two experiments in Example 4 are not equivalent, so equal values at every prior in a
problem with ties do not identify the experiment, although no action is optimal in two known
states. -/
theorem not_blackwellEquiv : ¬ ThirdAction.P ∼ᴮ ThirdAction.Q := fun h =>
  ThirdAction.value_g_P_lt_value_g_Q.ne (h.value_eq ThirdAction.g FinDist.uniform)

/-! ### Guessing until the state is found -/

/-- Guess until the state is found, if each guess costs one. An action is an order in which to guess
the states: state `i` is guess number `σ i + 1`. -/
def guessUntilFound : DecisionProblem (Fin 3) {σ : Fin 3 → Fin 3 // Function.Injective σ} where
  payoff σ i := -((σ.1 i : ℕ) + 1 : ℝ)

instance : Nonempty {σ : Fin 3 → Fin 3 // Function.Injective σ} := ⟨⟨id, Function.injective_id⟩⟩

/-- Up to a constant, this is the payoff in the problem with the three pairs. -/
private lemma maxScore_guessUntilFound (y : Fin 3 → ℝ) :
    guessUntilFound.maxScore y = pairProblem.maxScore y - 3 * ∑ i, y i := by
  have hs : ∀ σ : {σ : Fin 3 → Fin 3 // Function.Injective σ}, guessUntilFound.score y σ
      = -(y 0 * ((σ.1 0 : ℕ) + 1) + y 1 * ((σ.1 1 : ℕ) + 1)
        + y 2 * ((σ.1 2 : ℕ) + 1)) := fun σ => by
    change ∑ i, y i * -((σ.1 i : ℕ) + 1 : ℝ) = _
    rw [Fin.sum_univ_three]
    ring
  rw [maxScore_pairProblem, Fin.sum_univ_three]
  apply le_antisymm
  · refine guessUntilFound.maxScore_le fun σ => ?_
    rw [hs]
    have a1 := le_max_left (y 0) (y 1)
    have a2 := le_max_right (y 0) (y 1)
    have a3 := le_max_left (y 0) (y 2)
    have a4 := le_max_right (y 0) (y 2)
    have a5 := le_max_left (y 1) (y 2)
    have a6 := le_max_right (y 1) (y 2)
    have h : ∀ σ : Fin 3 → Fin 3, Function.Injective σ → (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨
        (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨
        (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨
        (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by decide
    rcases h σ.1 σ.2 with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ |
      ⟨e0, e1, e2⟩ <;> rw [e0, e1, e2] <;> norm_num <;> linarith
  · have h : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ σ 0 = a ∧ σ 1 = b ∧ σ 2 = c := by decide
    have hge : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        -(y 0 * ((a : ℕ) + 1) + y 1 * ((b : ℕ) + 1) + y 2 * ((c : ℕ) + 1))
          ≤ guessUntilFound.maxScore y :=
      fun a b c h1 h2 h3 => by
        obtain ⟨σ, hσ, rfl, rfl, rfl⟩ := h a b c h1 h2 h3
        exact (hs ⟨σ, hσ⟩).symm.trans_le (guessUntilFound.score_le_maxScore y ⟨σ, hσ⟩)
    have b1 := hge 0 1 2 (by decide) (by decide) (by decide)
    have b2 := hge 0 2 1 (by decide) (by decide) (by decide)
    have b3 := hge 1 0 2 (by decide) (by decide) (by decide)
    have b4 := hge 1 2 0 (by decide) (by decide) (by decide)
    have b5 := hge 2 0 1 (by decide) (by decide) (by decide)
    have b6 := hge 2 1 0 (by decide) (by decide) (by decide)
    norm_num at b1 b2 b3 b4 b5 b6
    rcases le_total (y 0) (y 1) with h1 | h1 <;> rcases le_total (y 0) (y 2) with h2 | h2 <;>
      rcases le_total (y 1) (y 2) with h3 | h3 <;> simp only [h1, h2, h3, max_eq_left,
        max_eq_right] <;> linarith

/-- The value of guessing until the state is found is that of the problem with the three pairs,
minus three. -/
theorem value_guessUntilFound {X : Type*} [MeasurableSpace X] (P : Experiment (Fin 3) X)
    (π : FinDist (Fin 3)) :
    value guessUntilFound P π = value pairProblem P π - 3 := by
  have hP := P.hasDensity_likelihood
  rw [value_eq_integral _ hP, value_eq_integral _ hP]
  simp only [maxScore_guessUntilFound]
  rw [integral_sub (integrable_maxScore _ hP π) ((integrable_finsetSum _ fun i _ =>
    (hP.integrable i).const_mul (π i)).const_mul 3), integral_const_mul,
    integral_finsetSum _ fun i _ => (hP.integrable i).const_mul (π i)]
  simp only [integral_const_mul, hP.integral_eq_one, mul_one]
  have h1 : ∑ i, π i = 1 := π.2.2
  rw [h1, mul_one]

/-- With three states, two experiments that are not equivalent can tie at every prior in the
expected number of guesses needed to find the state. -/
theorem sameValue_guessUntilFound : ThirdAction.P ∼[guessUntilFound] ThirdAction.Q := by
  intro π hπ
  rw [value_guessUntilFound, value_guessUntilFound, sameValue_pairProblem π hπ]

end Ties

/-! ### Unbounded losses -/

namespace Unbounded

/-- The payoff `v(p) = -2 √(p₁ p₂)`. -/
noncomputable def v (b : FinDist (Fin 2)) : ℝ := -2 * √(b 0 * b 1)

private lemma isGreatest_aux {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsGreatest (Set.range fun a : ℝ => s ^ 2 * -Real.exp (-a) + t ^ 2 * -Real.exp a)
      (-2 * (s * t)) := by
  constructor
  · refine ⟨Real.log (s / t), ?_⟩
    simp only
    rw [Real.exp_neg, Real.exp_log (div_pos hs ht)]
    field_simp
    ring
  · rintro _ ⟨a, rfl⟩
    simp only
    have h2 : Real.exp (-a) = Real.exp (-a / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : Real.exp a = Real.exp (a / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h4 : Real.exp (-a / 2) * Real.exp (a / 2) = 1 := by
      rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
    have h5 := sq_nonneg (s * Real.exp (-a / 2) - t * Real.exp (a / 2))
    have h6 : s * t * (Real.exp (-a / 2) * Real.exp (a / 2)) = s * t := by rw [h4, mul_one]
    rw [h2, h3]
    nlinarith

/-- `v(p)` is the largest expected payoff if action `a` pays `-exp (-a)` in the first state and
`-exp a` in the second, for a belief in the interior. -/
lemma isGreatest_v {b : FinDist (Fin 2)} (h0 : 0 < b 0) (h1 : 0 < b 1) :
    IsGreatest (Set.range fun a : ℝ => b 0 * -Real.exp (-a) + b 1 * -Real.exp a) (v b) := by
  have h := isGreatest_aux (Real.sqrt_pos.2 h0) (Real.sqrt_pos.2 h1)
  rwa [Real.sq_sqrt h0.le, Real.sq_sqrt h1.le, ← Real.sqrt_mul h0.le] at h

private lemma continuous_v : Continuous v :=
  continuous_const.mul (((FinDist.continuous_apply 0).mul (FinDist.continuous_apply 1)).sqrt)

private lemma homExt_v {y : Fin 2 → ℝ} (hy : y ∈ Set.Ici 0) :
    homExt v y = -2 * √(y 0 * y 1) :=
  homExt_eq (f := fun y => -2 * √(y 0 * y 1)) (fun t ht y _ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show t * y 0 * (t * y 1) = t ^ 2 * (y 0 * y 1) by ring, Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq ht]
    ring) hy

/-- `v` is Hölder continuous of exponent `1/2`, the excluded threshold `1 - 1/n`. -/
lemma holderWith_v : HolderWith 4 (1 / 2) v := by
  have key : ∀ x z : ℝ, 0 ≤ x → 0 ≤ z → |√x - √z| ≤ √|x - z| := by
    intro x z hx hz
    refine Real.abs_le_sqrt ?_
    have h1 := Real.sq_sqrt hx
    have h2 := Real.sq_sqrt hz
    have h3 := Real.sqrt_nonneg x
    have h4 := Real.sqrt_nonneg z
    rcases le_total x z with h | h
    · rw [abs_of_nonpos (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) h3]
    · rw [abs_of_nonneg (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) h4]
  intro b b'
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]
  rw [show ((4 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd : ∀ i, |b i - b' i| ≤ dist b b' := fun i => dist_le_pi_dist (b : Fin 2 → ℝ) b' i
  have hb : ∀ (b : FinDist (Fin 2)) i, 0 ≤ b i := fun b i => b.2.1 i
  have h1 : |b 0 * b 1 - b' 0 * b' 1| ≤ 2 * dist b b' := by
    have e : b 0 * b 1 - b' 0 * b' 1 = b 0 * (b 1 - b' 1) + (b 0 - b' 0) * b' 1 := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hb b 0), abs_of_nonneg (hb b' 1)]
    have h0 : b 0 ≤ 1 := b.pmf_le_one 0
    have h1 : b' 1 ≤ 1 := b'.pmf_le_one 1
    nlinarith [mul_le_mul h0 (hd 1) (abs_nonneg _) zero_le_one,
      mul_le_mul (hd 0) h1 (hb b' 1) dist_nonneg]
  have h2 := key _ _ (mul_nonneg (hb b 0) (hb b 1)) (mul_nonneg (hb b' 0) (hb b' 1))
  have h3 : √|b 0 * b 1 - b' 0 * b' 1| ≤ 2 * √(dist b b') := by
    refine (Real.sqrt_le_sqrt (h1.trans (by linarith [dist_nonneg (x := b) (y := b')] :
      2 * dist b b' ≤ 2 ^ 2 * dist b b'))).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h4 : dist b b' ^ (((1 / 2 : ℝ≥0) : ℝ)) = √(dist b b') := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [h4, Real.dist_eq, v, v, ← mul_sub, abs_mul]
  rw [show |(-2 : ℝ)| = 2 by norm_num]
  linarith

/-- `v` depends jointly on the two states. -/
lemma univ_mem_jointSets : (Finset.univ : Finset (Fin 2)) ∈ jointSets v := by
  refine ⟨by simp, fun _ => 1, fun _ => zero_le_one, ?_⟩
  have hps : (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  let e (T : Finset (Fin 2)) : Fin 2 → ℝ := Set.indicator ↑T fun _ => 1
  have h1 : ∀ T, homExt v (e T) = -2 * √(e T 0 * e T 1) := fun T =>
    homExt_v (Set.indicator_nonneg fun _ _ => zero_le_one)
  change ∑ T ∈ _, _ * homExt v (e T) ≠ 0
  simp only [h1, hps]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [e]

/-- The likelihoods of the experiment that reveals the state with probability one half. -/
noncomputable def matrixP : Fin 3 → Fin 2 → ℝ := ![![1/2, 1/2], ![1/2, 0], ![0, 1/2]]

/-- The symmetric error probability `(2 - √3) / 4`. -/
noncomputable def err : ℝ := (2 - √3) / 4

/-- The likelihoods of the experiment that reports the state with this error probability. -/
noncomputable def matrixQ : Fin 2 → Fin 2 → ℝ := ![![1 - err, err], ![err, 1 - err]]

private lemma sqrt_three : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)

private lemma sqrt_three_bounds : 1 < √3 ∧ √3 < (2 : ℝ) := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma err_pos : 0 < err := by have := sqrt_three_bounds; unfold err; linarith

private lemma err_lt : err < 1 / 4 := by have := sqrt_three_bounds; unfold err; linarith

private lemma matrixP_nonneg (x i) : 0 ≤ matrixP x i := by
  fin_cases x <;> fin_cases i <;> norm_num [matrixP]

private lemma matrixP_sum (i) : ∑ x, matrixP x i = 1 := by
  fin_cases i <;> norm_num [matrixP, Fin.sum_univ_succ]

private lemma matrixQ_nonneg (x i) : 0 ≤ matrixQ x i := by
  have := err_pos; have := err_lt
  fin_cases x <;> fin_cases i <;> simp [matrixQ] <;> linarith

private lemma matrixQ_sum (i) : ∑ x, matrixQ x i = 1 := by
  fin_cases i <;> simp [matrixQ, Fin.sum_univ_succ]

/-- The experiment that reveals the state with probability one half and is silent otherwise. -/
noncomputable def P : Experiment (Fin 2) (Fin 3) :=
  Experiment.ofMatrix matrixP (by exact matrixP_nonneg) (by exact matrixP_sum)

/-- The experiment that reports the state with error probability `(2 - √3) / 4`. -/
noncomputable def Q : Experiment (Fin 2) (Fin 2) :=
  Experiment.ofMatrix matrixQ (by exact matrixQ_nonneg) (by exact matrixQ_sum)

private lemma posteriorValue_P (π : FinDist (Fin 2)) : posteriorValue v P π = -√(π 0 * π 1) := by
  rw [P, posteriorValue_ofMatrix continuous_v, Finset.sum_congr rfl fun x _ =>
    homExt_v (y := fun i => π i * matrixP x i) fun i =>
      mul_nonneg (π.2.1 i) (matrixP_nonneg x i)]
  simp only [Fin.sum_univ_succ, matrixP, Finset.univ_eq_empty, Finset.sum_empty,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
    zero_mul, Real.sqrt_zero, Matrix.cons_val_succ, add_zero]
  rw [show π 0 * (1 / 2) * (π 1 * (1 / 2)) = (1 / 2 : ℝ) ^ 2 * (π 0 * π 1) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

private lemma posteriorValue_Q (π : FinDist (Fin 2)) : posteriorValue v Q π = -√(π 0 * π 1) := by
  have he : (1 - err) * err = (1 / 4) ^ 2 := by
    have := sqrt_three; unfold err; nlinarith
  rw [Q, posteriorValue_ofMatrix continuous_v, Finset.sum_congr rfl fun x _ =>
    homExt_v (y := fun i => π i * matrixQ x i) fun i =>
      mul_nonneg (π.2.1 i) (matrixQ_nonneg x i)]
  simp only [Fin.sum_univ_two, matrixQ, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show π 0 * (1 - err) * (π 1 * err) = ((1 - err) * err) * (π 0 * π 1) by ring,
    show π 0 * err * (π 1 * (1 - err)) = ((1 - err) * err) * (π 0 * π 1) by ring, he,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- The two experiments have the same value at every prior. -/
theorem samePosteriorValue : SamePosteriorValue v P Q := fun π _ => by
  rw [posteriorValue_P, posteriorValue_Q]

/-- The two experiments are not equivalent: only the first ever reveals the state. -/
theorem not_blackwellEquiv : ¬ P ∼ᴮ Q := by
  intro h
  have h1 := h.value_eq (DecisionProblem.guess (Fin 2)) FinDist.uniform
  have hh : ∀ y : Fin 2 → ℝ, (DecisionProblem.guess (Fin 2)).maxScore y = max (y 0) (y 1) := by
    intro y
    have hs : ∀ a : Fin 2, (DecisionProblem.guess (Fin 2)).score y a = y a := fun a => by
      change ∑ i, y i * (if a = i then 1 else 0) = y a
      simp
    refine le_antisymm ((DecisionProblem.guess (Fin 2)).maxScore_le fun a => ?_) (max_le ?_ ?_)
    · rw [hs a]; fin_cases a
      exacts [le_max_left _ _, le_max_right _ _]
    · rw [← hs 0]; exact DecisionProblem.score_le_maxScore _ _ _
    · rw [← hs 1]; exact DecisionProblem.score_le_maxScore _ _ _
  have hu : ∀ i : Fin 2, (FinDist.uniform : FinDist (Fin 2)) i = 1 / 2 := fun i => by
    simp [FinDist.uniform_apply]
  have := err_pos; have h4 := err_lt
  rw [P, Q, Experiment.value_ofMatrix, Experiment.value_ofMatrix] at h1
  simp only [hh, hu, Fin.sum_univ_succ, matrixP, matrixQ, Finset.univ_eq_empty,
    Finset.sum_empty,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Matrix.cons_val_succ, add_zero] at h1
  rw [max_eq_left (by linarith : 1 / 2 * err ≤ 1 / 2 * (1 - err)),
    max_eq_right (by linarith : 1 / 2 * err ≤ 1 / 2 * (1 - err))] at h1
  norm_num at h1
  linarith

end Unbounded

end MathEconLibExamples.Information
