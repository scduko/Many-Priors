/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Comparison
public import EveryPrior.ForMathlib.CompactOrder
public import EveryPrior.ForMathlib.Quantile
public import Mathlib.Order.Interval.Finset.Basic

/-!
# Monotone decisions

The states are linearly ordered.

## Main definitions

* `Experiment.MonotoneLikelihood P`: the monotone likelihood ratio property.
* `DecisionProblem.IsMonotone g`: a higher action that is at least as good as a lower one in some
  state is so in every higher state.
* `DecisionProblem.IsDichotomy d i j`: if only the states `i` and `j` are possible, then `d` is in
  effect a decision between two actions, each of which is best in one of them.

## Main statements

* `rankGE_of_monotone`: **Proposition S5**. If `d` is a dichotomy for any two neighboring states,
  then for experiments with the monotone likelihood ratio property, the ranking in `d` implies the
  ranking in every monotone problem.
* `isDichotomy_guess`: guessing the state satisfies the condition on `d`, whatever the positive
  payoff from a correct guess in each state.

## Implementation notes

The theorem allows any compact metrizable linearly ordered action space with closed order,
including the compact subsets of the real line used in the paper.

As in the paper, we transform a signal of `P` in each state into a signal of `Q` by matching
quantiles. Atoms are split by an independent uniform draw.

MathEconLib's `LikelihoodRatioLEOn` compares two densities on ordered signals. Here the signals may
be in any space, and only their labels are ordered. `DecisionProblem.IsMonotone` is the part of
MathEconLib's `ComparativeStatics.SingleCrossing` that concerns weak preferences.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Remark 5, Section S.3.3 and Proposition S5.
* Erich L. Lehmann (1988), *Comparing Location Experiments*, Annals of Statistics **16**(2),
  521–533. [DOI: 10.1214/aos/1176350818](https://doi.org/10.1214/aos/1176350818).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace MathEconLib.Probability
  unitInterval

namespace MathEconLib.Information

variable {Ω A B X Y : Type*} [Fintype Ω] [LinearOrder Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- The monotone likelihood ratio property: signals can be labeled by real numbers `φ x` such that
`b_i(x') b_j(x) ≤ b_i(x) b_j(x')` for `i < j`, whenever `x'` has a higher label than `x`. If
different signals may have the same label, then their likelihoods have to be proportional, which is
the inequality for `φ x = φ x'`. A null set of signals is disregarded. -/
def Experiment.MonotoneLikelihood (P : Experiment Ω X) : Prop :=
  ∃ φ : X → ℝ, Measurable φ ∧ ∃ S : Set X, (∀ᵐ x ∂P.sumLaw, x ∈ S) ∧
    ∀ x ∈ S, ∀ x' ∈ S, φ x ≤ φ x' → ∀ i j, i < j →
      P.likelihood x' i * P.likelihood x j ≤ P.likelihood x i * P.likelihood x' j

/-- The condition on `d` in Proposition S5: if only the states `i` and `j` are possible, then the
problem is in effect a decision between two actions, each of which is best in one of them. -/
def DecisionProblem.IsDichotomy {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (d : DecisionProblem Ω A)
    (i j : Ω) : Prop :=
  ∃ c > 0, ∃ c' > 0, ∀ y y' : ℝ, 0 ≤ y → 0 ≤ y' →
    d.loss (Pi.single i y + Pi.single j y') = min (c * y) (c' * y')

/-- A monotone problem: if a higher action is at least as good as a lower one in some state, then it
is so in every higher state. -/
def DecisionProblem.IsMonotone [LT A] (g : DecisionProblem Ω A) : Prop :=
  ∀ a a', a < a' → ∀ i j, i < j → g.payoff a i ≤ g.payoff a' i → g.payoff a j ≤ g.payoff a' j

namespace MonotoneDecision

/-! ### Optimal choices under `Q` are monotone -/

/-- If the payoff difference changes sign at most once, from negative to nonnegative, and is
nonnegative on average, then it is so after a higher signal. -/
private lemma single_crossing {p q δ : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp0 : ∃ i, 0 < p i) (hpq : ∀ i j, i < j → q i * p j ≤ p i * q j)
    (hδ : ∀ i j, i < j → 0 ≤ δ i → 0 ≤ δ j) (h : 0 ≤ ∑ i, p i * δ i) : 0 ≤ ∑ i, q i * δ i := by
  classical
  have hsplit : ∀ r : Ω → ℝ, ∑ i, r i * δ i
      = ∑ j with 0 ≤ δ j, r j * δ j - ∑ i with ¬ 0 ≤ δ i, r i * -δ i := fun r => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ δ i)]
    simp [Finset.sum_neg_distrib]
  have hlt : ∀ i j, ¬ 0 ≤ δ i → 0 ≤ δ j → i < j := fun i j hi hj => by
    refine lt_of_not_ge fun hji => hi ?_
    rcases hji.eq_or_lt with rfl | h
    exacts [hj, hδ j i h hj]
  have hneg : ∀ r : Ω → ℝ, (∀ i, 0 ≤ r i) → 0 ≤ ∑ i with ¬ 0 ≤ δ i, r i * -δ i := fun r hr =>
    Finset.sum_nonneg fun i hi => mul_nonneg (hr i) (by
      have := not_le.1 (Finset.mem_filter.1 hi).2; linarith)
  have hposs : 0 ≤ ∑ j with 0 ≤ δ j, q j * δ j :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hq i) (Finset.mem_filter.1 hi).2
  rw [hsplit] at h ⊢
  have key : (∑ i with ¬ 0 ≤ δ i, q i * -δ i) * ∑ j with 0 ≤ δ j, p j * δ j
      ≤ (∑ i with ¬ 0 ≤ δ i, p i * -δ i) * ∑ j with 0 ≤ δ j, q j * δ j := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have hi' := (Finset.mem_filter.1 hi).2
    have hj' := (Finset.mem_filter.1 hj).2
    have h1 := hpq i j (hlt i j hi' hj')
    have h2 : 0 ≤ -δ i * δ j := mul_nonneg (by linarith [not_le.1 hi']) hj'
    calc q i * -δ i * (p j * δ j) = q i * p j * (-δ i * δ j) := by ring
      _ ≤ p i * q j * (-δ i * δ j) := mul_le_mul_of_nonneg_right h1 h2
      _ = p i * -δ i * (q j * δ j) := by ring
  rcases (hneg p hp).eq_or_lt with h0 | h0
  · -- the lower signal rules out every state with a negative payoff difference
    have hz : ∀ i, ¬ 0 ≤ δ i → p i = 0 := fun i hi => by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg (hp i) (by
        have := not_le.1 (Finset.mem_filter.1 hi).2; linarith))).1 h0.symm i
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd (by linarith : 0 ≤ δ i) hi
    obtain ⟨j, hj⟩ := hp0
    have hj' : 0 ≤ δ j := by_contra fun hj' => hj.ne' (hz j hj')
    have h1 : ∑ i with ¬ 0 ≤ δ i, q i * -δ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := (Finset.mem_filter.1 hi).2
      have h2 := hpq i j (hlt i j hi' hj')
      rw [hz i hi', zero_mul] at h2
      have h3 : q i = 0 := le_antisymm (nonpos_of_mul_nonpos_left h2 hj) (hq i)
      rw [h3, zero_mul]
    rw [h1, sub_zero]; exact hposs
  · have h1 := (mul_le_mul_of_nonneg_left (sub_nonneg.1 h) (hneg q hq)).trans key
    rw [mul_comm] at h1
    exact sub_nonneg.2 (le_of_mul_le_mul_left h1 h0)

/-- In a monotone problem there is a nondecreasing measurable function of the label of the signal
that is an optimal choice after almost every signal. -/
private lemma exists_monotone_choice [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B]
    [MeasurableSpace B] [BorelSpace B] [Nonempty B] [LinearOrder B] [OrderClosedTopology B]
    {g : DecisionProblem Ω B} [g.Continuous] (hg : g.IsMonotone) {Z : Type*} (S : Set Z)
    (ψ : Z → ℝ) (y : Z → Ω → ℝ) (hy0 : ∀ z i, 0 ≤ y z i) (hy1 : ∀ z ∈ S, ∃ i, 0 < y z i)
    (hy : ∀ z ∈ S, ∀ z' ∈ S, ψ z ≤ ψ z' → ∀ i j, i < j → y z' i * y z j ≤ y z i * y z' j) :
    ∃ α : ℝ → B, Measurable α ∧ Monotone α ∧
      ∀ z ∈ S, g.score (y z) (α (ψ z)) = g.maxScore (y z) := by
  -- the largest optimal action
  have h1 : ∀ z, ∃ a, IsGreatest (g.optimal (y z)) a := by
    intro z
    have hcl : IsClosed (g.optimal (y z)) := by
      rw [DecisionProblem.optimal, Set.ofPred_forall]
      exact isClosed_iInter fun a' => isClosed_le continuous_const (g.continuous_score _)
    obtain ⟨a, ha⟩ := g.exists_score_eq_maxScore (y z)
    exact hcl.isCompact.exists_isGreatest ⟨a, g.mem_optimal_iff.2 ha⟩
  choose c hc using h1
  have hmono : ∀ z ∈ S, ∀ z' ∈ S, ψ z ≤ ψ z' → c z ≤ c z' := by
    intro z hz z' hz' hle
    by_contra! hlt
    have h2 : ∀ w, ∑ i, w i * (g.payoff (c z) i - g.payoff (c z') i)
        = g.score w (c z) - g.score w (c z') := fun w => by
      simp only [DecisionProblem.score, mul_sub, Finset.sum_sub_distrib]
    have h3 := single_crossing (δ := fun i => g.payoff (c z) i - g.payoff (c z') i) (hy0 z)
      (hy0 z') (hy1 z hz) (hy z hz z' hz' hle) (fun i j hij h =>
        sub_nonneg.2 (hg _ _ hlt i j hij (sub_nonneg.1 h)))
      ((h2 _).symm ▸ sub_nonneg.2 ((hc z).1 _))
    rw [h2] at h3
    exact ((hc z').2 fun a => ((hc z').1 a).trans (sub_nonneg.1 h3)).not_gt hlt
  -- extend to the real line
  obtain ⟨a₀, -, ha₀⟩ := isCompact_univ.exists_isLeast (Set.univ_nonempty (α := B))
  let V : ℝ → Set B := fun s => insert a₀ {a | ∃ z ∈ S, ψ z ≤ s ∧ c z = a}
  choose α hα using fun s => exists_isLUB_of_compactSpace (s := V s) (Set.insert_nonempty _ _)
  have hαm : Monotone α := fun s t hst => (hα s).mono (hα t) (Set.insert_subset_insert (by
    rintro r ⟨z, hz, hzs, rfl⟩
    exact ⟨z, hz, hzs.trans hst, rfl⟩))
  have := orderTopology_of_compactSpace B
  refine ⟨α, hαm.measurable, hαm, fun z hz => ?_⟩
  have h2 : α (ψ z) = c z := by
    refine (hα _).unique (IsGreatest.isLUB ⟨.inr ⟨z, hz, le_rfl, rfl⟩, ?_⟩)
    rintro r (rfl | ⟨z', hz', hle, rfl⟩)
    · exact ha₀ (Set.mem_univ _)
    · exact hmono z' hz' z hz hle
  rw [h2]
  exact g.mem_optimal_iff.1 (hc z).1

omit [Fintype Ω] in
/-- If the actions `a i` are nonincreasing in the state on a set of states, then one action is at
least as good as `a i` in each of these states `i`. -/
private lemma exists_dominating [Nonempty B] [LinearOrder B] {g : DecisionProblem Ω B}
    (hg : g.IsMonotone) (a : Ω → B) (T : Finset Ω) (ha : ∀ i ∈ T, ∀ j ∈ T, i ≤ j → a j ≤ a i) :
    ∃ b, ∀ i ∈ T, g.payoff (a i) i ≤ g.payoff b i := by
  suffices h : T = ∅ ∨ ∃ k ∈ T, ∀ i ∈ T, g.payoff (a i) i ≤ g.payoff (a k) i by
    rcases h with rfl | ⟨k, -, hk⟩
    exacts [⟨Classical.arbitrary _, by simp⟩, ⟨a k, hk⟩]
  induction T using Finset.induction_on_max with
  | empty => exact .inl rfl
  | insert i T hi ih =>
    right
    rcases ih fun j hj k hk => ha j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
      with rfl | ⟨k, hk, hkT⟩
    · exact ⟨i, Finset.mem_insert_self _ _, by simp⟩
    · by_cases h1 : g.payoff (a i) i ≤ g.payoff (a k) i
      · refine ⟨k, Finset.mem_insert_of_mem hk, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        exacts [h1, hkT j hj]
      · refine ⟨i, Finset.mem_insert_self _ _, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact le_rfl
        have h2 : a i ≤ a k :=
          ha k (Finset.mem_insert_of_mem hk) i (Finset.mem_insert_self _ _) (hi k hk).le
        have h3 : a i < a k := lt_of_le_of_ne h2 fun h => h1 (by rw [h])
        have h4 : g.payoff (a k) j < g.payoff (a i) j :=
          not_le.1 fun h => h1 (hg _ _ h3 j i (hi j hj) h)
        exact (hkT j hj).trans h4.le

/-! ### Distribution functions of the label -/

/-- The weight of a label `r` in the distribution function at `s`, where the atom at `s` has
weight `u`. -/
private noncomputable def thresholdWeight (s : ℝ) (u : I) (r : ℝ) : ℝ :=
  (Set.Iio s).indicator 1 r + u * ({s} : Set ℝ).indicator 1 r

private lemma thresholdWeight_of_lt {s r : ℝ} (u : I) (h : r < s) : thresholdWeight s u r = 1 := by
  simp [thresholdWeight, h, h.ne]

private lemma thresholdWeight_self (s : ℝ) (u : I) : thresholdWeight s u s = u := by
  simp [thresholdWeight]

private lemma thresholdWeight_of_gt {s r : ℝ} (u : I) (h : s < r) : thresholdWeight s u r = 0 := by
  simp [thresholdWeight, h.not_gt, h.ne']

private lemma thresholdWeight_nonneg (s : ℝ) (u : I) (r : ℝ) : 0 ≤ thresholdWeight s u r := by
  rcases lt_trichotomy r s with h | rfl | h
  · rw [thresholdWeight_of_lt u h]; exact zero_le_one
  · rw [thresholdWeight_self]; exact u.2.1
  · rw [thresholdWeight_of_gt u h]

private lemma thresholdWeight_le_one (s : ℝ) (u : I) (r : ℝ) : thresholdWeight s u r ≤ 1 := by
  rcases lt_trichotomy r s with h | rfl | h
  · rw [thresholdWeight_of_lt u h]
  · rw [thresholdWeight_self]; exact u.2.2
  · rw [thresholdWeight_of_gt u h]; exact zero_le_one

private lemma measurable_thresholdWeight (s : ℝ) (u : I) : Measurable (thresholdWeight s u) :=
  (measurable_one.indicator measurableSet_Iio).add
    ((measurable_one.indicator (measurableSet_singleton s)).const_mul _)

variable (P : Experiment Ω X) {φ : X → ℝ}

/-- The distribution function of the label `φ` in state `i`, randomized at atoms. -/
private noncomputable def thresholdProb (φ : X → ℝ) (i : Ω) (s : ℝ) (u : I) : ℝ :=
  lexCdf ((P.law i).map φ) s u

omit [LinearOrder Ω] in
private lemma integrable_thresholdWeight_likelihood (hφ : Measurable φ) (i : Ω) (s : ℝ) (u : I) :
    Integrable (fun y => thresholdWeight s u (φ y) * P.likelihood y i) P.sumLaw := by
  refine (P.hasDensity_likelihood.integrable i).bdd_mul (c := 1)
    ((measurable_thresholdWeight s u).comp hφ).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (thresholdWeight_nonneg _ _ _)]; exact thresholdWeight_le_one _ _ _

omit [LinearOrder Ω] in
private lemma thresholdProb_eq (hφ : Measurable φ) (i : Ω) (s : ℝ) (u : I) :
    thresholdProb P φ i s u = ∫ y, thresholdWeight s u (φ y) * P.likelihood y i ∂P.sumLaw := by
  have h1 : ∫ y, thresholdWeight s u (φ y) ∂P.law i = thresholdProb P φ i s u := by
    have h2 : ∀ A : Set ℝ, MeasurableSet A →
        Integrable (fun y => A.indicator (1 : ℝ → ℝ) (φ y)) (P.law i) := fun A hA =>
      Integrable.of_bound ((measurable_one.indicator hA).comp hφ).aestronglyMeasurable 1
        (Eventually.of_forall fun y => by by_cases h : φ y ∈ A <;> simp [h])
    have h3 : ∀ A : Set ℝ, MeasurableSet A →
        ∫ y, A.indicator (1 : ℝ → ℝ) (φ y) ∂P.law i = ((P.law i).map φ).real A := fun A hA => by
      rw [map_measureReal_apply hφ hA, ← integral_indicator_one (hφ hA)]; rfl
    simp only [thresholdWeight]
    rw [integral_add (h2 _ measurableSet_Iio) ((h2 _ (measurableSet_singleton s)).const_mul _),
      integral_const_mul, h3 _ measurableSet_Iio, h3 _ (measurableSet_singleton s)]
    rfl
  rw [← h1, P.hasDensity_likelihood.integral_law]
  simp only [mul_comm]

omit [LinearOrder Ω] in
private lemma one_sub_thresholdProb_eq (hφ : Measurable φ) (i : Ω) (s : ℝ) (u : I) :
    1 - thresholdProb P φ i s u
      = ∫ y, (1 - thresholdWeight s u (φ y)) * P.likelihood y i ∂P.sumLaw := by
  simp only [sub_mul, one_mul]
  rw [integral_sub (P.hasDensity_likelihood.integrable i)
      (integrable_thresholdWeight_likelihood P hφ i s u),
    thresholdProb_eq P hφ, P.hasDensity_likelihood.integral_eq_one i]

variable {P} {S : Set X} (hφ : Measurable φ) (hS : ∀ᵐ x ∂P.sumLaw, x ∈ S)
  (hMLR : ∀ x ∈ S, ∀ x' ∈ S, φ x ≤ φ x' → ∀ i j, i < j →
    P.likelihood x' i * P.likelihood x j ≤ P.likelihood x i * P.likelihood x' j)

include hφ hS hMLR

/-- Higher states have a lower distribution function. -/
private lemma thresholdProb_antitone {i j : Ω} (hij : i ≤ j) (s : ℝ) (u : I) :
    thresholdProb P φ j s u ≤ thresholdProb P φ i s u := by
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  have hi := fun i => integrable_thresholdWeight_likelihood P hφ i s u
  have hi' : ∀ i, Integrable (fun y => (1 - thresholdWeight s u (φ y)) * P.likelihood y i)
      P.sumLaw := fun i => by
    simpa only [sub_mul, one_mul] using! (P.hasDensity_likelihood.integrable i).sub (hi i)
  have key : thresholdProb P φ j s u * (1 - thresholdProb P φ i s u)
      ≤ thresholdProb P φ i s u * (1 - thresholdProb P φ j s u) := by
    rw [one_sub_thresholdProb_eq P hφ, one_sub_thresholdProb_eq P hφ, thresholdProb_eq P hφ,
      thresholdProb_eq P hφ, ← integral_mul_const,
      ← integral_mul_const]
    refine integral_mono_ae ((hi j).mul_const _) ((hi i).mul_const _) ?_
    filter_upwards [hS] with y hy
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono_ae ((hi' i).const_mul _) ((hi' j).const_mul _) ?_
    filter_upwards [hS] with y' hy'
    have h0 : 0 ≤ thresholdWeight s u (φ y) * (1 - thresholdWeight s u (φ y')) :=
      mul_nonneg (thresholdWeight_nonneg _ _ _) (sub_nonneg.2 (thresholdWeight_le_one _ _ _))
    rcases le_or_gt (φ y) (φ y') with h | h
    · have h1 := mul_le_mul_of_nonneg_left (hMLR y hy y' hy' h i j hij) h0
      calc thresholdWeight s u (φ y) * P.likelihood y j
            * ((1 - thresholdWeight s u (φ y')) * P.likelihood y' i)
          = thresholdWeight s u (φ y) * (1 - thresholdWeight s u (φ y'))
            * (P.likelihood y' i * P.likelihood y j) := by ring
        _ ≤ thresholdWeight s u (φ y) * (1 - thresholdWeight s u (φ y'))
            * (P.likelihood y i * P.likelihood y' j) := h1
        _ = _ := by ring
    · have h1 : thresholdWeight s u (φ y) * (1 - thresholdWeight s u (φ y')) = 0 := by
        rcases le_or_gt (φ y) s with h2 | h2
        · rw [thresholdWeight_of_lt u (h.trans_le h2), sub_self, mul_zero]
        · rw [thresholdWeight_of_gt u h2, zero_mul]
      refine le_of_eq ?_
      calc thresholdWeight s u (φ y) * P.likelihood y j
            * ((1 - thresholdWeight s u (φ y')) * P.likelihood y' i)
          = thresholdWeight s u (φ y) * (1 - thresholdWeight s u (φ y'))
            * (P.likelihood y' i * P.likelihood y j) := by ring
        _ = thresholdWeight s u (φ y) * (1 - thresholdWeight s u (φ y'))
            * (P.likelihood y i * P.likelihood y' j) := by
            rw [h1, zero_mul, zero_mul]
        _ = _ := by ring
  linarith

/-- If the distribution function is strictly between zero and one, then the signal is possible. -/
private lemma likelihood_pos {x : X} (hx : x ∈ S) (hx1 : ∑ i, P.likelihood x i = 1) {i : Ω} {u : I}
    (hF : thresholdProb P φ i (φ x) u ∈ Set.Ioo (0 : ℝ) 1) : 0 < P.likelihood x i := by
  have h0 := P.hasDensity_likelihood.nonneg
  refine lt_of_le_of_ne (h0 x i) fun hi => ?_
  obtain ⟨j, hj⟩ : ∃ j, 0 < P.likelihood x j := by
    by_contra h
    push Not at h
    have : ∑ i, P.likelihood x i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  rcases lt_trichotomy i j with hij | rfl | hij
  · -- state `i` is ruled out by all higher signals
    refine hF.2.ne ?_
    have h1 : 1 - thresholdProb P φ i (φ x) u = 0 := by
      rw [one_sub_thresholdProb_eq P hφ]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hS] with y hy
      rcases lt_or_ge (φ y) (φ x) with h | h
      · simp [thresholdWeight_of_lt u h]
      · have h2 := hMLR x hx y hy h i j hij
        rw [← hi, zero_mul] at h2
        have h3 : P.likelihood y i = 0 := le_antisymm (nonpos_of_mul_nonpos_left h2 hj) (h0 y i)
        simp [h3]
    linarith
  · exact hj.ne hi
  · refine hF.1.ne' ?_
    rw [thresholdProb_eq P hφ]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hS] with y hy
    rcases le_or_gt (φ y) (φ x) with h | h
    · have h2 := hMLR y hy x hx h j i hij
      rw [← hi, mul_zero, mul_comm] at h2
      have h3 : P.likelihood y i = 0 := le_antisymm (nonpos_of_mul_nonpos_left h2 hj) (h0 y i)
      simp [h3]
    · simp [thresholdWeight_of_gt u h]

/-- **Matching signals** in neighboring states. If the dichotomy of states `i` and `j` is ranked,
and the distribution function of `Q` at `r` is at least that of `P` at the signal `x` in the lower
state, then it is so in the higher state. -/
private lemma thresholdProb_le_of_dichotomy {Q : Experiment Ω Y} {ψ : Y → ℝ} (hψ : Measurable ψ)
    {i j : Ω} (hij : i < j)
    (hD : ∀ k : ℝ, 0 ≤ k → ∫ x, min (k * P.likelihood x i) (P.likelihood x j) ∂P.sumLaw
      ≤ ∫ z, min (k * Q.likelihood z i) (Q.likelihood z j) ∂Q.sumLaw)
    {x : X} (hx : x ∈ S) (hxi : 0 < P.likelihood x i) {u : I} {r : ℝ}
    (h : thresholdProb P φ i (φ x) u ≤ ((Q.law i).map ψ).real (Set.Iic r)) :
    thresholdProb P φ j (φ x) u ≤ ((Q.law j).map ψ).real (Set.Iic r) := by
  have h0 := P.hasDensity_likelihood.nonneg
  set k := P.likelihood x j / P.likelihood x i with hk
  have hk0 : 0 ≤ k := div_nonneg (h0 x j) hxi.le
  have hkx : k * P.likelihood x i = P.likelihood x j := div_mul_cancel₀ _ hxi.ne'
  -- the value of the dichotomy under `P`
  have h1 : ∫ y, min (k * P.likelihood y i) (P.likelihood y j) ∂P.sumLaw
      = thresholdProb P φ j (φ x) u + k * (1 - thresholdProb P φ i (φ x) u) := by
    have hi' : Integrable (fun y => (1 - thresholdWeight (φ x) u (φ y)) * P.likelihood y i)
        P.sumLaw := by
      simpa only [sub_mul, one_mul] using!
        (P.hasDensity_likelihood.integrable i).sub (integrable_thresholdWeight_likelihood P hφ i
          (φ x) u)
    rw [one_sub_thresholdProb_eq P hφ, thresholdProb_eq P hφ, ← integral_const_mul,
      ← integral_add (integrable_thresholdWeight_likelihood P hφ j (φ x) u) (hi'.const_mul k)]
    refine integral_congr_ae ?_
    filter_upwards [hS] with y hy
    -- the likelihood ratio at `y` compared to that at `x`
    have hlow : φ y ≤ φ x → P.likelihood y j ≤ k * P.likelihood y i := fun hle => by
      have h2 := hMLR y hy x hx hle i j hij
      rw [← hkx] at h2
      have h3 : P.likelihood x i * P.likelihood y j
          ≤ P.likelihood x i * (k * P.likelihood y i) := by
        linarith
      exact le_of_mul_le_mul_left h3 hxi
    have hhigh : φ x ≤ φ y → k * P.likelihood y i ≤ P.likelihood y j := fun hle => by
      have h2 := hMLR x hx y hy hle i j hij
      rw [← hkx] at h2
      have h3 : P.likelihood x i * (k * P.likelihood y i)
          ≤ P.likelihood x i * P.likelihood y j := by
        linarith
      exact le_of_mul_le_mul_left h3 hxi
    rcases lt_trichotomy (φ y) (φ x) with h2 | h2 | h2
    · rw [min_eq_right (hlow h2.le), thresholdWeight_of_lt u h2]; ring
    · have h3 : P.likelihood y j = k * P.likelihood y i := le_antisymm (hlow h2.le) (hhigh h2.ge)
      rw [h3, min_self, h2, thresholdWeight_self]; ring
    · rw [min_eq_left (hhigh h2.le), thresholdWeight_of_gt u h2]; ring
  -- an upper bound for the value of the dichotomy under `Q`
  have h2 : ∫ z, min (k * Q.likelihood z i) (Q.likelihood z j) ∂Q.sumLaw
      ≤ ((Q.law j).map ψ).real (Set.Iic r) + k * (1 - ((Q.law i).map ψ).real (Set.Iic r)) := by
    set T : Set Y := ψ ⁻¹' Set.Iic r with hT
    have hTm : MeasurableSet T := hψ measurableSet_Iic
    have h3 : ∀ l, ((Q.law l).map ψ).real (Set.Iic r)
        = ∫ z, T.indicator 1 z * Q.likelihood z l ∂Q.sumLaw := fun l => by
      rw [map_measureReal_apply hψ measurableSet_Iic, ← integral_indicator_one hTm,
        Q.hasDensity_likelihood.integral_law]
      simp only [mul_comm]
    have h4 : ∀ l, Integrable (fun z => T.indicator 1 z * Q.likelihood z l) Q.sumLaw := fun l => by
      refine (Q.hasDensity_likelihood.integrable l).bdd_mul (c := 1)
        (measurable_one.indicator hTm).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ T <;> simp [hz]
    have h5 : k * (1 - ((Q.law i).map ψ).real (Set.Iic r))
        = ∫ z, k * (Q.likelihood z i - T.indicator 1 z * Q.likelihood z i) ∂Q.sumLaw := by
      rw [h3, integral_const_mul, integral_sub (Q.hasDensity_likelihood.integrable i) (h4 i),
        Q.hasDensity_likelihood.integral_eq_one]
    have h6 : Integrable (fun z => k * (Q.likelihood z i - T.indicator 1 z * Q.likelihood z i))
      Q.sumLaw :=
      ((Q.hasDensity_likelihood.integrable i).sub (h4 i)).const_mul k
    rw [h5, h3, ← integral_add (h4 j) h6]
    refine integral_mono (((Q.hasDensity_likelihood.integrable i).const_mul k).inf
      (Q.hasDensity_likelihood.integrable j)) ((h4 j).add h6) fun z => ?_
    by_cases hz : z ∈ T
    · simp [hz]
    · simp [hz]
  have h3 := hD k hk0
  rw [h1] at h3
  have h4 := mul_le_mul_of_nonneg_left h hk0
  linarith

omit hφ hS hMLR

/-! ### The comparison for neighboring states -/

omit [LinearOrder Ω] in
private lemma integral_min_eq [Nonempty Ω] (P : Experiment Ω X) (i j : Ω) (k : ℝ) :
    ∫ x, min (k * P.likelihood x i) (P.likelihood x j) ∂P.sumLaw
      = Fintype.card Ω * ∫ b : FinDist Ω, min (k * b i) (b j) ∂P.signalDist := by
  have hm : ∀ l, Measurable fun b : FinDist Ω => b l := fun l =>
    FinDist.measurable_apply l
  rw [← P.integral_sumLaw_posterior (((hm i).const_mul k).min (hm j))]
  refine integral_congr_ae ?_
  filter_upwards [P.posterior_eq_likelihood] with x hx
  rw [hx i, hx j]

private lemma dichotomy_le [Nonempty Ω] [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    {Q : Experiment Ω Y} {d : DecisionProblem Ω A} [d.Continuous] (h : P ⪰[d] Q)
    {i j : Ω} (hd : d.IsDichotomy i j) (k : ℝ) (hk : 0 ≤ k) :
    ∫ x, min (k * P.likelihood x i) (P.likelihood x j) ∂P.sumLaw
      ≤ ∫ z, min (k * Q.likelihood z i) (Q.likelihood z j) ∂Q.sumLaw := by
  obtain ⟨c, hc, c', hc', hl⟩ := hd
  have hy : ∀ l, 0 ≤ (Pi.single i (k / c) + Pi.single j (1 / c') : Ω → ℝ) l := fun l => by
    have h1 : (0 : Ω → ℝ) ≤ Pi.single i (k / c) := Pi.single_nonneg.2 (by positivity)
    have h2 : (0 : Ω → ℝ) ≤ Pi.single j (1 / c') := Pi.single_nonneg.2 (by positivity)
    exact add_nonneg (h1 l) (h2 l)
  have h1 := h.integral_loss_le_of_nonneg hy
  have h2 : ∀ b : FinDist Ω, d.loss (fun l => (Pi.single i (k / c) + Pi.single j (1 / c') :
      Ω → ℝ) l * b l) = min (k * b i) (b j) := fun b => by
    have h3 : (fun l => (Pi.single i (k / c) + Pi.single j (1 / c') : Ω → ℝ) l * b l)
        = Pi.single i (k / c * b i) + Pi.single j (1 / c' * b j) := by
      ext l
      simp only [Pi.add_apply, Pi.single_apply, add_mul, ite_mul, zero_mul]
      congr 1 <;> split_ifs with h4 <;> simp [h4]
    have hbi : 0 ≤ b i := b.2.1 i
    have hbj : 0 ≤ b j := b.2.1 j
    rw [h3, hl _ _ (mul_nonneg (by positivity) hbi) (mul_nonneg (by positivity) hbj)]
    congr 1 <;> field_simp
  simp only [h2] at h1
  rw [integral_min_eq, integral_min_eq]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

end MonotoneDecision

open MonotoneDecision

section Main

variable [Nonempty Ω] [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B]
  {P : Experiment Ω X} {Q : Experiment Ω Y} {φ : X → ℝ} {ψ : Y → ℝ}

/-- Matching signals at all states where the signal of `P` is not extreme. -/
private lemma quantile_antitone (hφ : Measurable φ) (hψ : Measurable ψ) {S : Set X}
    (hS : ∀ᵐ x ∂P.sumLaw, x ∈ S)
    (hMLR : ∀ x ∈ S, ∀ x' ∈ S, φ x ≤ φ x' → ∀ i j, i < j →
      P.likelihood x' i * P.likelihood x j ≤ P.likelihood x i * P.likelihood x' j)
    {d : DecisionProblem Ω A} [d.Continuous] (hd : ∀ i j, i ⋖ j → d.IsDichotomy i j) (h : P ⪰[d] Q)
    {x : X} (hx : x ∈ S) (hx1 : ∑ i, P.likelihood x i = 1) {u : I} {i j : Ω} (hij : i ≤ j)
    (hi : thresholdProb P φ i (φ x) u ∈ Set.Ioo (0 : ℝ) 1)
    (hj : thresholdProb P φ j (φ x) u ∈ Set.Ioo (0 : ℝ) 1) :
    quantile ((Q.law j).map ψ) (thresholdProb P φ j (φ x) u)
      ≤ quantile ((Q.law i).map ψ) (thresholdProb P φ i (φ x) u) := by
  have : ∀ l, IsProbabilityMeasure ((Q.law l).map ψ) := fun l =>
    (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).2 inferInstance
  rw [quantile_le_iff _ hj]
  have h1 := (quantile_le_iff ((Q.law i).map ψ) hi _).1 le_rfl
  generalize quantile ((Q.law i).map ψ) (thresholdProb P φ i (φ x) u) = r at h1 ⊢
  classical
  let : LocallyFiniteOrder Ω := Fintype.toLocallyFiniteOrder
  have key : ∀ {l}, Relation.ReflTransGen (· ⋖ ·) i l → 0 < thresholdProb P φ l (φ x) u →
      thresholdProb P φ l (φ x) u ≤ ((Q.law l).map ψ).real (Set.Iic r) := by
    intro l hl
    induction hl with
    | refl => exact fun _ => h1
    | @tail b c hib hbc ih =>
      intro hc
      have hb0 : 0 < thresholdProb P φ b (φ x) u :=
        hc.trans_le (thresholdProb_antitone hφ hS hMLR hbc.le _ _)
      have hb1 : thresholdProb P φ b (φ x) u < 1 :=
        (thresholdProb_antitone hφ hS hMLR (le_iff_reflTransGen_covBy.2 hib) _ _).trans_lt hi.2
      exact thresholdProb_le_of_dichotomy hφ hS hMLR hψ hbc.lt (dichotomy_le h (hd b c hbc)) hx
        (likelihood_pos hφ hS hMLR hx hx1 ⟨hb0, hb1⟩) (ih hb0)
  exact key (le_iff_reflTransGen_covBy.1 hij) hj.1

omit [LinearOrder Ω] [Nonempty Ω] [MetrizableSpace B] [Nonempty B] in
/-- In each state, the payoff from a choice that depends on the label of the signal of `Q` is the
payoff from the choice after the matched signal of `P`. -/
private lemma integral_payoff_eq (hφ : Measurable φ) (hψ : Measurable ψ) (g : DecisionProblem Ω B)
    [g.Continuous] {α : ℝ → B} (hα : Measurable α) (i : Ω) :
    ∫ z, g.payoff (α (ψ z)) i ∂Q.law i
      = ∫ x, P.likelihood x i *
        (∫ u, g.payoff (α (quantile ((Q.law i).map ψ) (thresholdProb P φ i (φ x) u))) i) ∂P.sumLaw ∧
    Integrable (fun x => P.likelihood x i *
      ∫ u, g.payoff (α (quantile ((Q.law i).map ψ) (thresholdProb P φ i (φ x) u))) i) P.sumLaw := by
  have h1 : IsProbabilityMeasure ((Q.law i).map ψ) :=
    (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).2 inferInstance
  have h2 : IsProbabilityMeasure ((P.law i).map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
  obtain ⟨C, hC⟩ := g.exists_payoff_bound
  have hpay : Measurable fun r => g.payoff (α r) i := (g.continuous_payoff i).measurable.comp hα
  have hT : Measurable fun w : ℝ × I =>
      quantile ((Q.law i).map ψ) (lexCdf ((P.law i).map φ) w.1 w.2) :=
    (measurable_quantile _).comp (measurable_lexCdf _)
  have hm : Measurable fun w : ℝ × I =>
      g.payoff (α (quantile ((Q.law i).map ψ) (lexCdf ((P.law i).map φ) w.1 w.2))) i :=
    hpay.comp hT
  have hJ : Measurable fun s : ℝ =>
      ∫ u : I, g.payoff (α (quantile ((Q.law i).map ψ) (lexCdf ((P.law i).map φ) s u))) i :=
    (hm.stronglyMeasurable.integral_prod_right).measurable
  constructor
  · calc ∫ z, g.payoff (α (ψ z)) i ∂Q.law i
        = ∫ r, g.payoff (α r) i ∂(Q.law i).map ψ :=
          (integral_map hψ.aemeasurable hpay.aestronglyMeasurable).symm
      _ = ∫ w, g.payoff (α (quantile ((Q.law i).map ψ) (lexCdf ((P.law i).map φ) w.1 w.2))) i
            ∂((P.law i).map φ).prod (volume : Measure I) := by
          conv_lhs => rw [← map_quantile_lexCdf ((P.law i).map φ) ((Q.law i).map ψ)]
          exact integral_map hT.aemeasurable hpay.aestronglyMeasurable
      _ = ∫ s, (∫ u : I, g.payoff (α (quantile ((Q.law i).map ψ)
            (lexCdf ((P.law i).map φ) s u))) i) ∂(P.law i).map φ :=
          integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable C
            (Eventually.of_forall fun w => hC _ _))
      _ = ∫ x, (∫ u : I, g.payoff (α (quantile ((Q.law i).map ψ)
            (lexCdf ((P.law i).map φ) (φ x) u))) i) ∂P.law i :=
          integral_map hφ.aemeasurable hJ.aestronglyMeasurable
      _ = _ := P.hasDensity_likelihood.integral_law i _
  · refine (P.hasDensity_likelihood.integrable i).mul_bdd (c := C)
      (hJ.comp hφ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun u => hC _ _)).trans_eq ?_
    rw [probReal_univ, mul_one]

omit [LinearOrder Ω] [Nonempty Ω] in
/-- Almost surely, the distribution function is strictly between zero and one in every state in
which the signal is possible. -/
private lemma ae_thresholdProb_mem (hφ : Measurable φ) : ∀ᵐ x ∂P.sumLaw, ∀ᵐ u : I, ∀ i,
    0 < P.likelihood x i → thresholdProb P φ i (φ x) u ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ i, ∀ᵐ x ∂P.sumLaw, 0 < P.likelihood x i → ∀ᵐ u : I,
      thresholdProb P φ i (φ x) u ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    have : IsProbabilityMeasure ((P.law i).map φ) :=
      (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
    have h2 := ae_of_ae_map hφ.aemeasurable
      (Measure.ae_ae_of_ae_prod (ae_lexCdf_mem ((P.law i).map φ)))
    rw [P.hasDensity_likelihood.law_eq i,
      ae_withDensity_iff (P.hasDensity_likelihood.measurable i).ennreal_ofReal] at h2
    filter_upwards [h2] with x hx hpos
    have h3 := hx (ENNReal.ofReal_pos.2 hpos).ne'
    rw [← P.hasDensity_likelihood.law_eq i] at h3
    exact h3
  filter_upwards [ae_all_iff.2 h1] with x hx
  refine ae_all_iff.2 fun i => ?_
  by_cases hi : 0 < P.likelihood x i
  · filter_upwards [hx i hi] with u hu _ using hu
  · exact Eventually.of_forall fun u h => absurd h hi

end Main

/-- **Proposition S5 (Monotone decisions).** Let `P` and `Q` have the monotone likelihood ratio
property. Suppose that, if only two neighboring states are possible, then `d` is in effect a
decision between two actions, each of which is best in one of them. If `P` is at least as valuable
as `Q` in `d` at every prior, then the same is true in every monotone problem `g`. -/
theorem rankGE_of_monotone [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B]
    [MeasurableSpace B] [BorelSpace B] [Nonempty B]
    [LinearOrder B] [OrderClosedTopology B] {P : Experiment Ω X} {Q : Experiment Ω Y}
    (hP : P.MonotoneLikelihood) (hQ : Q.MonotoneLikelihood) {d : DecisionProblem Ω A}
    [d.Continuous] (hd : ∀ i j, i ⋖ j → d.IsDichotomy i j) (h : P ⪰[d] Q)
    {g : DecisionProblem Ω B} [g.Continuous] (hg : g.IsMonotone) : P ⪰[g] Q := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · intro π; exact absurd π.2.2 (by simp)
  intro π hπ
  obtain ⟨φ, hφ, S, hS, hMLR⟩ := hP
  obtain ⟨ψ, hψ, S', hS', hMLR'⟩ := hQ
  obtain ⟨α, hα, hαmono, hαopt⟩ := exists_monotone_choice hg
    {z | z ∈ S' ∧ ∑ i, Q.likelihood z i = 1} ψ (fun z i => π i * Q.likelihood z i)
    (fun z i => mul_nonneg (π.2.1 i) (Q.hasDensity_likelihood.nonneg z i))
    (fun z hz => by
      by_contra hcon
      push Not at hcon
      have h1 : ∀ i, Q.likelihood z i ≤ 0 := fun i => nonpos_of_mul_nonpos_right (hcon i) (hπ i)
      have h2 : ∑ i, Q.likelihood z i ≤ 0 := Finset.sum_nonpos fun i _ => h1 i
      rw [hz.2] at h2
      linarith)
    (fun z hz z' hz' hle i j hij => by
      have h1 := mul_le_mul_of_nonneg_left (hMLR' z hz.1 z' hz'.1 hle i j hij)
        (mul_nonneg (hπ i).le (hπ j).le)
      calc π i * Q.likelihood z' i * (π j * Q.likelihood z j)
          = π i * π j * (Q.likelihood z' i * Q.likelihood z j) := by ring
        _ ≤ π i * π j * (Q.likelihood z i * Q.likelihood z' j) := h1
        _ = _ := by ring)
  -- the value of `Q`
  have hval : value g Q π = ∑ i, π i * ∫ z, g.payoff (α (ψ z)) i ∂Q.law i := by
    change _ = ∑ i, π i * rulePayoff g Q (fun z => α (ψ z)) i
    rw [(rulePayoff_eq g Q.hasDensity_likelihood π (δ := fun z => α (ψ z)) (hα.comp hψ)).1,
      value_eq_integral g Q.hasDensity_likelihood]
    refine integral_congr_ae ?_
    filter_upwards [hS', Q.sum_likelihood] with z h1 h2
    exact (hαopt z ⟨h1, h2⟩).symm
  have hint := fun i => integral_payoff_eq (P := P) (Q := Q) hφ hψ g hα i
  rw [hval, value_eq_integral g P.hasDensity_likelihood]
  have hsum : ∑ i, π i * ∫ z, g.payoff (α (ψ z)) i ∂Q.law i
      = ∫ x, ∑ i, π i * (P.likelihood x i * (∫ u : I, g.payoff (α (quantile ((Q.law i).map ψ)
        (thresholdProb P φ i (φ x) u))) i)) ∂P.sumLaw := by
    rw [integral_finsetSum _ fun i _ => (hint i).2.const_mul _]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, (hint i).1]
  rw [hsum]
  refine integral_mono_ae (integrable_finsetSum _ fun i _ => (hint i).2.const_mul _)
    (integrable_maxScore g P.hasDensity_likelihood π) ?_
  filter_upwards [hS, P.sum_likelihood, ae_thresholdProb_mem hφ] with x hx hx1 hxF
  -- compare the payoffs after the signal `x`, for each draw `u`
  obtain ⟨C, hC⟩ := g.exists_payoff_bound
  have hint2 : ∀ i, Integrable (fun u : I =>
      g.payoff (α (quantile ((Q.law i).map ψ) (thresholdProb P φ i (φ x) u))) i) := fun i => by
    have h1 : IsProbabilityMeasure ((Q.law i).map ψ) :=
      (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).2 inferInstance
    have h2 : IsProbabilityMeasure ((P.law i).map φ) :=
      (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
    have h3 : Measurable fun u : I => thresholdProb P φ i (φ x) u :=
      (measurable_lexCdf ((P.law i).map φ)).comp measurable_prodMk_left
    exact Integrable.of_bound ((g.continuous_payoff i).measurable.comp
      (hα.comp ((measurable_quantile _).comp h3))).aestronglyMeasurable C
      (Eventually.of_forall fun u => hC _ _)
  have h1 : ∑ i, π i * (P.likelihood x i * ∫ u : I, g.payoff (α (quantile ((Q.law i).map ψ)
        (thresholdProb P φ i (φ x) u))) i)
      = ∫ u : I, ∑ i, π i * P.likelihood x i * g.payoff (α (quantile ((Q.law i).map ψ)
        (thresholdProb P φ i (φ x) u))) i := by
    rw [integral_finsetSum _ fun i _ => (hint2 i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, mul_assoc]
  have h2 : g.maxScore (fun i => π i * P.likelihood x i)
      = ∫ _u : I, g.maxScore fun i => π i * P.likelihood x i := by simp
  rw [h1, h2]
  refine integral_mono_ae (integrable_finsetSum _ fun i _ => (hint2 i).const_mul _)
    (integrable_const _) ?_
  filter_upwards [hxF] with u hu
  -- one action is as good as the choice after the matched signal in every possible state
  obtain ⟨b, hb⟩ := exists_dominating hg
    (fun i => α (quantile ((Q.law i).map ψ) (thresholdProb P φ i (φ x) u)))
    (Finset.univ.filter fun i => thresholdProb P φ i (φ x) u ∈ Set.Ioo (0 : ℝ) 1)
    (fun i hi j hj hij => hαmono (quantile_antitone hφ hψ hS hMLR hd h hx hx1 hij
      (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2))
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (g.score_le_maxScore _ b)
  have h0 := P.hasDensity_likelihood.nonneg x i
  rcases h0.eq_or_lt with h3 | h3
  · simp [← h3]
  · exact mul_le_mul_of_nonneg_left (hb i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu i h3⟩))
      (mul_nonneg (hπ i).le h0)

/-- Guessing the state, with a positive payoff `r i` from a correct guess in state `i`, satisfies
the condition on `d` for any two states. -/
theorem isDichotomy_guess {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {r : Ω → ℝ} (hr : ∀ i, 0 < r i)
    {i j : Ω} (hne : i ≠ j) :
    (⟨fun a i => if a = i then r i else 0⟩ : DecisionProblem Ω Ω).IsDichotomy i j := by
  have : Nonempty Ω := ⟨i⟩
  let : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  set g : DecisionProblem Ω Ω := ⟨fun a i => if a = i then r i else 0⟩ with hg
  refine ⟨r i, hr i, r j, hr j, fun y y' hy hy' => ?_⟩
  have hreg : ∀ (a : Ω) (l : Ω), g.regret a l = if a = l then 0 else r l := fun a l => by
    have hbest : g.bestPayoff l = r l := by
      refine le_antisymm (ciSup_le fun (a : Ω) => ?_) ?_
      · change (if a = l then r l else 0) ≤ r l
        split_ifs
        exacts [le_rfl, (hr l).le]
      · have := g.payoff_le_bestPayoff (l : Ω) l
        change (if l = l then r l else 0) ≤ _ at this
        rwa [ite_eq_left rfl] at this
    change g.bestPayoff l - (if a = l then r l else 0) = _
    rw [hbest]
    split_ifs <;> ring
  have hsum : ∀ a : Ω, ∑ l, (Pi.single i y + Pi.single j y' : Ω → ℝ) l * g.regret a l
      = (if a = i then 0 else r i * y) + if a = j then 0 else r j * y' := fun a => by
    simp only [hreg, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1 <;> split_ifs <;> ring
  have hyi : 0 ≤ r i * y := mul_nonneg (hr i).le hy
  have hyj : 0 ≤ r j * y' := mul_nonneg (hr j).le hy'
  refine le_antisymm (le_min ?_ ?_) ?_
  · refine (g.loss_le _ (j : Ω)).trans_eq ((hsum j).trans ?_)
    simp [hne.symm]
  · refine (g.loss_le _ (i : Ω)).trans_eq ((hsum i).trans ?_)
    simp [hne]
  · obtain ⟨(a : Ω), ha⟩ := g.exists_loss_eq (Pi.single i y + Pi.single j y')
    refine le_of_le_of_eq ?_ (ha.trans (hsum a)).symm
    by_cases h1 : a = i
    · have h2 : ¬ a = j := fun h => hne (h1.symm.trans h)
      rw [ite_eq_left h1, ite_eq_right h2, zero_add]; exact min_le_right _ _
    · rw [ite_eq_right h1]
      refine (min_le_left _ _).trans (le_add_of_nonneg_right ?_)
      split_ifs
      exacts [le_rfl, hyj]

end MathEconLib.Information
