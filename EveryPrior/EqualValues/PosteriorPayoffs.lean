/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.EqualValues.Homogeneous
public import EveryPrior.EqualValues.Transfer

/-!
# Equalities for posterior payoffs

## Main definitions

* `IsRegularPayoff v`: `v` is Hölder continuous of some exponent `β` with `1 - 1/n < β ≤ 1`.

## Main statements

* `isRegularPayoff_maxScore`, `samePosteriorValue_maxScore_iff`: decision problems fit the
  posterior payoff formulation, even with ties.
* `SamePosteriorValue.posteriorValue_eq`: extend equality to the boundary of the simplex.
* `samePosteriorValue_imp_iff`: **Proposition S1**, the equivalence of (i) and (ii).
* `blackwellEquiv_of_samePosteriorValue_iff`: the last statement of Proposition S1.
* `jointSets_eq_of_add_eq`: adding a linear function to a payoff leaves `𝓘(v)` unchanged. In
  particular `h_d` and `ℓ_d` have the same joint sets (`jointSets_maxScore_eq_loss`).

## Implementation notes

As in the paper, if `S` is in `𝓘(w)` but not in `𝓘(v)`, then the two experiments that report an even
and an odd subset of `S` have equal values for `v` but not for `w`.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Proposition S1.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace MathEconLib.Probability
open scoped ENNReal NNReal

namespace MathEconLib.Information

universe u

variable {Ω : Type u} {X Y A : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A]

/-! ### Inclusion–exclusion -/

omit [Fintype Ω] in
private lemma indicator_insert_eq_update {T : Finset Ω} {j : Ω} (y : Ω → ℝ) :
    Set.indicator ↑(insert j T) y = Function.update (Set.indicator ↑T y) j (y j) := by
  ext i
  by_cases hi : i = j
  · subst hi; simp [Set.indicator]
  · simp [Set.indicator, hi]

omit [Fintype Ω] in
/-- A function on the coordinates in `R` is the sum of its joint parts. -/
private lemma sum_interaction_powerset (R : Finset Ω) (y : Ω → ℝ) : ∀ f : (Ω → ℝ) → ℝ,
    ∑ S ∈ R.powerset, interaction f S y = f (Set.indicator ↑R y) := by
  induction R using Finset.induction_on with
  | empty => intro f; simp [interaction]
  | insert j R hj ih =>
    intro f
    have h1 : ∀ S ∈ R.powerset, interaction f (insert j S) y
        = interaction (fun z => f (Function.update z j (y j))) S y - interaction f S y := by
      intro S hS
      have hjS : j ∉ S := fun h => hj (Finset.mem_powerset.1 hS h)
      rw [interaction_eq_sum_erase f (Finset.mem_insert_self j S), Finset.erase_insert hjS,
        interaction, interaction, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun T _ => by rw [indicator_insert_eq_update, mul_sub]
    rw [Finset.sum_powerset_insert hj, Finset.sum_congr rfl h1, Finset.sum_sub_distrib,
      ih f, ih, indicator_insert_eq_update]
    ring

private lemma sum_interaction (f : (Ω → ℝ) → ℝ) (y : Ω → ℝ) : ∑ S, interaction f S y = f y := by
  have := sum_interaction_powerset Finset.univ y f
  rw [Finset.powerset_univ] at this
  rw [this]
  exact congrArg f (funext fun i => by simp [Set.indicator])

omit [Fintype Ω] in
private lemma interaction_singleton (f : (Ω → ℝ) → ℝ) (i : Ω) (y : Ω → ℝ) :
    interaction f {i} y = f (y i • Pi.single i 1) - f 0 := by
  have h1 : Set.indicator {i} y = y i • Pi.single i 1 := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [Set.indicator]
    · simp [Set.indicator, hk]
  have h0 : Set.indicator ∅ y = 0 := Set.indicator_empty _
  rw [interaction_eq_sum_erase f (Finset.mem_singleton_self i)]
  simp [h1, h0]

/-! ### Integrals of a joint kernel depend on the ratios only -/

/-- For a joint kernel on `S`, integrals over beliefs only depend on the distribution of the
likelihood ratios on the beliefs that are positive on `S`. -/
private lemma IsJointKernel.integral_eq {F : (Ω → ℝ) → ℝ} {S : Finset Ω} {β : ℝ}
    (hF : IsJointKernel F S β) {k : Ω} (hk : k ∈ S) {y : Ω → ℝ} (hy : ∀ i, 0 ≤ y i)
    (κ : Measure (FinDist Ω)) :
    ∫ b, F (fun i => y i * b i) ∂κ
      = ∫ r, F (fun i => y i * expWeight S k r i) ∂ratioLaw S k κ := by
  have hc : Continuous fun r : OtherStates S k → ℝ => F fun i => y i * expWeight S k r i :=
    hF.continuousOn.comp_continuous
      (continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp continuous_expWeight))
      fun r i => mul_nonneg (hy i) (expWeight_nonneg r i)
  rw [integral_ratioLaw κ (f := fun r => F fun i => y i * expWeight S k r i) hc.measurable]
  have hz : ∀ b ∉ positiveOn S, F (fun i => y i * b i) = 0 := by
    intro b hb
    simp only [positiveOn, Set.mem_ofPred_eq, not_forall, not_lt] at hb
    obtain ⟨i, hi, hbi⟩ := hb
    have : b i = 0 := le_antisymm hbi (b.2.1 i)
    exact hF.eq_zero _ (fun j => mul_nonneg (hy j) (b.2.1 j)) i hi (by simp [this])
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine setIntegral_congr_fun (measurableSet_positiveOn S) fun b hb => ?_
  have hbk := hb k hk
  have h1 := expWeight_mul_belief hk hb (0 : OtherStates S k → ℝ)
  simp only [add_zero] at h1
  have hw : ∀ i, 0 ≤ y i * expWeight S k (logRatio S k b) i := fun i =>
    mul_nonneg (hy i) (expWeight_nonneg _ i)
  rw [← hF.homogeneousOn _ hbk.le _ hw,
    ← hF.indicator (fun i => y i * b i) fun i => mul_nonneg (hy i) (b.2.1 i),
    ← hF.indicator (b k • fun i => y i * expWeight S k (logRatio S k b) i)
      fun i => mul_nonneg hbk.le (hw i)]
  refine congrArg F (funext fun i => ?_)
  simp only [Set.indicator, Finset.mem_coe, Pi.smul_apply, smul_eq_mul]
  split_ifs with hi
  · have h2 := congrFun h1 i
    have h3 : expWeight S k 0 i = 1 := by rw [expWeight_of_mem _ hi]; simp [extendByZero]
    simp only [h3, one_mul, Pi.smul_apply, smul_eq_mul] at h2
    rw [h2]; ring
  · rfl

/-! ### The two experiments that report a subset -/

/-- The likelihoods of the experiment that, in a state in `S`, reports a random subset of `S` that
contains the state. For `ε = 1` all subsets of even size are equally likely, and for `ε = -1` all
subsets of odd size. Other states are revealed. -/
private noncomputable def parityMatrix (S : Finset Ω) (ε : ℝ) (T : Finset Ω) (i : Ω) : ℝ :=
  if i ∈ S then
    if T ⊆ S ∧ i ∈ T then (1 + ε * (-1) ^ T.card) / 2 ^ (S.card - 1) else 0
  else if T = {i} then 1 else 0

omit [Fintype Ω] [DecidableEq Ω] in
private lemma parity_weight_nonneg {ε : ℝ} (hε : |ε| ≤ 1) (S T : Finset Ω) :
    0 ≤ (1 + ε * (-1) ^ T.card) / 2 ^ (S.card - 1) := by
  classical
  refine div_nonneg ?_ (by positivity)
  obtain ⟨h1, h2⟩ := abs_le.1 hε
  rcases neg_one_pow_eq_or ℝ T.card with h | h <;> rw [h] <;> linarith

omit [Fintype Ω] in
private lemma parityMatrix_nonneg (S : Finset Ω) {ε : ℝ} (hε : |ε| ≤ 1) (T : Finset Ω) (i : Ω) :
    0 ≤ parityMatrix S ε T i := by
  unfold parityMatrix
  split_ifs
  exacts [parity_weight_nonneg hε S T, le_rfl, zero_le_one, le_rfl]

omit [Fintype Ω] [DecidableEq Ω] in
private lemma sum_neg_one_pow_card {R : Finset Ω} (hR : R.Nonempty) :
    ∑ T ∈ R.powerset, (-1 : ℝ) ^ T.card = 0 := by
  classical
  exact_mod_cast Finset.sum_powerset_neg_one_pow_card_of_nonempty hR

private lemma parityMatrix_sum {S : Finset Ω} (hS : 2 ≤ S.card) (ε : ℝ) (i : Ω) :
    ∑ T, parityMatrix S ε T i = 1 := by
  by_cases hi : i ∈ S
  · simp only [parityMatrix, hi, ite_true]
    have h1 : ∀ T : Finset Ω, (if T ⊆ S ∧ i ∈ T then (1 + ε * (-1) ^ T.card) / 2 ^ (S.card - 1)
        else 0) = if T ∈ S.powerset then (if i ∈ T then (1 + ε * (-1) ^ T.card)
          / (2 : ℝ) ^ (S.card - 1) else 0) else 0 := fun T => by
      simp only [Finset.mem_powerset]; split_ifs <;> simp_all
    simp only [h1]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    conv_lhs => rw [← Finset.insert_erase hi]
    rw [Finset.sum_powerset_insert (Finset.notMem_erase i S), Finset.sum_eq_zero, zero_add]
    · have hcard : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hi
      have hne : (S.erase i).Nonempty := Finset.card_pos.1 (by omega)
      have h2 : ∀ T ∈ (S.erase i).powerset, (if i ∈ insert i T then
          (1 + ε * (-1) ^ (insert i T).card) / (2 : ℝ) ^ ((insert i (S.erase i)).card - 1) else 0)
            = (1 - ε * (-1) ^ T.card) / 2 ^ (S.card - 1) := fun T hT => by
        have hiT : i ∉ T := fun h => Finset.notMem_erase i S (Finset.mem_powerset.1 hT h)
        rw [ite_eq_left (Finset.mem_insert_self i T), Finset.card_insert_of_notMem hiT, pow_succ,
          Finset.insert_erase hi]
        ring
      rw [Finset.sum_congr rfl h2, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_neg_one_pow_card hne, mul_zero, sub_zero, Finset.sum_const, Finset.card_powerset,
        hcard, nsmul_eq_mul, mul_one]
      push_cast
      exact div_self (by positivity)
    · intro T hT
      have hiT : i ∉ T := fun h => Finset.notMem_erase i S (Finset.mem_powerset.1 hT h)
      simp [hiT]
  · simp [parityMatrix, hi]

/-- The experiment that reports a random subset of `S` that contains the state, of even size for
`ε = 1` and of odd size for `ε = -1`. -/
private noncomputable def parity (S : Finset Ω) (hS : 2 ≤ S.card) (ε : ℝ) (hε : |ε| ≤ 1) :
    Experiment Ω (Finset Ω) :=
  Experiment.ofMatrix (parityMatrix S ε) (parityMatrix_nonneg S hε) (parityMatrix_sum hS ε)

variable [Nonempty Ω]

/-- The two experiments differ in expected payoff by `(-1)^|S| 2^(2 - |S|) f_S(π)`. -/
private theorem posteriorValue_parity_sub {v : FinDist Ω → ℝ} (hv : Continuous v) {S : Finset Ω}
    (hS : 2 ≤ S.card) (π : FinDist Ω) :
    posteriorValue v (parity S hS 1 (by simp)) π - posteriorValue v (parity S hS (-1) (by simp)) π
      = (-1) ^ S.card * (2 ^ (S.card - 2))⁻¹ * interaction (homExt v) S π := by
  have hf := homogeneousOn_homExt v
  have hπ : (π : Ω → ℝ) ∈ Set.Ici 0 := fun i => π.2.1 i
  have h1 : ∀ ε : ℝ, |ε| ≤ 1 → ∑ T, homExt v (fun i => π i * parityMatrix S ε T i)
      = ∑ T ∈ S.powerset, (1 + ε * (-1) ^ T.card) / 2 ^ (S.card - 1) * homExt v (Set.indicator ↑T π)
        + ∑ T ∈ Finset.univ \ S.powerset,
          homExt v fun i => π i * if i ∈ S then 0 else if T = {i} then 1 else 0 := fun ε hε => by
    rw [add_comm, ← Finset.sum_sdiff (Finset.subset_univ S.powerset)]
    refine congrArg₂ _ (Finset.sum_congr rfl fun T hT => ?_) (Finset.sum_congr rfl fun T hT => ?_)
    · have hT' : ¬ T ⊆ S := by simpa using hT
      refine congrArg _ (funext fun i => ?_)
      simp [parityMatrix, hT']
    · rw [← hf _ (parity_weight_nonneg hε S T) _ (Set.indicator_nonneg fun i _ => hπ i)]
      have hTS := Finset.mem_powerset.1 hT
      refine congrArg _ (funext fun i => ?_)
      simp only [parityMatrix, Set.indicator, Finset.mem_coe, Pi.smul_apply, smul_eq_mul, hTS,
        true_and]
      by_cases hiS : i ∈ S
      · by_cases hiT : i ∈ T
        · simp [hiS, hiT, mul_comm]
        · simp [hiS, hiT]
      · have hiT : i ∉ T := fun h => hiS (hTS h)
        have hne : T ≠ {i} := fun h => hiT (h ▸ Finset.mem_singleton_self i)
        simp [hiS, hiT, hne]
  rw [parity, parity, posteriorValue_ofMatrix hv, posteriorValue_ofMatrix hv, h1 1 (by simp),
    h1 (-1) (by simp), add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, interaction,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTS := Finset.mem_powerset.1 hT
  have h2 : (2 : ℝ) ^ (S.card - 1) = 2 ^ (S.card - 2) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have h3 : (-1 : ℝ) ^ S.card * (-1) ^ (S \ T).card = (-1) ^ T.card := by
    have h4 : S.card = (S \ T).card + T.card := (Finset.card_sdiff_add_card_eq_card hTS).symm
    rw [h4, pow_add, mul_right_comm, ← mul_pow]; simp
  have h5 : (2 : ℝ) ^ (S.card - 2) ≠ 0 := by positivity
  rw [h2, show (-1 : ℝ) ^ S.card * (2 ^ (S.card - 2))⁻¹ * ((-1) ^ (S \ T).card
    * homExt v (Set.indicator ↑T π)) = (-1 : ℝ) ^ S.card * (-1) ^ (S \ T).card
      * (2 ^ (S.card - 2))⁻¹ * homExt v (Set.indicator ↑T π) by ring, h3]
  field_simp
  ring

/-- The two experiments have the same expected payoff at every prior if and only if the payoff does
not depend jointly on `S`. -/
private lemma samePosteriorValue_parity_iff {v : FinDist Ω → ℝ} (hv : Continuous v) {S : Finset Ω}
    (hS : 2 ≤ S.card) : SamePosteriorValue v (parity S hS 1 (by simp)) (parity S hS (-1) (by simp))
      ↔ S ∉ jointSets v := by
  have h2 : (-1 : ℝ) ^ S.card * (2 ^ (S.card - 2))⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  constructor
  · rintro h ⟨-, y, hy, hne⟩
    refine hne (((homogeneousOn_homExt v).interaction S).eq_zero
      (continuousOn_interaction (continuousOn_homExt hv) S) (fun π hπ => ?_) y hy)
    have h1 := posteriorValue_parity_sub hv hS π
    rw [h π hπ, sub_self, eq_comm, mul_eq_zero] at h1
    exact h1.resolve_left h2
  · intro h π _
    have h0 : interaction (homExt v) S π = 0 := by
      by_contra hne
      exact h ⟨hS, _, fun i => π.2.1 i, hne⟩
    rw [← sub_eq_zero, posteriorValue_parity_sub hv hS, h0, mul_zero]

omit [DecidableEq Ω] [StandardBorelSpace X] [StandardBorelSpace Y] in
/-- Equivalent experiments have the same expected posterior payoffs. -/
private lemma BlackwellEquiv.posteriorValue_eq {P : Experiment Ω X} {Q : Experiment Ω Y}
    (h : P ∼ᴮ Q)
    (v : FinDist Ω → ℝ) (π : FinDist Ω) : posteriorValue v P π = posteriorValue v Q π := by
  rw [posteriorValue, posteriorValue, h.signalDist_eq]

/-- The loss from guessing the state depends jointly on every set of at least two states. -/
private lemma mem_jointSets_loss_guess {S : Finset Ω} (hS : 2 ≤ S.card) :
    S ∈ jointSets fun b => (DecisionProblem.guess Ω).loss b := by
  let : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hS
  obtain ⟨y, hy, hne⟩ := (DecisionProblem.exists_interaction_loss_ne_zero_iff
    DecisionProblem.uniqueOptimal_guess hS).2
      ⟨i, hi, j, hj, fun h => hij (DecisionProblem.sameCell_guess.1 h)⟩
  refine ⟨hS, y, hy, ?_⟩
  have h1 : interaction (homExt fun b => (DecisionProblem.guess Ω).loss b) S y
      = interaction (DecisionProblem.guess Ω).loss S y :=
    Finset.sum_congr rfl fun T _ => by
      rw [homExt_eq (fun t ht y _ => (DecisionProblem.guess Ω).loss_smul ht y) (Set.indicator_nonneg
        fun i _ => hy i)]
  rwa [h1]

/-- The two experiments that report an even and an odd subset are not equivalent. -/
private lemma not_blackwellEquiv_parity {S : Finset Ω} (hS : 2 ≤ S.card) :
    ¬ parity S hS 1 (by simp) ∼ᴮ parity S hS (-1) (by simp) := by
  let : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  exact fun h => (samePosteriorValue_parity_iff (v := fun b => (DecisionProblem.guess Ω).loss b)
    ((DecisionProblem.guess Ω).continuous_loss.comp continuous_subtype_val) hS).1
    (fun π _ => h.posteriorValue_eq _ π) (mem_jointSets_loss_guess hS)

/-! ### Proposition S1 -/

/-- `v` is Hölder continuous of some exponent `β` with `1 - 1/n < β ≤ 1`. -/
def IsRegularPayoff (v : FinDist Ω → ℝ) : Prop :=
  ∃ β : ℝ≥0, 1 - 1 / (Fintype.card Ω : ℝ) < β ∧ β ≤ 1 ∧ ∃ C : ℝ≥0, HolderWith C β v

omit [DecidableEq Ω] in
/-- The Hölder exponent of a regular payoff is positive. -/
lemma IsRegularPayoff.pos {β : ℝ≥0} (h : 1 - 1 / (Fintype.card Ω : ℝ) < β) : 0 < β := by
  have h1 : (1 : ℝ) ≤ Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have h2 : 1 / (Fintype.card Ω : ℝ) ≤ 1 := (div_le_one (by linarith)).2 h1
  exact_mod_cast (by linarith : (0 : ℝ) < β)

omit [DecidableEq Ω] in
/-- A regular payoff is continuous. -/
lemma IsRegularPayoff.continuous {v : FinDist Ω → ℝ} (h : IsRegularPayoff v) : Continuous v := by
  obtain ⟨β, h1, -, C, h2⟩ := h
  exact h2.continuous (pos h1)

omit [DecidableEq Ω] in
private lemma isRegularPayoff_of_lipschitz {f : (Ω → ℝ) → ℝ}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ y y', |f y - f y'| ≤ C * ∑ i, |y i - y' i|) :
    IsRegularPayoff fun b => f b := by
  classical
  obtain ⟨C, hC0, hC⟩ := h
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  refine ⟨1, by simp [hn], le_rfl, Real.toNNReal (C * Fintype.card Ω), ?_⟩
  rw [holderWith_one]
  refine LipschitzWith.of_dist_le_mul fun b b' => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, mul_assoc]
  refine (hC _ _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  refine (Finset.sum_le_card_nsmul _ _ (dist b b') fun i _ => ?_).trans_eq (by simp)
  rw [← Real.dist_eq]
  exact dist_le_pi_dist (b : Ω → ℝ) b' i

omit [DecidableEq Ω] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] in
/-- Decision loss is regular, including in the presence of ties. -/
lemma isRegularPayoff_loss (d : DecisionProblem Ω A) [d.Continuous] :
    IsRegularPayoff fun b => d.loss b :=
  isRegularPayoff_of_lipschitz (f := d.loss) d.exists_loss_lipschitz

omit [DecidableEq Ω] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] in
/-- The optimized posterior payoff is regular, including in the presence of ties. -/
lemma isRegularPayoff_maxScore (d : DecisionProblem Ω A) [d.Continuous] :
    IsRegularPayoff fun b => d.maxScore b := by
  obtain ⟨B, hB⟩ := d.exists_payoff_bound
  have key : ∀ y y' : Ω → ℝ, d.maxScore y - d.maxScore y' ≤ |B| * ∑ i, |y i - y' i| :=
    fun y y' => by
      obtain ⟨a, ha⟩ := d.exists_score_eq_maxScore y
      rw [← ha]
      refine (sub_le_sub_left (d.score_le_maxScore y' a) _).trans ?_
      rw [DecisionProblem.score, DecisionProblem.score, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sub_mul, mul_comm |B|]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hB a i).trans (le_abs_self B)) (abs_nonneg _)
  refine isRegularPayoff_of_lipschitz (f := d.maxScore)
    ⟨|B|, abs_nonneg _, fun y y' => abs_sub_le_iff.2 ⟨key y y', ?_⟩⟩
  simpa only [abs_sub_comm] using key y' y

omit [DecidableEq Ω] [StandardBorelSpace X] [StandardBorelSpace Y] in
/-- Equality for the optimized posterior payoff is exactly equality of decision values. -/
lemma samePosteriorValue_maxScore_iff (d : DecisionProblem Ω A) [d.Continuous]
    (P : Experiment Ω X) (Q : Experiment Ω Y) :
    SamePosteriorValue (fun b => d.maxScore b) P Q ↔ P ∼[d] Q := by
  simp only [SamePosteriorValue, SameValue, posteriorValue_maxScore]

omit [DecidableEq Ω] [StandardBorelSpace X] [StandardBorelSpace Y] in
private lemma SamePosteriorValue.integral_eq {v : FinDist Ω → ℝ} (hv : Continuous v)
    {P : Experiment Ω X} {Q : Experiment Ω Y}
    (h : SamePosteriorValue v P Q) (y : Ω → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∫ b, homExt v (fun i => y i * b i) ∂P.signalDist
      = ∫ b, homExt v (fun i => y i * b i) ∂Q.signalDist :=
  (homogeneousOn_homExt v).integral_congr (continuousOn_homExt hv)
    (fun π hπ => mul_left_cancel₀ (by simp) (h π hπ)) y hy

omit [DecidableEq Ω] [StandardBorelSpace X] [StandardBorelSpace Y] in
/-- Equality of a continuous posterior payoff extends to every prior, including the boundary. -/
lemma SamePosteriorValue.posteriorValue_eq {v : FinDist Ω → ℝ} (hv : Continuous v)
    {P : Experiment Ω X} {Q : Experiment Ω Y} (h : SamePosteriorValue v P Q) (π : FinDist Ω) :
    posteriorValue v P π = posteriorValue v Q π := by
  rw [posteriorValue, posteriorValue, h.integral_eq hv π π.2.1]

omit [StandardBorelSpace X] [StandardBorelSpace Y] in
/-- The extension of Lemma 2 to Hölder continuous payoffs. -/
private lemma SamePosteriorValue.ratioLaw_eq {v : FinDist Ω → ℝ} (hv : IsRegularPayoff v)
    {P : Experiment Ω X} {Q : Experiment Ω Y} (h : SamePosteriorValue v P Q)
    {S : Finset Ω} (hS : S ∈ jointSets v)
    {k : Ω} (hk : k ∈ S) : ratioLaw S k P.signalDist = ratioLaw S k Q.signalDist := by
  have hc := hv.continuous
  obtain ⟨β, h1, h2, C, h3⟩ := hv
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast (by have := hS.1; omega : 0 < S.card)
  refine recover_ratioLaw (isJointKernel_homExt (IsRegularPayoff.pos h1) h2 h3 S)
    (by exact_mod_cast h2) (lt_of_le_of_lt ?_ h1) hk hS.2
    (integral_interaction_congr (continuousOn_homExt hc) (h.integral_eq hc) S)
  exact sub_le_sub_left (one_div_le_one_div_of_le hcard
    (by exact_mod_cast Finset.card_le_univ S)) 1

omit [StandardBorelSpace X] [StandardBorelSpace Y] in
/-- Equal values for every payoff in `𝒱` imply equal values for `w` if every set of states on which
`w` depends jointly is one on which some payoff in `𝒱` depends jointly. This is the "if" part of
Proposition S1. -/
theorem SamePosteriorValue.of_jointSets_subset {𝒱 : Set (FinDist Ω → ℝ)}
    (h𝒱 : ∀ v ∈ 𝒱, IsRegularPayoff v) {w : FinDist Ω → ℝ} (hw : IsRegularPayoff w)
    (h : jointSets w ⊆ ⋃ v ∈ 𝒱, jointSets v) {P : Experiment Ω X} {Q : Experiment Ω Y}
    (hPQ : ∀ v ∈ 𝒱, SamePosteriorValue v P Q) : SamePosteriorValue w P Q := by
  intro π _
  have hc := hw.continuous
  have hy : ∀ i, 0 ≤ π i := fun i => π.2.1 i
  have hint : ∀ (S : Finset Ω) (κ : Measure (FinDist Ω)) [IsFiniteMeasure κ],
      Integrable (fun b : FinDist Ω => interaction (homExt w) S fun i => π i * b i) κ :=
    fun S κ _ => integrable_comp_mul_belief (continuousOn_interaction (continuousOn_homExt hc) S)
      hy κ
  rw [posteriorValue, posteriorValue]
  refine congrArg _ ?_
  simp only [← sum_interaction (homExt w)]
  rw [integral_finsetSum _ fun S _ => hint S _, integral_finsetSum _ fun S _ => hint S _]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S ∈ jointSets w
  · -- the ratios have the same distribution
    obtain ⟨v, hv, hvS⟩ : ∃ v ∈ 𝒱, S ∈ jointSets v := by simpa using h hS
    obtain ⟨k, hk⟩ : S.Nonempty := Finset.card_pos.1 (by have := hS.1; omega)
    obtain ⟨β, h1, h2, C, h3⟩ := hw
    have hF := isJointKernel_homExt (IsRegularPayoff.pos h1) h2 h3 S
    rw [hF.integral_eq hk hy, hF.integral_eq hk hy, (hPQ v hv).ratioLaw_eq (h𝒱 v hv) hvS hk]
  · by_cases h2 : 2 ≤ S.card
    · -- the payoff does not depend jointly on `S`
      have h0 : ∀ b : FinDist Ω, interaction (homExt w) S (fun i => π i * b i) = 0 := fun b => by
        by_contra hne
        exact hS ⟨h2, _, mul_belief_nonneg hy b, hne⟩
      simp only [h0, integral_zero]
    · -- terms in at most one state are linear
      have hf := homogeneousOn_homExt w
      rcases Finset.card_le_one_iff_subset_singleton.1 (by omega : S.card ≤ 1) with ⟨i, hi⟩
      rcases Finset.subset_singleton_iff.1 hi with rfl | rfl
      · have h0 : ∀ y, interaction (homExt w) ∅ y = 0 := fun y => by
          have : Set.indicator ∅ y = 0 := Set.indicator_empty _
          simp [interaction, this, hf.apply_zero]
        simp only [h0, integral_zero]
      · have hs : (Pi.single i 1 : Ω → ℝ) ∈ Set.Ici 0 := fun j => by
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        have h1 : ∀ b : FinDist Ω, interaction (homExt w) {i} (fun i => π i * b i)
            = b i * (π i * homExt w (Pi.single i 1)) := fun b => by
          rw [interaction_singleton, hf.apply_zero, sub_zero,
            hf (π i * b i) (mul_nonneg (hy i) (b.2.1 i)) _ hs]
          ring
        simp only [h1, integral_mul_const, integral_signalDist]

/-- **Proposition S1 (Equalities for posterior payoffs).** Let `𝒱` be a collection of payoffs on
beliefs and `w` another one, each Hölder continuous of some exponent `β` with `1 - 1/n < β ≤ 1`.
Equal values for every payoff in `𝒱` at every prior imply equal values for `w`, for all
experiments, if and only if every set of states on which `w` depends jointly is one on which some
payoff in `𝒱` depends jointly. -/
theorem samePosteriorValue_imp_iff {𝒱 : Set (FinDist Ω → ℝ)} (h𝒱 : ∀ v ∈ 𝒱, IsRegularPayoff v)
    {w : FinDist Ω → ℝ} (hw : IsRegularPayoff w) :
    (∀ (X Y : Type u) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
        (∀ v ∈ 𝒱, SamePosteriorValue v P Q) → SamePosteriorValue w P Q) ↔
      jointSets w ⊆ ⋃ v ∈ 𝒱, jointSets v := by
  constructor
  · intro h S hS
    by_contra hno
    simp only [Set.mem_iUnion, not_exists] at hno
    exact (samePosteriorValue_parity_iff hw.continuous hS.1).1 (h _ _ _ _ fun v hv =>
      (samePosteriorValue_parity_iff (h𝒱 v hv).continuous hS.1).2 (hno v hv)) hS
  · exact fun h X Y _ _ _ _ P Q hPQ => .of_jointSets_subset h𝒱 hw h hPQ

/-- Equal values for every payoff in `𝒱` imply equivalence if every set of at least two states is
one on which some payoff in `𝒱` depends jointly. -/
theorem BlackwellEquiv.of_samePosteriorValue {𝒱 : Set (FinDist Ω → ℝ)}
    (h𝒱 : ∀ v ∈ 𝒱, IsRegularPayoff v)
    (h : ∀ S : Finset Ω, 2 ≤ S.card → S ∈ ⋃ v ∈ 𝒱, jointSets v) {P : Experiment Ω X}
    {Q : Experiment Ω Y} (hPQ : ∀ v ∈ 𝒱, SamePosteriorValue v P Q) : P ∼ᴮ Q := by
  let : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  let : MeasurableSpace Ω := ⊤
  -- the values for the loss from guessing the state agree
  have h1 := SamePosteriorValue.of_jointSets_subset h𝒱
    (isRegularPayoff_loss (DecisionProblem.guess Ω)) (fun S hS => h S hS.1) hPQ
  refine SameValue.blackwellEquiv DecisionProblem.uniqueOptimal_guess
    (fun i j => DecisionProblem.sameCell_guess.1) fun π hπ => ?_
  have h2 := h1 π hπ
  have h3 : ∀ m : Measure (FinDist Ω),
      Fintype.card Ω * ∫ b, homExt (fun b => (DecisionProblem.guess Ω).loss b)
        (fun i => π i * b i) ∂m
      = Fintype.card Ω * ∫ b, (DecisionProblem.guess Ω).loss (fun i => π i * b i) ∂m := fun m =>
    congrArg _ (integral_congr_ae (Eventually.of_forall fun b =>
      homExt_eq (fun t ht y _ => (DecisionProblem.guess Ω).loss_smul ht y)
        (mul_belief_nonneg (fun i => π.2.1 i) b)))
  rw [value_eq_sub_loss_signalDist, value_eq_sub_loss_signalDist, ← h3, ← h3]
  exact congrArg _ h2

/-- **Proposition S1, last statement.** The values for the payoffs in `𝒱` determine every
experiment up to equivalence if and only if every set of at least two states is one on which some
payoff in `𝒱` depends jointly. -/
theorem blackwellEquiv_of_samePosteriorValue_iff {𝒱 : Set (FinDist Ω → ℝ)}
    (h𝒱 : ∀ v ∈ 𝒱, IsRegularPayoff v) :
    (∀ (X Y : Type u) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
        (∀ v ∈ 𝒱, SamePosteriorValue v P Q) → P ∼ᴮ Q) ↔
      ∀ S : Finset Ω, 2 ≤ S.card → S ∈ ⋃ v ∈ 𝒱, jointSets v := by
  constructor
  · intro h S hS
    by_contra hno
    simp only [Set.mem_iUnion, not_exists] at hno
    exact not_blackwellEquiv_parity hS (h _ _ _ _ fun v hv =>
      (samePosteriorValue_parity_iff (h𝒱 v hv).continuous hS).2 (hno v hv))
  · exact fun h X Y _ _ _ _ P Q hPQ => .of_samePosteriorValue h𝒱 h hPQ

/-! ### The two forms of an optimized payoff -/

section LinearPart

/-- On at least two states, a linear function has no joint part. Hence `𝓘` only depends on the
payoff up to a linear function, and the loss and the optimized payoff have the same `𝓘`. -/
lemma jointSets_eq_of_add_eq {v w : FinDist Ω → ℝ} (c : Ω → ℝ) (s : ℝ) (hs : s ≠ 0)
    (h : ∀ b, v b = s * w b + ∑ i, b i * c i) : jointSets v = jointSets w := by
  have key : ∀ S : Finset Ω, 2 ≤ S.card → ∀ y ∈ Set.Ici 0,
      interaction (homExt v) S y = s * interaction (homExt w) S y := by
    intro S hS y hy
    have h1 : ∀ z ∈ Set.Ici 0, homExt v z = s * homExt w z + ∑ i, z i * c i := by
      intro z hz
      have h2 : homExt (fun b : FinDist Ω => ∑ i, b i * c i) z = ∑ i, z i * c i :=
        homExt_eq (f := fun y => ∑ i, y i * c i)
          (fun t _ y _ => by simp [Finset.mul_sum, mul_assoc]) hz
      rw [← h2, homExt, homExt, homExt, h]; ring
    have h3 := DecisionProblem.interaction_linear_eq_zero c hS y
    rw [interaction] at h3 ⊢
    rw [Finset.sum_congr rfl fun T _ => by rw [h1 _ (Set.indicator_nonneg fun i _ => hy i),
      mul_add],
      Finset.sum_add_distrib, h3, add_zero, interaction, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => by ring
  ext S
  refine and_congr_right fun hS => exists_congr fun y => and_congr_right fun hy => ?_
  rw [key S hS y hy, mul_ne_zero_iff, and_iff_right hs]

omit [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [TopologicalSpace A] in
/-- The functions `h_d` and `ℓ_d` depend jointly on the same sets of states. -/
lemma jointSets_maxScore_eq_loss (d : DecisionProblem Ω A) :
    jointSets (fun b => d.maxScore b) = jointSets fun b => d.loss b :=
  jointSets_eq_of_add_eq d.bestPayoff (-1) (by norm_num) fun b => by
    simp only [DecisionProblem.loss]; ring

end LinearPart

end MathEconLib.Information
