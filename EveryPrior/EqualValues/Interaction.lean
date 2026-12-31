/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Loss

/-!
# The part of a function that depends jointly on a set of states

## Main definitions

* `HomogeneousOn f`: `f` is positively homogeneous of degree one on nonnegative weights.
* `interaction f S`: for `f : (Ω → ℝ) → ℝ` and a finite set `S` of states, the alternating sum
  `f_S(y) = ∑ T ⊆ S, (-1)^(|S| - |T|) f(y_T)` of eq. (A.1). Here `y_T = Set.indicator T y` sets the
  entries outside `T` to zero.

## Main statements

* `interaction_eq_zero_of_apply_eq_zero`: `f_S` vanishes if a coordinate in `S` is zero.
* `abs_interaction_le`: if `f` is Lipschitz, then `|f_S(y)| ≤ C min_{i ∈ S} y_i`.
* `DecisionProblem.exists_interaction_loss_ne_zero_iff` (**Lemma 1**): `(ℓ_d)_S` is nonzero
  somewhere if and only if `S` meets two or more cells of `𝒞_d`.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Lemma 1 and eq. (A.1).
-/

@[expose] public section

open Filter Topology TopologicalSpace MathEconLib.Probability

namespace MathEconLib.Information

variable {Ω : Type*}

/-- `f` is positively homogeneous of degree one on nonnegative weights. -/
def HomogeneousOn (f : (Ω → ℝ) → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ y ∈ Set.Ici 0, f (t • y) = t * f y

variable [DecidableEq Ω]

/-- The part `f_S` of `f` that depends jointly on all the coordinates in `S` (eq. (A.1)). For
`T ⊆ S` the sign `(-1)^(|S| - |T|)` is written as `(-1)^|S \ T|`. -/
noncomputable def interaction (f : (Ω → ℝ) → ℝ) (S : Finset Ω) (y : Ω → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * f (Set.indicator ↑T y)

omit [DecidableEq Ω] in
/-- Setting the entries outside `S` to zero is continuous. -/
lemma continuous_indicator (S : Finset Ω) :
    Continuous fun y : Ω → ℝ => Set.indicator ↑S y :=
  continuous_pi fun i => by by_cases h : i ∈ S <;> simp [h, continuous_apply, continuous_const]

/-- `f_S` only depends on the coordinates in `S`. -/
lemma interaction_indicator (f : (Ω → ℝ) → ℝ) (S : Finset Ω) (y : Ω → ℝ) :
    interaction f S (Set.indicator ↑S y) = interaction f S y :=
  Finset.sum_congr rfl fun T hT => by
    rw [Set.indicator_indicator,
      Set.inter_eq_self_of_subset_left (Finset.coe_subset.2 (Finset.mem_powerset.1 hT))]

omit [DecidableEq Ω] in
/-- Setting the entries outside `S` to zero is homogeneous. -/
lemma indicator_smul (S : Finset Ω) (t : ℝ) (y : Ω → ℝ) :
    Set.indicator ↑S (t • y) = t • Set.indicator ↑S y :=
  Set.indicator_const_smul _ t y

omit [DecidableEq Ω] in
/-- A homogeneous function is zero at zero. -/
lemma HomogeneousOn.apply_zero {f : (Ω → ℝ) → ℝ} (hf : HomogeneousOn f) : f 0 = 0 := by
  simpa using hf 0 le_rfl 0 fun _ => le_rfl

/-- The joint part `f_S` of a homogeneous function is homogeneous. -/
lemma HomogeneousOn.interaction {f : (Ω → ℝ) → ℝ} (hf : HomogeneousOn f)
    (S : Finset Ω) : HomogeneousOn (interaction f S) := by
  intro t ht y hy
  simp only [MathEconLib.Information.interaction, indicator_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [hf t ht _ (Set.indicator_nonneg fun i _ => hy i)]
  ring

/-- The joint part `f_S` of a function that is continuous on nonnegative weights is so too. -/
lemma continuousOn_interaction {f : (Ω → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (S : Finset Ω) :
    ContinuousOn (interaction f S) (Set.Ici 0) := by
  exact continuousOn_finsetSum _ fun T _ => continuousOn_const.mul
    (hf.comp (continuous_indicator T).continuousOn fun _ hy => Set.indicator_nonneg fun i _ => hy i)

/-- Pair the terms of the alternating sum with and without a given coordinate. -/
lemma interaction_eq_sum_erase (f : (Ω → ℝ) → ℝ) {S : Finset Ω} {j : Ω} (hj : j ∈ S)
    (y : Ω → ℝ) :
    interaction f S y = ∑ T ∈ (S.erase j).powerset,
      (-1) ^ ((S.erase j) \ T).card * (f (Set.indicator ↑(insert j T) y)
        - f (Set.indicator ↑T y)) := by
  have hS : S = insert j (S.erase j) := (Finset.insert_erase hj).symm
  conv_lhs => rw [interaction, hS]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase j S), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hjT : j ∉ T := fun h => Finset.notMem_erase j S (Finset.mem_powerset.1 hT h)
  have h1 : (insert j (S.erase j) \ T).card = ((S.erase j) \ T).card + 1 := by
    rw [Finset.insert_sdiff_of_notMem _ hjT, Finset.card_insert_of_notMem]
    simp
  have h2 : insert j (S.erase j) \ insert j T = (S.erase j) \ T := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; grind
  rw [h1, h2, pow_succ]; ring

/-- `f_S` vanishes if any coordinate in `S` is zero. -/
lemma interaction_eq_zero_of_apply_eq_zero (f : (Ω → ℝ) → ℝ) {S : Finset Ω} {j : Ω} (hj : j ∈ S)
    {y : Ω → ℝ} (hy : y j = 0) : interaction f S y = 0 := by
  rw [interaction_eq_sum_erase f hj]
  refine Finset.sum_eq_zero fun T hT => ?_
  have : Set.indicator ↑(insert j T) y = Set.indicator ↑T y := by
    ext i
    by_cases hi : i = j
    · subst hi; simp [Set.indicator, hy]
    · simp [Set.indicator, hi]
  rw [this, sub_self, mul_zero]

/-- If changing one coordinate changes `f` by at most `B`, then `|f_S| ≤ 2^{|S|-1} B`. -/
lemma abs_interaction_le_of_forall (f : (Ω → ℝ) → ℝ) {S : Finset Ω} {j : Ω} (hj : j ∈ S)
    (y : Ω → ℝ) {B : ℝ}
    (hB : ∀ T ⊆ S.erase j, |f (Set.indicator ↑(insert j T) y) - f (Set.indicator ↑T y)| ≤ B) :
    |interaction f S y| ≤ 2 ^ (S.erase j).card * B := by
  rw [interaction_eq_sum_erase f hj]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ T ∈ (S.erase j).powerset, |(-1 : ℝ) ^ ((S.erase j) \ T).card
      * (f (Set.indicator ↑(insert j T) y) - f (Set.indicator ↑T y))| ≤ B := fun T hT => by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hB T (Finset.mem_powerset.1 hT)
  refine (Finset.sum_le_sum this).trans_eq ?_
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
  push_cast; ring

section Lipschitz

variable [Fintype Ω]

/-- If `f` is Lipschitz, then `f_S` is bounded by a multiple of every coordinate in `S`. -/
lemma abs_interaction_le {f : (Ω → ℝ) → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ y y', |f y - f y'| ≤ C * ∑ i, |y i - y' i|) {S : Finset Ω} {j : Ω} (hj : j ∈ S)
    (y : Ω → ℝ) : |interaction f S y| ≤ 2 ^ Fintype.card Ω * C * |y j| := by
  have h1 : ∀ T ⊆ S.erase j, |f (Set.indicator ↑(insert j T) y) - f (Set.indicator ↑T y)| ≤ C
    * |y j| :=
    fun T hT => by
    refine (hC _ _).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) hC0)
    have hjT : j ∉ T := fun h => Finset.notMem_erase j S (hT h)
    rw [Finset.sum_eq_single j]
    · simp [Set.indicator, hjT]
    · intro i _ hij; simp [Set.indicator, hij]
    · simp
  refine (abs_interaction_le_of_forall f hj y h1).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC0 (abs_nonneg _))
  exact pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ _)

end Lipschitz

/-! ### Lemma 1 -/

namespace DecisionProblem

variable {A : Type*} [Fintype Ω] [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [Nonempty A] {d : DecisionProblem Ω A} [d.Continuous]

omit [MetrizableSpace A] in
/-- If the states in `S` share an optimal action, then the loss does not depend on them jointly. -/
private lemma interaction_loss_eq_zero_of_common {S : Finset Ω} {a : A}
    (ha : ∀ i ∈ S, a ∈ d.optimalIn i) {y : Ω → ℝ} (hy : ∀ i, 0 ≤ y i) :
    interaction d.loss S y = 0 := by
  refine Finset.sum_eq_zero fun T hT => ?_
  rw [d.loss_eq_zero_of_common (Set.indicator_nonneg fun i _ => hy i) (a := a) fun i hi => ?_,
    mul_zero]
  by_cases h : i ∈ T
  · exact ha i (Finset.mem_powerset.1 hT h)
  · simp [Set.indicator, h] at hi

omit [MetrizableSpace A] [DecidableEq Ω] in
/-- The loss on two states in different cells is positive. -/
private lemma loss_pos_of_not_sameCell {i j : Ω} (hij : ¬ d.SameCell i j) {y : Ω → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hi : 0 < y i) (hj : 0 < y j) : 0 < d.loss y := by
  refine (d.loss_nonneg hy).lt_of_ne fun h => ?_
  obtain ⟨a, ha⟩ := d.exists_common_of_loss_eq_zero hy h.symm
  exact hij ⟨a, ha i hi, ha j hj⟩

/-- As state `j` becomes very likely, the loss tends to the regret of the optimal action in `j` in
the other states. -/
private lemma tendsto_loss_add_single (hd : d.UniqueOptimal) {j : Ω} {a : A}
    (ha : a ∈ d.optimalIn j) {y : Ω → ℝ} (hy : ∀ i, 0 ≤ y i) :
    Tendsto (fun t : ℕ => d.loss (y + (t : ℝ) • Pi.single j 1)) atTop
      (𝓝 (∑ i, y i * d.regret a i)) := by
  set L := ∑ i, y i * d.regret a i with hL
  have hmono : Monotone fun t : ℕ => d.loss (y + (t : ℝ) • Pi.single j 1) := by
    intro s t hst
    refine d.loss_mono fun i => ?_
    have h1 : (0 : ℝ) ≤ (Pi.single j (1 : ℝ) : Ω → ℝ) i := by
      by_cases h : i = j <;> simp [h]
    have h2 : (s : ℝ) ≤ t := by exact_mod_cast hst
    simpa using mul_le_mul_of_nonneg_right h2 h1
  have hval : ∀ (t : ℕ) (a' : A),
      ∑ i, (y + (t : ℝ) • (Pi.single j 1 : Ω → ℝ)) i * d.regret a' i
        = ∑ i, y i * d.regret a' i + t * d.regret a' j := fun t a' => by
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]
  have hub : ∀ t : ℕ, d.loss (y + (t : ℝ) • Pi.single j 1) ≤ L := fun t => by
    refine (d.loss_le _ a).trans_eq ?_
    rw [hval, d.regret_eq_zero_iff.2 ha, mul_zero, add_zero]
  -- minimizing actions and a limit point
  choose b hb using fun t : ℕ => d.exists_loss_eq (y + (t : ℝ) • (Pi.single j 1 : Ω → ℝ))
  obtain ⟨b₀, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq b
  have hreg0 : d.regret b₀ j = 0 := by
    have h1 : ∀ t : ℕ, (t : ℝ) * d.regret (b t) j ≤ L := fun t => by
      have h2 := hub t
      rw [hb t, hval] at h2
      have : 0 ≤ ∑ i, y i * d.regret (b t) i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (d.regret_nonneg _ i)
      linarith
    have h3 : Tendsto (fun n => d.regret (b (φ n)) j) atTop (𝓝 (d.regret b₀ j)) :=
      ((d.continuous_regret j).tendsto b₀).comp hlim
    have h4 : Tendsto (fun n => d.regret (b (φ n)) j) atTop (𝓝 0) := by
      have h5 : Tendsto (fun n => L / (φ n : ℝ)) atTop (𝓝 0) :=
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).const_div_atTop L
      refine squeeze_zero' (Eventually.of_forall fun n => d.regret_nonneg _ _) ?_ h5
      filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < φ n := by exact_mod_cast hn
      rw [le_div_iff₀ this, mul_comm]
      exact h1 _
    exact tendsto_nhds_unique h3 h4
  have hpay : ∀ i, d.regret b₀ i = d.regret a i := fun i => by
    rw [regret, regret, hd j b₀ (d.regret_eq_zero_iff.1 hreg0) a ha]
  have hsub : Tendsto (fun n => d.loss (y + (φ n : ℝ) • Pi.single j 1)) atTop (𝓝 L) := by
    have h1 : Tendsto (fun n => ∑ i, y i * d.regret (b (φ n)) i) atTop (𝓝 L) := by
      rw [hL]
      simp_rw [← hpay]
      exact tendsto_finsetSum _ fun i _ =>
        (((d.continuous_regret i).tendsto b₀).comp hlim).const_mul _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
      fun n => hub _
    simp only
    rw [hb (φ n), hval]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (φ n)) (d.regret_nonneg (b (φ n)) j)
    linarith
  exact (tendsto_iff_tendsto_subseq_of_monotone hmono hφ.tendsto_atTop).2 hsub

/-- An alternating sum over at least two coordinates cancels linear terms. -/
lemma interaction_linear_eq_zero (c : Ω → ℝ) {S : Finset Ω} (hS : 2 ≤ S.card) (y : Ω → ℝ) :
    interaction (fun y => ∑ i, y i * c i) S y = 0 := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hS
  rw [interaction_eq_sum_erase _ hj]
  -- the difference in coordinate `j` does not depend on `T`
  have hdiff : ∀ T ∈ (S.erase j).powerset, (∑ k, Set.indicator ↑(insert j T) y k * c k)
      - ∑ k, Set.indicator ↑T y k * c k = y j * c j := fun T hT => by
    have hjT : j ∉ T := fun h => Finset.notMem_erase j S (Finset.mem_powerset.1 hT h)
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp [Set.indicator, hjT]
    · intro k _ hkj; simp [Set.indicator, hkj]
    · simp
  rw [Finset.sum_congr rfl fun T hT => by rw [hdiff T hT], ← Finset.sum_mul]
  have hne : (S.erase j).Nonempty := ⟨i, Finset.mem_erase.2 ⟨hij, hi⟩⟩
  have h0 : ∑ T ∈ (S.erase j).powerset, (-1 : ℝ) ^ ((S.erase j) \ T).card = 0 := by
    have h1 : ∑ T ∈ (S.erase j).powerset, (-1 : ℝ) ^ ((S.erase j) \ T).card
        = ∑ T ∈ (S.erase j).powerset, (-1 : ℝ) ^ T.card := by
      refine Finset.sum_bij' (fun T _ => (S.erase j) \ T) (fun T _ => (S.erase j) \ T)
        ?_ ?_ ?_ ?_ ?_
      · intro T _; exact Finset.mem_powerset.2 Finset.sdiff_subset
      · intro T _; exact Finset.mem_powerset.2 Finset.sdiff_subset
      · intro T hT; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hT)
      · intro T hT; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hT)
      · intro T _; rfl
    rw [h1]
    have := Finset.sum_powerset_neg_one_pow_card_of_nonempty hne
    exact_mod_cast this
  rw [h0, zero_mul]

/-- The induction step of Lemma 1: adding a state preserves joint dependence. -/
private lemma exists_interaction_ne_zero_insert (hd : d.UniqueOptimal) {S : Finset Ω}
    (hS : 2 ≤ S.card)
    {j : Ω} (hj : j ∉ S) {y : Ω → ℝ} (hy : ∀ i, 0 ≤ y i) (hne : interaction d.loss S y ≠ 0) :
    ∃ y' : Ω → ℝ, (∀ i, 0 ≤ y' i) ∧ interaction d.loss (insert j S) y' ≠ 0 := by
  by_contra! hcon
  apply hne
  obtain ⟨a, ha⟩ := d.optimalIn_nonempty j
  -- restrict `y` to `S`
  set z := Set.indicator ↑S y with hz
  have hz0 : ∀ i, 0 ≤ z i := Set.indicator_nonneg fun i _ => hy i
  have hzT : ∀ T ⊆ S, ∀ t : ℝ, Set.indicator ↑(insert j T) (z + t • Pi.single j 1)
      = Set.indicator ↑T z + t • Pi.single j 1 := fun T hT t => by
    have hjT : j ∉ T := fun h => hj (hT h)
    ext i
    by_cases hi : i = j
    · subst hi; simp [Set.indicator, hjT, hz, hj]
    · simp [Set.indicator, hi]
  have hzT' : ∀ T ⊆ S, ∀ t : ℝ, Set.indicator ↑T (z + t • Pi.single j 1) = Set.indicator ↑T z :=
      fun T hT t => by
    have hjT : j ∉ T := fun h => hj (hT h)
    ext i
    by_cases hi : i = j
    · subst hi; simp [Set.indicator, hjT]
    · simp [Set.indicator, hi]
  have hexp : ∀ t : ℕ, interaction d.loss (insert j S) (z + (t : ℝ) • Pi.single j 1)
      = ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * d.loss (Set.indicator ↑T z
        + (t : ℝ) • Pi.single j 1)
        - interaction d.loss S z := fun t => by
    rw [interaction_eq_sum_erase _ (Finset.mem_insert_self j S), Finset.erase_insert hj,
      interaction, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [hzT T (Finset.mem_powerset.1 hT), hzT' T (Finset.mem_powerset.1 hT), mul_sub]
  have hlim : Tendsto (fun t : ℕ => interaction d.loss (insert j S)
      (z + (t : ℝ) • Pi.single j 1)) atTop
      (𝓝 (interaction (fun y => ∑ i, y i * d.regret a i) S z - interaction d.loss S z)) := by
    simp only [hexp]
    refine Tendsto.sub_const (tendsto_finsetSum _ fun T _ => Tendsto.const_mul _ ?_) _
    exact tendsto_loss_add_single hd ha (Set.indicator_nonneg fun i _ => hz0 i)
  have hzero : ∀ t : ℕ, interaction d.loss (insert j S) (z + (t : ℝ) • Pi.single j 1) = 0 :=
    fun t => hcon _ fun i => by
      have h1 : (0 : ℝ) ≤ (Pi.single j (1 : ℝ) : Ω → ℝ) i := by
        by_cases h : i = j <;> simp [h]
      have := hz0 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
  simp only [hzero] at hlim
  rw [interaction_linear_eq_zero _ hS, zero_sub] at hlim
  have := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [← interaction_indicator]
  linarith

/-- **Lemma 1.** Suppose that there is a unique optimal action in `d` for each known state, and let
`|S| ≥ 2`. Then `(ℓ_d)_S` is nonzero somewhere if and only if `S` meets two or more cells. -/
theorem exists_interaction_loss_ne_zero_iff (hd : d.UniqueOptimal) {S : Finset Ω}
    (hS : 2 ≤ S.card) :
    (∃ y : Ω → ℝ, (∀ i, 0 ≤ y i) ∧ interaction d.loss S y ≠ 0) ↔
      ∃ i ∈ S, ∃ j ∈ S, ¬ d.SameCell i j := by
  constructor
  · rintro ⟨y, hy, hne⟩
    by_contra! hcon
    obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, ha⟩ := d.optimalIn_nonempty i
    exact hne (interaction_loss_eq_zero_of_common
      (fun j hj => (hd.sameCell_iff ha).1 (hcon i hi j hj)) hy)
  · rintro ⟨i, hi, j, hj, hij⟩
    have hijne : i ≠ j := fun h => hij (h ▸ d.sameCell_self i)
    have hsub : ({i, j} : Finset Ω) ⊆ S := by
      intro k hk; rcases Finset.mem_insert.1 hk with h | h
      · exact h ▸ hi
      · exact Finset.mem_singleton.1 h ▸ hj
    -- start from the pair and add one state at a time
    have key : ∀ R : Finset Ω, Disjoint ({i, j} : Finset Ω) R →
        ∃ y : Ω → ℝ, (∀ k, 0 ≤ y k) ∧ interaction d.loss ({i, j} ∪ R) y ≠ 0 := by
      intro R
      induction R using Finset.induction_on with
      | empty =>
        intro _
        refine ⟨fun _ => 1, fun _ => zero_le_one, ?_⟩
        have hzero : ∀ k, d.loss (Set.indicator {k} fun _ => 1) = 0 := fun k => by
          obtain ⟨a, ha⟩ := d.optimalIn_nonempty k
          refine d.loss_eq_zero_of_common (Set.indicator_nonneg fun _ _ => zero_le_one) (a := a)
            fun l hl => ?_
          by_cases h : l = k
          · exact h ▸ ha
          · simp [Set.indicator, h] at hl
        have hempty : Set.indicator ∅ (fun _ : Ω => (1 : ℝ)) = 0 := Set.indicator_empty _
        rw [Finset.union_empty, interaction_eq_sum_erase _ (Finset.mem_insert_self i {j}),
          Finset.erase_insert (by simpa using hijne)]
        have hps : ({j} : Finset Ω).powerset = {∅, {j}} := by
          ext T; simp [Finset.subset_singleton_iff]
        rw [hps, Finset.sum_pair (by simp)]
        simp only [Finset.coe_empty, Finset.coe_singleton, Finset.coe_insert, hzero, hempty,
          d.loss_zero, insert_empty_eq, sub_self, mul_zero, zero_add,
          sub_zero, Finset.sdiff_self, Finset.card_empty, pow_zero, one_mul]
        exact (loss_pos_of_not_sameCell (y := Set.indicator {i, j} fun _ => 1) hij
          (Set.indicator_nonneg fun _ _ => zero_le_one) (by simp) (by simp)).ne'
      | insert k R hk ih =>
        intro hdisj
        rw [Finset.disjoint_insert_right] at hdisj
        obtain ⟨y, hy, hne⟩ := ih hdisj.2
        rw [Finset.union_insert]
        refine exists_interaction_ne_zero_insert hd ?_ ?_ hy hne
        · refine le_trans ?_ (Finset.card_le_card Finset.subset_union_left)
          rw [Finset.card_pair hijne]
        · simp only [Finset.mem_union, not_or]; exact ⟨hdisj.1, hk⟩
    have := key (S \ {i, j}) Finset.disjoint_sdiff
    rwa [Finset.union_sdiff_of_subset hsub] at this

end DecisionProblem

end MathEconLib.Information
