/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.EqualValues.PosteriorPayoffs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The logarithmic score

## Main definitions

* `logScore`: the payoff `v(p) = ∑ i, p_i log p_i` on beliefs.
* `mutualInformation P π`: the mutual information between the state and the signal.

## Main statements

* `holderWith_logScore`: the score is Hölder continuous of every exponent in `(0, 1)`.
* `mem_jointSets_logScore`: it depends jointly on every set of at least two states.
* `logScore_determines`, `mutualInformation_determines`: the expected score, or the mutual
  information between the state and the signal, known at every prior, identifies the experiment
  (**Example S2**).

## Implementation notes

The paper takes a mixed derivative. Here `iterDiff` is the corresponding iterated difference.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section S.1.
-/

@[expose] public section

open MeasureTheory Filter Topology MathEconLib.Probability
open scoped ENNReal NNReal

namespace MathEconLib.Information

/-! ### Iterated differences -/

section Differences

variable {ι : Type*} [DecidableEq ι]

/-- The iterated difference of `g` at `x` with steps `y i`, `i ∈ S`. -/
private noncomputable def iterDiff (g : ℝ → ℝ) (S : Finset ι) (y : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * g (x + ∑ i ∈ T, y i)

private lemma iterDiff_insert (g : ℝ → ℝ) {S : Finset ι} {j : ι} (hj : j ∉ S) (y : ι → ℝ) (x : ℝ) :
    iterDiff g (insert j S) y x = iterDiff g S y (x + y j) - iterDiff g S y x := by
  rw [iterDiff, Finset.sum_powerset_insert hj, iterDiff, iterDiff, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hjT : j ∉ T := fun h => hj (Finset.mem_powerset.1 hT h)
  have h1 : (insert j S \ T).card = (S \ T).card + 1 := by
    rw [Finset.insert_sdiff_of_notMem _ hjT, Finset.card_insert_of_notMem]
    simp [hj]
  have h2 : insert j S \ insert j T = S \ T := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_insert]; grind
  rw [h1, h2, pow_succ, Finset.sum_insert hjT, ← add_assoc]; ring

private lemma hasDerivAt_iterDiff {g g' : ℝ → ℝ} (hg : ∀ x, 0 < x → HasDerivAt g (g' x) x)
    {S : Finset ι} {y : ι → ℝ} (hy : ∀ i ∈ S, 0 < y i) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iterDiff g S y) (iterDiff g' S y x) x := by
  refine HasDerivAt.fun_sum fun T hT => HasDerivAt.const_mul _ ?_
  have h1 : 0 < x + ∑ i ∈ T, y i := add_pos_of_pos_of_nonneg hx
    (Finset.sum_nonneg fun i hi => (hy i (Finset.mem_powerset.1 hT hi)).le)
  exact (hg _ h1).comp_add_const x (∑ i ∈ T, y i)

/-- The iterated differences of `x ^ (-(m + 1))` alternate in sign. -/
private lemma iterDiff_inv_pow_pos {S : Finset ι} {y : ι → ℝ} (hy : ∀ i ∈ S, 0 < y i) :
    ∀ (m : ℕ) (x : ℝ), 0 < x →
      0 < (-1) ^ S.card * iterDiff (fun x => (x ^ (m + 1))⁻¹) S y x := by
  induction S using Finset.induction_on with
  | empty =>
    intro m x hx
    suffices 0 < (x ^ (m + 1))⁻¹ by simpa [iterDiff] using this
    positivity
  | insert j S hj ih =>
    intro m x hx
    have hyj := hy j (Finset.mem_insert_self j S)
    have hyS : ∀ i ∈ S, 0 < y i := fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have hd : ∀ z : ℝ, 0 < z → HasDerivAt (fun x : ℝ => (x ^ (m + 1))⁻¹)
        (-(m + 1) * (z ^ (m + 1 + 1))⁻¹) z := fun z hz => by
      have h1 := (hasDerivAt_pow (m + 1) z).inv (pow_ne_zero _ hz.ne')
      convert h1 using 1
      simp only [Nat.add_sub_cancel]; push_cast; field_simp; ring
    have hD : ∀ z : ℝ, 0 < z → HasDerivAt (iterDiff (fun x => (x ^ (m + 1))⁻¹) S y)
        (-(m + 1) * iterDiff (fun x => (x ^ (m + 1 + 1))⁻¹) S y z) z := fun z hz => by
      have h1 := hasDerivAt_iterDiff hd hyS hz
      convert h1 using 1
      simp only [iterDiff, Finset.mul_sum]
      exact Finset.sum_congr rfl fun T _ => by ring
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope _ _ (show x < x + y j by linarith)
      (fun z hz => (hD z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
      fun z hz => hD z (hx.trans hz.1)
    have hc0 : 0 < c := hx.trans hc.1
    have h1 := ih hyS (m + 1) c hc0
    rw [iterDiff_insert _ hj, Finset.card_insert_of_notMem hj, pow_succ]
    rw [add_sub_cancel_left, eq_div_iff hyj.ne'] at hc'
    rw [← hc']
    have h2 : (0 : ℝ) < m + 1 := by positivity
    have h3 := mul_pos (mul_pos h2 hyj) h1
    linarith [h3]

/-- The iterated differences of `x log x` at zero with two or more steps do not vanish. -/
private lemma iterDiff_mul_log_ne_zero {S : Finset ι} (hS : 2 ≤ S.card) {y : ι → ℝ}
    (hy : ∀ i ∈ S, 0 < y i) : iterDiff (fun x => x * Real.log x) S y 0 ≠ 0 := by
  obtain ⟨j, hj⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨S', hjS', rfl⟩ : ∃ S', j ∉ S' ∧ insert j S' = S :=
    ⟨S.erase j, Finset.notMem_erase j S, Finset.insert_erase hj⟩
  rw [Finset.card_insert_of_notMem hjS'] at hS
  obtain ⟨k, hk⟩ : S'.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨R, hkR, rfl⟩ : ∃ R, k ∉ R ∧ insert k R = S' :=
    ⟨S'.erase k, Finset.notMem_erase k S', Finset.insert_erase hk⟩
  have hyj := hy j (Finset.mem_insert_self _ _)
  have hyS' : ∀ i ∈ insert k R, 0 < y i := fun i hi => hy i (Finset.mem_insert_of_mem hi)
  have hyk := hyS' k (Finset.mem_insert_self _ _)
  have hyR : ∀ i ∈ R, 0 < y i := fun i hi => hyS' i (Finset.mem_insert_of_mem hi)
  -- the first step
  have hd1 : ∀ z : ℝ, 0 < z → HasDerivAt (fun x => x * Real.log x) (Real.log z + 1) z :=
    fun z hz => Real.hasDerivAt_mul_log hz.ne'
  have hc1 : Continuous (iterDiff (fun x => x * Real.log x) (insert k R) y) :=
    continuous_finsetSum _ fun T _ => continuous_const.mul
      (Real.continuous_mul_log.comp (continuous_id.add continuous_const))
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope _ _ (show (0 : ℝ) < 0 + y j by linarith)
    hc1.continuousOn fun z hz => hasDerivAt_iterDiff hd1 hyS' hz.1
  -- the second step
  have hd2 : ∀ z : ℝ, 0 < z → HasDerivAt (fun x => Real.log x + 1) ((z ^ (0 + 1))⁻¹) z :=
    fun z hz => by simpa using (Real.hasDerivAt_log hz.ne').add_const 1
  obtain ⟨e, he, he'⟩ := exists_hasDerivAt_eq_slope _ _ (show c < c + y k by linarith)
    (fun z hz => (hasDerivAt_iterDiff hd2 hyR
      (hc.1.trans_le hz.1)).continuousAt.continuousWithinAt)
    fun z hz => hasDerivAt_iterDiff hd2 hyR (hc.1.trans hz.1)
  have h1 := iterDiff_inv_pow_pos hyR 0 e (hc.1.trans he.1)
  have h2 : iterDiff (fun x => (x ^ (0 + 1))⁻¹) R y e ≠ 0 := fun h => by
    rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  rw [iterDiff_insert _ hjS']
  intro h0
  rw [h0, zero_div, iterDiff_insert _ hkR] at hc'
  rw [hc', zero_div] at he'
  exact h2 he'

end Differences

variable {Ω X Y : Type*} [Fintype Ω] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Y]

/-! ### The logarithmic score -/

/-- The logarithmic score `v(p) = ∑ i, p_i log p_i`, with `0 log 0 = 0`. -/
noncomputable def logScore (b : FinDist Ω) : ℝ := ∑ i, b i * Real.log (b i)

/-- `x log x` is Hölder continuous on `[0, 1]` of every exponent less than one. -/
private lemma abs_mul_log_sub_le {β : ℝ} (hβ1 : β < 1) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hβ0 : 0 < β) :
    |p * Real.log p - q * Real.log q| ≤ (1 - β)⁻¹ * |p - q| ^ β := by
  wlog hpq : p ≤ q generalizing p q
  · rw [abs_sub_comm, abs_sub_comm p q]
    exact this hq0 hq1 hp0 hp1 (le_of_not_ge hpq)
  rcases hpq.eq_or_lt with rfl | hpq
  · simp [Real.zero_rpow hβ0.ne']
  have hq : 0 < q := hp0.trans_lt hpq
  set δ := q - p with hδ
  have hδ0 : 0 < δ := sub_pos.2 hpq
  have hδ1 : δ ≤ 1 := by linarith
  have hβ' : 0 < 1 - β := by linarith
  rw [abs_sub_comm p q, ← hδ, abs_of_pos hδ0]
  have h1 : δ ≤ (1 - β)⁻¹ * δ ^ β := by
    have h2 : δ ≤ δ ^ β := by
      conv_lhs => rw [← Real.rpow_one δ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hβ1.le
    have h3 : 1 ≤ (1 - β)⁻¹ := (one_le_inv₀ hβ').2 (by linarith)
    exact h2.trans (le_mul_of_one_le_left (Real.rpow_nonneg hδ0.le _) h3)
  have h2 : -(δ * Real.log δ) ≤ (1 - β)⁻¹ * δ ^ β := by
    have h3 := Real.log_le_rpow_div (inv_nonneg.2 hδ0.le) hβ'
    rw [Real.log_inv] at h3
    calc -(δ * Real.log δ) = δ * -Real.log δ := by ring
      _ ≤ δ * (δ⁻¹ ^ (1 - β) / (1 - β)) := mul_le_mul_of_nonneg_left h3 hδ0.le
      _ = (1 - β)⁻¹ * δ ^ β := by
        rw [Real.inv_rpow hδ0.le, Real.rpow_sub hδ0, Real.rpow_one]
        have := (Real.rpow_pos_of_pos hδ0 β).ne'
        field_simp
  rw [abs_le]
  constructor
  · -- `q log q - p log p ≤ q - p`
    refine le_trans (neg_le_neg h1) ?_
    rcases hp0.eq_or_lt with rfl | hp
    · have := mul_nonpos_of_nonneg_of_nonpos hq.le (Real.log_nonpos hq.le hq1)
      simp only [zero_mul]; linarith
    · have h4 := Real.log_le_sub_one_of_pos (div_pos hq hp)
      rw [Real.log_div hq.ne' hp.ne'] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 hp.le
      have h6 : p * (q / p - 1) = q - p := by field_simp
      have h7 := mul_nonpos_of_nonneg_of_nonpos hδ0.le (Real.log_nonpos hq.le hq1)
      rw [hδ] at h7 ⊢
      nlinarith
  · -- `p log p - q log q ≤ -δ log δ`
    refine le_trans ?_ h2
    have h4 : Real.log δ ≤ Real.log q := Real.log_le_log hδ0 (by linarith)
    have h5 : p * Real.log p ≤ p * Real.log q := by
      rcases hp0.eq_or_lt with rfl | hp
      · simp
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log hp hpq.le) hp.le
    have h6 := mul_le_mul_of_nonneg_left h4 hδ0.le
    have h7 : q * Real.log q = p * Real.log q + δ * Real.log q := by rw [hδ]; ring
    linarith

/-- The logarithmic score is Hölder continuous of every exponent strictly between zero and one. -/
lemma holderWith_logScore {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) :
    HolderWith (Real.toNNReal (Fintype.card Ω * (1 - (β : ℝ))⁻¹)) β
      (logScore : FinDist Ω → ℝ) := by
  have h0 : (0 : ℝ) < β := by exact_mod_cast hβ0
  have h1 : (β : ℝ) < 1 := by exact_mod_cast hβ1
  have h2 : 0 ≤ (1 - (β : ℝ))⁻¹ := inv_nonneg.2 (by linarith)
  intro b b'
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg h0.le, ENNReal.ofReal,
    ← ENNReal.ofNNReal_toNNReal, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
    ← Real.toNNReal_mul (by positivity)]
  refine Real.toNNReal_le_toNNReal ?_
  rw [Real.dist_eq, logScore, logScore, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ((1 - (β : ℝ))⁻¹ * dist b b' ^ (β : ℝ))
    fun i _ => ?_).trans_eq (by simp [mul_assoc])
  refine (abs_mul_log_sub_le h1 (b.2.1 i) (b.pmf_le_one i) (b'.2.1 i) (b'.pmf_le_one i)
    h0).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ?_ h0.le) h2)
  exact dist_le_pi_dist (b : Ω → ℝ) b' i

variable [Nonempty Ω]

private lemma isRegularPayoff_logScore : IsRegularPayoff (logScore : FinDist Ω → ℝ) := by
  have hn : (1 : ℝ) ≤ Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have h1 : 0 < 1 / (Fintype.card Ω : ℝ) := by positivity
  have h2 : 1 / (Fintype.card Ω : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hn
  have h3 : 0 < 1 - 1 / (2 * (Fintype.card Ω : ℝ)) := by
    have : 1 / (2 * (Fintype.card Ω : ℝ)) = 1 / (Fintype.card Ω : ℝ) / 2 := by field_simp
    linarith
  have h4 : 0 < 1 / (2 * (Fintype.card Ω : ℝ)) := by positivity
  have h5 : 1 / (2 * (Fintype.card Ω : ℝ)) = 1 / (Fintype.card Ω : ℝ) / 2 := by field_simp
  obtain ⟨β, hβ⟩ : ∃ β : ℝ≥0, (β : ℝ) = 1 - 1 / (2 * (Fintype.card Ω : ℝ)) :=
    ⟨⟨_, h3.le⟩, rfl⟩
  have h6 : β < 1 := by rw [← NNReal.coe_lt_coe, hβ, NNReal.coe_one]; linarith
  exact ⟨β, by rw [hβ]; linarith, h6.le, _,
    holderWith_logScore (by rw [← NNReal.coe_lt_coe, hβ]; exact h3) h6⟩

/-- The homogeneous extension of the logarithmic score is `∑ i, y_i log y_i - |y| log |y|`. -/
private lemma homExt_logScore {y : Ω → ℝ} (hy : y ∈ Set.Ici 0) :
    homExt logScore y = ∑ i, y i * Real.log (y i) - (∑ i, y i) * Real.log (∑ i, y i) := by
  rcases (Finset.sum_nonneg fun i _ => hy i : 0 ≤ ∑ i, y i).eq_or_lt with h | h
  · have h0 : ∀ i, y i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hy j).1 h.symm i (Finset.mem_univ i)
    rw [homExt, ← h]; simp [h0]
  · rw [homExt, logScore, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [normalize_apply hy h]
    rcases (hy i).eq_or_lt with hi | hi
    · rw [← hi]; simp
    · rw [Real.log_div hi.ne' h.ne']; field_simp

variable [DecidableEq Ω]

/-- The logarithmic score depends jointly on every set of at least two states. -/
theorem mem_jointSets_logScore {S : Finset Ω} (hS : 2 ≤ S.card) :
    S ∈ jointSets (logScore : FinDist Ω → ℝ) := by
  refine ⟨hS, fun _ => 1, fun _ => zero_le_one, ?_⟩
  set y : Ω → ℝ := fun _ => 1 with hy
  have hy0 : ∀ i, 0 ≤ y i := fun _ => zero_le_one
  have h1 : interaction (homExt logScore) S y
      = interaction (fun z => ∑ i, z i * Real.log (y i)) S y
        - iterDiff (fun x => x * Real.log x) S y 0 := by
    rw [interaction, interaction, iterDiff, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    have h2 : ∑ i, Set.indicator ↑T y i = ∑ i ∈ T, y i := by simp [Set.indicator]
    rw [homExt_logScore (Set.indicator_nonneg fun i _ => hy0 i), h2, zero_add, mul_sub]
    refine congrArg₂ _ (congrArg _ (Finset.sum_congr rfl fun i _ => ?_)) rfl
    by_cases hi : i ∈ T <;> simp [Set.indicator, hi]
  rw [h1, DecisionProblem.interaction_linear_eq_zero _ hS, zero_sub, neg_ne_zero]
  exact iterDiff_mul_log_ne_zero hS fun _ _ => zero_lt_one

omit [DecidableEq Ω] in
/-- The expected logarithmic score, known at every prior, identifies the experiment. -/
theorem logScore_determines {P : Experiment Ω X} {Q : Experiment Ω Y}
    (h : SamePosteriorValue logScore P Q) : P ∼ᴮ Q := by
  classical
  exact .of_samePosteriorValue (𝒱 := {logScore}) (by rintro v rfl; exact isRegularPayoff_logScore)
    (fun S hS => by simpa using mem_jointSets_logScore hS) (by rintro v rfl; exact h)

/-- The mutual information between the state and the signal: the expected logarithmic score minus
its value without a signal. -/
noncomputable def mutualInformation (P : Experiment Ω X) (π : FinDist Ω) : ℝ :=
  posteriorValue logScore P π - logScore π

omit [DecidableEq Ω] in
/-- Mutual information, known at every prior, identifies the experiment. Hence so does a cost of
information that is mutual information times a known positive coefficient. -/
theorem mutualInformation_determines {c : ℝ} (hc : 0 < c) {P : Experiment Ω X} {Q : Experiment Ω Y}
    (h : ∀ π, FullSupport π → c * mutualInformation P π = c * mutualInformation Q π) :
    P ∼ᴮ Q :=
  logScore_determines fun π hπ => by
    simpa [mutualInformation] using mul_left_cancel₀ hc.ne' (h π hπ)

end MathEconLib.Information
