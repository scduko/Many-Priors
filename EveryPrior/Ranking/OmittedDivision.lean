/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Ranking.Binary

/-!
# A reversal for any omitted division

`P` reports a pair of states, one in each group, that contains the true state. `Q` gives only a weak
indication of the group.

## Main definitions

* `DecisionProblem.Divides g S`: a binary decision with this division of the states and no ties in
  known states.

## Main statements

* `exists_reversal_of_omitted`: for each division of the states into two nonempty sets `S` and `Sᶜ`
  there are two finite experiments `P` and `Q` such that `P` is at least as valuable as `Q` at every
  prior in every binary decision outside this division, including all decisions with a tie in some
  state, and in every binary decision with this division `Q` is strictly more valuable at some
  prior.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section S.3.1.
-/

open TopologicalSpace MathEconLib.Probability

namespace MathEconLib.Information

variable {Ω A B : Type*} [Fintype Ω]
  [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B]

/-- Twice the maximum of two numbers is their sum plus their absolute difference. So the value of a
finite experiment in a binary decision is determined by the sum of `|z · b|` over the signals. -/
lemma value_ofMatrix_binary {G : Type*} [Fintype G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] {q : G → Ω → ℝ} (h0 : ∀ x i, 0 ≤ q x i)
    (h1 : ∀ i, ∑ x, q x i = 1) {g : DecisionProblem Ω B} [g.Continuous] {a₁ a₂ : B}
    (hg : ∀ a, a = a₁ ∨ a = a₂) (π : FinDist Ω) :
    value g (Experiment.ofMatrix q h0 h1) π
      = (∑ i, π i * (g.payoff a₁ i + g.payoff a₂ i)
        + ∑ x, |∑ i, π i * (g.payoff a₁ i - g.payoff a₂ i) * q x i|) / 2 := by
  have hh : ∀ y : Ω → ℝ, g.maxScore y = (∑ i, y i * (g.payoff a₁ i + g.payoff a₂ i)
      + |∑ i, y i * (g.payoff a₁ i - g.payoff a₂ i)|) / 2 := by
    intro y
    have hm : g.maxScore y = max (g.score y a₁) (g.score y a₂) := by
      refine le_antisymm (g.maxScore_le fun a => ?_)
        (max_le (g.score_le_maxScore y _) (g.score_le_maxScore y _))
      rcases hg a with rfl | rfl
      exacts [le_max_left _ _, le_max_right _ _]
    have h2 : ∑ i, y i * (g.payoff a₁ i + g.payoff a₂ i) = g.score y a₁ + g.score y a₂ := by
      simp only [DecisionProblem.score, mul_add, Finset.sum_add_distrib]
    have h3 : ∑ i, y i * (g.payoff a₁ i - g.payoff a₂ i) = g.score y a₁ - g.score y a₂ := by
      simp only [DecisionProblem.score, mul_sub, Finset.sum_sub_distrib]
    rw [hm, h2, h3]
    rcases le_total (g.score y a₁) (g.score y a₂) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
  rw [Experiment.value_ofMatrix]
  simp only [hh]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  congr 2
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_one (π i * _), ← h1 i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

variable [DecidableEq Ω] (S : Finset Ω)

namespace Omitted

/-- The direction `v = (1/s) ∑_{i ∈ S} e_i - (1/t) ∑_{j ∉ S} e_j`. -/
noncomputable def direction (i : Ω) : ℝ :=
  if i ∈ S then (S.card : ℝ)⁻¹ else -(Sᶜ.card : ℝ)⁻¹

/-- The likelihoods of `P`, which reports a pair of states, one in `S` and one outside, that
contains the true state. The member of the other group is drawn uniformly. -/
noncomputable def pairMatrix (x : S × (Sᶜ : Finset Ω)) (i : Ω) : ℝ :=
  if i ∈ S then (if (x.1 : Ω) = i then (Sᶜ.card : ℝ)⁻¹ else 0)
  else if (x.2 : Ω) = i then (S.card : ℝ)⁻¹ else 0

/-- The likelihoods of `Q`, which gives a weak indication of the group. -/
noncomputable def signMatrix (x : Bool) (i : Ω) : ℝ :=
  (1 + (if x then 1 else -1) * (direction S i / (2 * Fintype.card Ω))) / 2

lemma pairMatrix_nonneg (x i) : 0 ≤ pairMatrix S x i := by
  unfold pairMatrix; split_ifs <;> positivity

variable {S}

section Nonempty

variable (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
include hS hS'

lemma card_pos' : (0 : ℝ) < S.card ∧ (0 : ℝ) < Sᶜ.card :=
  ⟨by exact_mod_cast hS.card_pos, by exact_mod_cast hS'.card_pos⟩

omit hS hS' in
lemma card_add : (S.card : ℝ) + Sᶜ.card = Fintype.card Ω := by
  exact_mod_cast Finset.card_add_card_compl S

lemma pairMatrix_sum (i) : ∑ x, pairMatrix S x i = 1 := by
  obtain ⟨hs, ht⟩ := card_pos' hS hS'
  rw [Fintype.sum_prod_type]
  by_cases hi : i ∈ S
  · simp only [pairMatrix, hi, ite_true]
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp only [ite_true]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_inv_cancel₀ ht.ne'
    · intro b _ hb
      exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hb (Subtype.ext h)
    · simp
  · simp only [pairMatrix, hi, ite_false]
    have h1 : ∑ y : (Sᶜ : Finset Ω), (if (y : Ω) = i then (S.card : ℝ)⁻¹ else 0)
        = (S.card : ℝ)⁻¹ := by
      rw [Finset.sum_eq_single ⟨i, Finset.mem_compl.2 hi⟩]
      · simp
      · intro b _ hb
        rw [ite_eq_right fun h => hb (Subtype.ext h)]
      · simp
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ hs.ne'

lemma abs_direction_le (i : Ω) : |direction S i| ≤ 1 := by
  obtain ⟨hs, ht⟩ := card_pos' hS hS'
  have hs1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have ht1 : (1 : ℝ) ≤ Sᶜ.card := by exact_mod_cast hS'.card_pos
  unfold direction
  split_ifs
  · rw [abs_of_pos (inv_pos.2 hs)]; exact inv_le_one_of_one_le₀ hs1
  · rw [abs_neg, abs_of_pos (inv_pos.2 ht)]; exact inv_le_one_of_one_le₀ ht1

lemma signMatrix_nonneg (x i) : 0 ≤ signMatrix S x i := by
  obtain ⟨hs, ht⟩ := card_pos' hS hS'
  have hn : (1 : ℝ) ≤ Fintype.card Ω := by
    rw [← card_add (S := S)]
    have : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
    linarith
  have h1 : |direction S i / (2 * Fintype.card Ω)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * Fintype.card Ω),
      div_le_one (by linarith)]
    exact (abs_direction_le hS hS' i).trans (by linarith)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  unfold signMatrix
  split_ifs <;> linarith

omit hS hS' in
lemma signMatrix_sum (i) : ∑ x, signMatrix S x i = 1 := by
  simp only [Fintype.sum_bool, signMatrix]; simp; ring

omit hS hS' in
/-- The sum of `|z · b|` over the signals of `P`. -/
lemma sum_abs_pairMatrix (z : Ω → ℝ) : ∑ x, |∑ i, z i * pairMatrix S x i|
    = ∑ x : S × (Sᶜ : Finset Ω), |z x.1 * (Sᶜ.card : ℝ)⁻¹ + z x.2 * (S.card : ℝ)⁻¹| := by
  refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
  have h1 := x.1.2
  have h2 := Finset.mem_compl.1 x.2.2
  have hne : (x.1 : Ω) ≠ x.2 := fun h => h2 (h ▸ h1)
  rw [Finset.sum_eq_add_of_mem (x.1 : Ω) x.2 (Finset.mem_univ _) (Finset.mem_univ _) hne]
  · simp [pairMatrix, h1, h2]
  · rintro i - ⟨hi1, hi2⟩
    unfold pairMatrix
    split_ifs with h3 h4 h5
    · exact absurd h4.symm hi1
    · simp
    · exact absurd h5.symm hi2
    · simp

omit [Fintype Ω] [DecidableEq Ω] hS hS' in
lemma abs_half_add_abs_half (A B : ℝ) :
    |(A + 1 * B) / 2| + |(A + -1 * B) / 2| = max |A| |B| := by
  rcases max_cases |A| |B| with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;>
    rcases abs_cases A with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rcases abs_cases B with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    rcases abs_cases ((A + 1 * B) / 2) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
    rcases abs_cases ((A + -1 * B) / 2) with ⟨h6, _⟩ | ⟨h6, _⟩ <;> linarith

omit hS hS' in
/-- The sum of `|z · b|` over the signals of `Q`. -/
lemma sum_abs_signMatrix (z : Ω → ℝ) : ∑ x, |∑ i, z i * signMatrix S x i|
    = max |∑ i, z i| (|∑ i, z i * direction S i| / (2 * Fintype.card Ω)) := by
  have h1 : ∀ x : Bool, ∑ i, z i * signMatrix S x i
      = (∑ i, z i + (if x then 1 else -1) * ((∑ i, z i * direction S i) / (2 * Fintype.card Ω)))
        / 2 := by
    intro x
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold signMatrix; ring
  have h2 : (0 : ℝ) ≤ 2 * Fintype.card Ω := by positivity
  simp only [h1, Fintype.sum_bool]
  rw [← abs_of_nonneg h2, ← abs_div, abs_of_nonneg h2]
  generalize ∑ i, z i = A
  generalize (∑ i, z i * direction S i) / (2 * Fintype.card Ω) = B
  simp only [ite_true, Bool.false_eq_true, ite_false]
  exact abs_half_add_abs_half A B

/-- If the signs of `z` agree with neither `v` nor `-v`, then `P` does at least as well as `Q`. -/
lemma sum_abs_signMatrix_le (z : Ω → ℝ) (h1 : ¬ ∀ i, 0 < z i * direction S i)
    (h2 : ¬ ∀ i, z i * direction S i < 0) :
    ∑ x, |∑ i, z i * signMatrix S x i| ≤ ∑ x, |∑ i, z i * pairMatrix S x i| := by
  obtain ⟨hs, ht⟩ := card_pos' hS hS'
  have hn : (0 : ℝ) < Fintype.card Ω := by rw [← card_add (S := S)]; linarith
  rw [sum_abs_signMatrix, sum_abs_pairMatrix]
  set F := ∑ x : S × (Sᶜ : Finset Ω), |z x.1 * (Sᶜ.card : ℝ)⁻¹ + z x.2 * (S.card : ℝ)⁻¹| with hF
  have hsplit : ∀ f : Ω → ℝ, ∑ i, f i = ∑ i : S, f i + ∑ j : (Sᶜ : Finset Ω), f j := fun f => by
    rw [Finset.sum_coe_sort S f, Finset.sum_coe_sort Sᶜ f, Finset.sum_add_sum_compl]
  refine max_le ?_ ?_
  · -- Jensen's inequality
    refine le_trans (le_of_eq ?_) (Finset.abs_sum_le_sum_abs _ _)
    refine congrArg _ ?_
    rw [Fintype.sum_prod_type, hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    field_simp
  · -- the numbers `γ_i = z_i / v_i`
    set γ : Ω → ℝ := fun i => z i * (direction S i)⁻¹ with hγ
    have hdS : ∀ i ∈ S, direction S i = (S.card : ℝ)⁻¹ := fun i hi => by simp [direction, hi]
    have hdT : ∀ i ∉ S, direction S i = -(Sᶜ.card : ℝ)⁻¹ := fun i hi => by simp [direction, hi]
    have hd0 : ∀ i, direction S i ≠ 0 := fun i => by
      by_cases hi : i ∈ S
      · rw [hdS i hi]; positivity
      · rw [hdT i hi]; exact neg_ne_zero.2 (by positivity)
    set D := (S.card : ℝ) * Sᶜ.card * F with hD
    have hcross : ∀ i ∈ S, ∀ j ∉ S, |γ i - γ j| ≤ D := by
      intro i hi j hj
      have h3 : |z i * (Sᶜ.card : ℝ)⁻¹ + z j * (S.card : ℝ)⁻¹| ≤ F :=
        Finset.single_le_sum
          (f := fun x : S × (Sᶜ : Finset Ω) => |z x.1 * (Sᶜ.card : ℝ)⁻¹ + z x.2 * (S.card : ℝ)⁻¹|)
          (fun x _ => abs_nonneg _) (Finset.mem_univ (⟨i, hi⟩, ⟨j, Finset.mem_compl.2 hj⟩))
      have h4 : γ i - γ j = S.card * Sᶜ.card
          * (z i * (Sᶜ.card : ℝ)⁻¹ + z j * (S.card : ℝ)⁻¹) := by
        simp only [hγ, hdS i hi, hdT j hj, inv_neg, inv_inv]; field_simp; ring
      rw [h4, abs_mul, abs_of_pos (mul_pos hs ht)]
      exact mul_le_mul_of_nonneg_left h3 (mul_pos hs ht).le
    have hD0 : 0 ≤ D := by
      obtain ⟨i, hi⟩ := hS
      obtain ⟨j, hj⟩ := hS'
      exact (abs_nonneg _).trans (hcross i hi j (Finset.mem_compl.1 hj))
    have hall : ∀ i j, |γ i - γ j| ≤ 2 * D := by
      intro i j
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · obtain ⟨k, hk⟩ := hS'
        have h3 := hcross i hi k (Finset.mem_compl.1 hk)
        have h4 := hcross j hj k (Finset.mem_compl.1 hk)
        rw [abs_le] at *; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
      · linarith [hcross i hi j hj]
      · rw [abs_sub_comm]; linarith [hcross j hj i hi]
      · obtain ⟨k, hk⟩ := hS
        have h3 := hcross k hk i hi
        have h4 := hcross k hk j hj
        rw [abs_le] at *; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    have hsign : ∀ i, z i * direction S i = γ i * (direction S i * direction S i) := fun i => by
      simp only [hγ]; have := hd0 i; field_simp
    have hdd : ∀ i, 0 < direction S i * direction S i := fun i => mul_self_pos.2 (hd0 i)
    push Not at h1 h2
    obtain ⟨k₁, hk₁⟩ := h1
    obtain ⟨k₂, hk₂⟩ := h2
    rw [hsign] at hk₁ hk₂
    have hk₁' : γ k₁ ≤ 0 := by
      by_contra h; push Not at h; linarith [mul_pos h (hdd k₁)]
    have hk₂' : 0 ≤ γ k₂ := by
      by_contra h; push Not at h; linarith [mul_neg_of_neg_of_pos h (hdd k₂)]
    have hbd : ∀ i, |γ i| ≤ 2 * D := fun i => by
      have h3 := abs_le.1 (hall i k₁)
      have h4 := abs_le.1 (hall i k₂)
      rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    have h5 : |∑ i, z i * direction S i| ≤ 2 * D * ∑ i, direction S i * direction S i := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [hsign, abs_mul, abs_of_pos (hdd i)]
      exact mul_le_mul_of_nonneg_right (hbd i) (hdd i).le
    have h6 : ∑ i, direction S i * direction S i = Fintype.card Ω / (S.card * Sᶜ.card) := by
      rw [hsplit, Finset.sum_congr rfl fun (i : S) _ => by rw [hdS i i.2],
        Finset.sum_congr rfl fun (j : (Sᶜ : Finset Ω)) _ => by
          rw [hdT j (Finset.mem_compl.1 j.2)], ← card_add (S := S)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      field_simp; ring
    rw [div_le_iff₀ (by positivity)]
    refine h5.trans_eq ?_
    rw [h6, hD]; field_simp

end Nonempty

end Omitted

@[expose] public section

/-- `a₁` and `a₂` are the actions of the binary decision `g`, `a₁` is strictly better in the states
in `S` and `a₂` in the others. -/
def DecisionProblem.Divides {B : Type*} (g : DecisionProblem Ω B) (S : Finset Ω) : Prop :=
  ∃ a₁ a₂ : B, (∀ a, a = a₁ ∨ a = a₂) ∧
    (∀ i ∈ S, g.payoff a₂ i < g.payoff a₁ i) ∧ ∀ i ∉ S, g.payoff a₁ i < g.payoff a₂ i

/-- Exchanging the names of the two actions leaves the division unchanged. -/
lemma DecisionProblem.divides_compl_iff {B : Type*} (g : DecisionProblem Ω B) (T : Finset Ω) :
    g.Divides Tᶜ ↔ g.Divides T := by
  constructor
  · rintro ⟨a₁, a₂, ha, h1, h2⟩
    exact ⟨a₂, a₁, fun a => (ha a).symm, fun i hi => h2 i (by simpa using hi),
      fun i hi => h1 i (by simpa using hi)⟩
  · rintro ⟨a₁, a₂, ha, h1, h2⟩
    exact ⟨a₂, a₁, fun a => (ha a).symm, fun i hi => h2 i (by simpa using hi),
      fun i hi => h1 i (by simpa using hi)⟩

open Omitted

/-- **Section S.3.1.** For each division of the states into two nonempty sets there are finite
experiments `P` and `Q` such that `P` is at least as valuable as `Q` at every prior in every binary
decision outside this division, including all decisions with a tie in some state, while in every
binary decision with this division `Q` is strictly more valuable at some full-support prior. -/
theorem exists_reversal_of_division.{v} {S : Finset Ω} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) :
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)),
      (∀ g : CompactDecisionProblem.{_, v} Ω, ENat.card g.Action ≤ 2 → ¬ g.problem.Divides S →
        P ⪰[g.problem] Q) ∧
      ∀ g : CompactDecisionProblem.{_, v} Ω, g.problem.Divides S →
        ∃ π, FullSupport π ∧ value g.problem P π < value g.problem Q π := by
  obtain ⟨hs, ht⟩ := card_pos' hS hS'
  have hn : (0 : ℝ) < Fintype.card Ω := by rw [← card_add (S := S)]; linarith
  have hdS : ∀ i ∈ S, 0 < direction S i := fun i hi => by simp [direction, hi, hs]
  have hdT : ∀ i ∉ S, direction S i < 0 := fun i hi => by
    rw [direction, ite_eq_right hi]; exact neg_neg_of_pos (inv_pos.2 ht)
  let : MeasurableSpace Ω := ⊤
  have : DiscreteMeasurableSpace Ω := ⟨fun _ => trivial⟩
  obtain ⟨P, hP⟩ := (Experiment.ofMatrix (pairMatrix S) (pairMatrix_nonneg S)
    (pairMatrix_sum hS hS')).exists_blackwellEquiv_fin
  obtain ⟨Q, hQ⟩ := (Experiment.ofMatrix (signMatrix S) (signMatrix_nonneg hS hS')
    signMatrix_sum).exists_blackwellEquiv_fin
  refine ⟨_, _, P, Q, fun g hcard hg π hπ => ?_, fun g hg => ?_⟩
  · obtain ⟨a₁, a₂, ha⟩ := ENat.exists_forall_eq_or_eq hcard
    rw [← hP.value_eq, ← hQ.value_eq, value_ofMatrix_binary _ _ ha, value_ofMatrix_binary _ _ ha]
    have := sum_abs_signMatrix_le hS hS'
      (fun i => π i * (g.problem.payoff a₁ i - g.problem.payoff a₂ i))
      (fun h => ?_)
      fun h => ?_
    · linarith
    · refine hg ⟨a₁, a₂, ha, fun i hi => ?_, fun i hi => ?_⟩
      · have h1 := pos_of_mul_pos_left (h i) (hdS i hi).le
        linarith [pos_of_mul_pos_right h1 (hπ i).le]
      · have h1 := neg_of_mul_pos_left (h i) (hdT i hi).le
        linarith [neg_of_mul_neg_right h1 (hπ i).le]
    · refine hg ⟨a₂, a₁, fun a => (ha a).symm, fun i hi => ?_, fun i hi => ?_⟩
      · have h1 := neg_of_mul_neg_left (h i) (hdS i hi).le
        linarith [neg_of_mul_neg_right h1 (hπ i).le]
      · have h1 := pos_of_mul_neg_left (h i) (hdT i hi).le
        linarith [pos_of_mul_pos_right h1 (hπ i).le]
  · obtain ⟨a₁, a₂, ha, h1, h2⟩ := hg
    -- a prior at which the weighted payoff differences are proportional to `v`
    set η : Ω → ℝ := fun i => g.problem.payoff a₁ i - g.problem.payoff a₂ i with hη
    have hr : ∀ i, 0 < direction S i / η i := fun i => by
      by_cases hi : i ∈ S
      · exact div_pos (hdS i hi) (sub_pos.2 (h1 i hi))
      · exact div_pos_of_neg_of_neg (hdT i hi) (sub_neg.2 (h2 i hi))
    have hη0 : ∀ i, η i ≠ 0 := fun i h => by have := hr i; rw [h, div_zero] at this; linarith
    set R := ∑ i, direction S i / η i with hR
    have hR0 : 0 < R := Finset.sum_pos (fun i _ => hr i) (hS.mono (Finset.subset_univ _))
    let π : FinDist Ω := ⟨fun i => direction S i / η i / R, fun i => (div_pos (hr i) hR0).le, by
      rw [← Finset.sum_div, div_self hR0.ne']⟩
    have hz : ∀ i, π i * (g.problem.payoff a₁ i - g.problem.payoff a₂ i)
        = R⁻¹ * direction S i := fun i => by
      change direction S i / η i / R * η i = _
      have := hη0 i; field_simp
    refine ⟨π, fun i => div_pos (hr i) hR0, ?_⟩
    rw [← hP.value_eq, ← hQ.value_eq, value_ofMatrix_binary _ _ ha, value_ofMatrix_binary _ _ ha]
    simp only [hz]
    rw [sum_abs_pairMatrix fun i => R⁻¹ * direction S i,
      sum_abs_signMatrix fun i => R⁻¹ * direction S i]
    have hP : ∑ x : S × (Sᶜ : Finset Ω), |R⁻¹ * direction S x.1 * (Sᶜ.card : ℝ)⁻¹
        + R⁻¹ * direction S x.2 * (S.card : ℝ)⁻¹| = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [direction, direction, ite_eq_left x.1.2, ite_eq_right (Finset.mem_compl.1 x.2.2),
        abs_eq_zero]
      ring
    have hQ : 0 < |∑ i, R⁻¹ * direction S i * direction S i| / (2 * Fintype.card Ω) := by
      refine div_pos (abs_pos.2 (Finset.sum_pos (fun i _ => ?_)
        (hS.mono (Finset.subset_univ _))).ne') (by linarith)
      rw [mul_assoc]
      refine mul_pos (inv_pos.2 hR0) (mul_self_pos.2 ?_)
      by_cases hi : i ∈ S
      exacts [(hdS i hi).ne', (hdT i hi).ne]
    rw [hP]
    have := hQ.trans_le (le_max_right |∑ i, R⁻¹ * direction S i| _)
    linarith

/-- Equivalent formulation in which either side can name the omitted division. -/
theorem exists_reversal_of_omitted.{v} {S : Finset Ω} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) :
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)),
      (∀ g : CompactDecisionProblem.{_, v} Ω, ENat.card g.Action ≤ 2 → ¬ g.problem.Divides S →
        ¬ g.problem.Divides Sᶜ → P ⪰[g.problem] Q) ∧
      ∀ g : CompactDecisionProblem.{_, v} Ω, g.problem.Divides S ∨ g.problem.Divides Sᶜ →
        ∃ π, FullSupport π ∧ value g.problem P π < value g.problem Q π := by
  obtain ⟨m, n, P, Q, h, h'⟩ := exists_reversal_of_division.{_, v} hS hS'
  exact ⟨m, n, P, Q, fun g hg hS _ => h g hg hS, fun g hg =>
    h' g (hg.elim id (g.problem.divides_compl_iff S).1)⟩

end

end MathEconLib.Information
