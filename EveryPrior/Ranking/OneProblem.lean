/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Ranking.BoundedRatios

/-!
# A single problem with countably many actions

## Main statements

* `exists_countable_problem`: **Proposition S4**. There is a decision problem with a compact
  countable action space in which the ranking at every prior is Blackwell's, for every experiment
  `Q` and every experiment `P` for which the likelihood `b_o` of a given state `o` is bounded away
  from zero almost surely.
* `exists_countable_problem_of_ratioBounded`: the last claim of Proposition S4, on experiments with
  bounded likelihood ratios. Only the first experiment needs that restriction.
* `exists_countablyInfinite_problem`: with two or more states the construction gives infinitely
  many distinct actions.

## Implementation notes

The proof follows the paper. A `Block` is a finite problem whose losses are multiples of `1/N` in
`[0, 1]`, together with a positive integer `R`. There are countably many blocks. The problem
contains a copy of each of them, placed in its own region of the belief simplex.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section S.3.2 and Proposition S4.
-/

open MeasureTheory Filter Topology TopologicalSpace MathEconLib.Probability

namespace MathEconLib.Information

universe u w

variable {Ω : Type u} {A X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]

namespace OneProblem

/-- An entry of the list: a finite problem with losses in `{0, 1/N, …, 1}` and an action without
loss in each state, and a positive integer `R`. -/
structure Block (Ω : Type*) where
  /-- The losses are multiples of `1/N`. -/
  N : ℕ
  /-- The actions, given by `N` times their losses. -/
  S : Finset (Ω → Fin (N + 1))
  zero : ∀ i, ∃ r ∈ S, r i = 0
  /-- The positive integer. -/
  R : ℕ
  R_pos : 0 < R
  N_pos : 0 < N

namespace Block

lemma countable [Finite Ω] : Countable (Block Ω) := by
  let f : Block Ω → (Σ N : ℕ, Finset (Ω → Fin (N + 1))) × ℕ := fun B => (⟨B.N, B.S⟩, B.R)
  refine Function.Injective.countable (f := f) fun B C h => ?_
  obtain ⟨N, S, hz, R, hR, hN⟩ := B
  obtain ⟨N', S', hz', R', hR', hN'⟩ := C
  simp only [f, Prod.mk.injEq, Sigma.mk.injEq] at h
  obtain ⟨⟨rfl, h2⟩, rfl⟩ := h
  obtain rfl := eq_of_heq h2
  rfl

/-- The action space of the finite problem. -/
abbrev κ (B : Block Ω) : Type _ := {r // r ∈ B.S}

instance nonempty_κ [Nonempty Ω] (B : Block Ω) : Nonempty B.κ := by
  obtain ⟨r, hr, -⟩ := B.zero (Classical.arbitrary Ω)
  exact ⟨⟨r, hr⟩⟩

/-- The loss of an action. -/
noncomputable def lam (B : Block Ω) (r : B.κ) (i : Ω) : ℝ := (r.1 i : ℕ) / B.N

lemma lam_nonneg (B : Block Ω) (r : B.κ) (i : Ω) : 0 ≤ B.lam r i := by
  unfold lam; positivity

lemma lam_le_one (B : Block Ω) (r : B.κ) (i : Ω) : B.lam r i ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast Nat.lt_succ_iff.1 (r.1 i).2

lemma exists_lam_eq_zero (B : Block Ω) (i : Ω) : ∃ r, B.lam r i = 0 := by
  obtain ⟨r, hr, h⟩ := B.zero i
  exact ⟨⟨r, hr⟩, by simp [lam, h]⟩

/-- The finite problem. -/
noncomputable def problem (B : Block Ω) : DecisionProblem Ω B.κ := DecisionProblem.ofLoss B.lam

lemma loss_le [Fintype Ω] [Nonempty Ω] (B : Block Ω) (y : Ω → ℝ) (r : B.κ) :
    B.problem.loss y ≤ ∑ i, y i * B.lam r i := by
  exact (DecisionProblem.loss_ofLoss_le B.lam_nonneg B.exists_lam_eq_zero y r).trans_eq
    (Finset.sum_congr rfl fun i _ => mul_comm _ _)

lemma exists_loss_eq [Fintype Ω] [Nonempty Ω] (B : Block Ω) (y : Ω → ℝ) :
    ∃ r, B.problem.loss y = ∑ i, y i * B.lam r i := by
  obtain ⟨r, h⟩ := DecisionProblem.exists_loss_ofLoss_eq B.lam_nonneg B.exists_lam_eq_zero y
  exact ⟨r, h.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)⟩

end Block

/-! ### The problem -/

variable (B : ℕ → Block Ω)

/-- The scale of the weight of state `o` in the region of the `k`th problem. -/
noncomputable def t : ℕ → ℝ
  | 0 => 1
  | k + 1 => t k / (4 * (B k).R ^ 3 * (B (k + 1)).R)

/-- The payoff level of the `k`th problem. -/
noncomputable def p (k : ℕ) : ℝ := (1 / 4) ^ k

/-- The scale of the losses in the `k`th problem. -/
noncomputable def α (k : ℕ) : ℝ := p k / (16 * (B k).R)

/-- The penalty in state `o` in the `k`th problem. -/
noncomputable def β (k : ℕ) : ℝ := p k * t B k / (4 * (B k).R ^ 3)

lemma one_le_R (k : ℕ) : (1 : ℝ) ≤ (B k).R := by exact_mod_cast (B k).R_pos

lemma R_pos (k : ℕ) : (0 : ℝ) < (B k).R := zero_lt_one.trans_le (one_le_R B k)

lemma one_le_R_pow (k : ℕ) : (1 : ℝ) ≤ (B k).R ^ 3 := one_le_pow₀ (one_le_R B k)

lemma p_pos (k : ℕ) : 0 < p k := by unfold p; positivity

lemma t_pos (k : ℕ) : 0 < t B k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => have := R_pos B k; have := R_pos B (k + 1); rw [t]; positivity

lemma t_succ (k : ℕ) : 4 * (B k).R ^ 3 * (B (k + 1)).R * t B (k + 1) = t B k := by
  have := R_pos B k; have := R_pos B (k + 1); rw [t]; field_simp

lemma t_antitone : Antitone (t B) := antitone_nat_of_succ_le fun k => by
  have h1 := one_le_R_pow B k
  have h2 := one_le_R B (k + 1)
  have h3 : 1 ≤ 4 * ((B k).R : ℝ) ^ 3 * (B (k + 1)).R := by nlinarith
  rw [← t_succ B k]
  exact le_mul_of_one_le_left (t_pos B _).le h3

lemma t_le_one (k : ℕ) : t B k ≤ 1 := t_antitone B (Nat.zero_le k)

lemma α_pos (k : ℕ) : 0 < α B k := by
  have := R_pos B k; have := p_pos k; unfold α; positivity

lemma α_le (k : ℕ) : α B k ≤ p k / 16 := by
  have := one_le_R B k
  exact div_le_div_of_nonneg_left (p_pos k).le (by norm_num) (by linarith)

lemma β_pos (k : ℕ) : 0 < β B k := by
  have := R_pos B k; have := p_pos k; have := t_pos B k; unfold β; positivity

lemma β_le (k : ℕ) : β B k ≤ p k := by
  have h1 := one_le_R_pow B k
  refine (div_le_self (mul_pos (p_pos k) (t_pos B k)).le (by linarith)).trans ?_
  exact mul_le_of_le_one_right (p_pos k).le (t_le_one B k)

/-- Problems earlier in the list are far away. -/
lemma t_gap {j k : ℕ} (h : j < k) : 4 * (B j).R ^ 3 * (B k).R * t B k ≤ t B j := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rcases (Nat.lt_succ_iff.1 h).eq_or_lt with rfl | hlt
  · exact (t_succ B j).le
  · have h0 := R_pos B k
    have h1 : 4 * ((B (k + 1)).R : ℝ) * t B (k + 1) = t B k / (B k).R ^ 3 := by
      rw [← t_succ B k]; field_simp
    have h2 : t B k / (B k).R ^ 3 ≤ t B k := div_le_self (t_pos B k).le (one_le_R_pow B k)
    have h3 : t B k ≤ t B (j + 1) := t_antitone B hlt
    have h4 := t_succ B j
    have h5 := one_le_R B (j + 1)
    have h6 := one_le_R_pow B j
    have h7 := t_pos B (j + 1)
    calc 4 * ((B j).R : ℝ) ^ 3 * (B (k + 1)).R * t B (k + 1)
        = (B j).R ^ 3 * (4 * ((B (k + 1)).R : ℝ) * t B (k + 1)) := by ring
      _ ≤ (B j).R ^ 3 * t B (j + 1) :=
          mul_le_mul_of_nonneg_left (h1.trans_le (h2.trans h3)) (by linarith)
      _ ≤ 4 * (B j).R ^ 3 * (B (j + 1)).R * t B (j + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ h7.le
          nlinarith
      _ = t B j := h4

variable [DecidableEq Ω] (o : Ω)

/-- The payoff vector of action `(k, r)`. -/
noncomputable def vec (a : Σ k, (B k).κ) (i : Ω) : ℝ :=
  if i = o then -β B a.1 - α B a.1 * t B a.1 * (B a.1).lam a.2 o
  else p a.1 - α B a.1 * (B a.1).lam a.2 i

lemma abs_vec_le (a : Σ k, (B k).κ) (i : Ω) : |vec B o a i| ≤ 2 * p a.1 := by
  obtain ⟨k, r⟩ := a
  have h1 := α_pos B k
  have h2 := α_le B k
  have h3 := p_pos k
  have h4 := β_pos B k
  have h5 := β_le B k
  have h6 : ∀ i, 0 ≤ α B k * (B k).lam r i := fun i => mul_nonneg h1.le ((B k).lam_nonneg r i)
  have h7 : ∀ i, α B k * (B k).lam r i ≤ α B k := fun i =>
    mul_le_of_le_one_right h1.le ((B k).lam_le_one r i)
  have h8 := h6 o
  have h9 := h7 o
  have h10 := t_pos B k
  have h11 := t_le_one B k
  have h12 : α B k * t B k * (B k).lam r o = t B k * (α B k * (B k).lam r o) := by ring
  have h13 : 0 ≤ t B k * (α B k * (B k).lam r o) := mul_nonneg h10.le h8
  have h14 : t B k * (α B k * (B k).lam r o) ≤ α B k * (B k).lam r o :=
    mul_le_of_le_one_left h8 h11
  unfold vec
  split_ifs
  · rw [abs_le, h12]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith [h6 i, h7 i]

/-- The set of payoff vectors, which includes the zero action. -/
noncomputable def actions : Set (Ω → ℝ) := insert 0 (Set.range (vec B o))

lemma isCompact_actions : IsCompact (actions B o) := by
  have h1 : Tendsto (fun a : Σ k, (B k).κ => 2 * p a.1) cofinite (𝓝 0) := by
    have h2 : Tendsto (Sigma.fst : (Σ k, (B k).κ) → ℕ) cofinite cofinite := by
      refine Tendsto.cofinite_of_finite_preimage_singleton fun k => ?_
      refine (Set.finite_range fun r : (B k).κ => (⟨k, r⟩ : Σ k, (B k).κ)).subset ?_
      rintro ⟨j, r⟩ (rfl : j = k)
      exact ⟨r, rfl⟩
    rw [Nat.cofinite_eq_atTop] at h2
    have h3 : Tendsto p atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (h3.comp h2).const_mul 2
  refine Tendsto.isCompact_insert_range_of_cofinite (tendsto_pi_nhds.2 fun i => ?_)
  exact squeeze_zero_norm (fun a => abs_vec_le B o a i) h1

instance : CompactSpace (actions B o) := isCompact_iff_compactSpace.1 (isCompact_actions B o)

instance : Nonempty (actions B o) := ⟨⟨0, Set.mem_insert _ _⟩⟩

instance : Countable (actions B o) := ((Set.countable_range (vec B o)).insert 0).to_subtype

/-- A state other than `o` sees a different best payoff in each block. -/
lemma infinite_actions [Nontrivial Ω] : Infinite (actions B o) := by
  obtain ⟨i, hi⟩ := exists_ne o
  choose r hr using fun k => (B k).exists_lam_eq_zero i
  let f : ℕ → actions B o := fun k =>
    ⟨vec B o ⟨k, r k⟩, Set.mem_insert_of_mem _ ⟨⟨k, r k⟩, rfl⟩⟩
  have hf : ∀ k, (f k).1 i = p k := fun k => by simp [f, vec, hi, hr]
  have hp : StrictAnti p := strictAnti_nat_of_succ_lt fun k => by
    change (1 / 4 : ℝ) ^ (k + 1) < (1 / 4 : ℝ) ^ k
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  refine Infinite.of_injective f fun j k h => hp.injective ?_
  rw [← hf j, ← hf k, h]

/-- The decision problem. Its actions are the payoff vectors. -/
def problem : DecisionProblem Ω (actions B o) where
  payoff a i := a.1 i

instance : (problem B o).Continuous :=
  ⟨fun i => (continuous_apply i).comp continuous_subtype_val⟩

/-! ### Losses near a given problem -/

/-- The weights that place the comparison in the region of the `k`th problem. -/
noncomputable def w (k : ℕ) (i : Ω) : ℝ := if i = o then 1 / t B k else 1

lemma w_pos (k : ℕ) (i : Ω) : 0 < w B o k i := by
  unfold w; split_ifs
  exacts [one_div_pos.2 (t_pos B k), one_pos]

section Bounds

variable [Fintype Ω]

/-- The coefficients of the linear part of the loss near the `k`th problem. -/
noncomputable def coef (k : ℕ) (i : Ω) : ℝ :=
  w B o k i * (problem B o).bestPayoff i - if i = o then -(β B k / t B k) else p k

lemma sum_ite_belief (b : FinDist Ω) (x y : ℝ) :
    ∑ i, b i * (if i = o then x else y) = y * (1 - b o) + x * b o := by
  have h1 : ∑ i, b i = 1 := b.2.2
  have h2 : ∀ i, b i * (if i = o then x else y) = y * b i + if i = o then (x - y) * b i else 0 :=
    fun i => by split_ifs <;> ring
  simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- The weighted payoff of an action from the `k`th problem. -/
lemma sum_mul_vec_self (k : ℕ) (r : (B k).κ) (b : FinDist Ω) :
    ∑ i, w B o k i * b i * vec B o ⟨k, r⟩ i
      = ∑ i, b i * (if i = o then -(β B k / t B k) else p k)
        - α B k * ∑ i, b i * (B k).lam r i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht := (t_pos B k).ne'
  unfold w vec
  split_ifs with h
  · subst h; field_simp
  · ring

/-- An upper bound for the weighted payoff of an action from the `j`th problem. -/
lemma sum_mul_vec_le (j k : ℕ) (r : (B j).κ) (b : FinDist Ω) :
    ∑ i, w B o k i * b i * vec B o ⟨j, r⟩ i ≤ p j * (1 - b o) - β B j * (b o / t B k) := by
  have h1 : ∀ i, w B o k i * b i * vec B o ⟨j, r⟩ i
      ≤ b i * (if i = o then -(β B j / t B k) else p j) := by
    intro i
    have hb : 0 ≤ b i := b.2.1 i
    have h2 : 0 ≤ α B j * (B j).lam r i := mul_nonneg (α_pos B j).le ((B j).lam_nonneg r i)
    have h3 := t_pos B k
    have h4 := t_pos B j
    unfold w vec
    split_ifs with h
    · subst h
      have h5 : 1 / t B k * b i * (-β B j - α B j * t B j * (B j).lam r i)
          = b i * -(β B j / t B k) - b i / t B k * t B j * (α B j * (B j).lam r i) := by
        field_simp
      rw [h5]
      exact sub_le_self _ (by positivity)
    · rw [one_mul]
      exact mul_le_mul_of_nonneg_left (by simp only; linarith) hb
  refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
  rw [sum_ite_belief]; ring

variable [Nonempty Ω]

/-- The loss in the problem is at most the loss near the `k`th problem. -/
lemma loss_le (k : ℕ) (b : FinDist Ω) :
    (problem B o).loss (fun i => w B o k i * b i)
      ≤ ∑ i, b i * coef B o k i + α B k * (B k).problem.loss b := by
  obtain ⟨r, hr⟩ := (B k).exists_loss_eq b
  obtain ⟨a, ha⟩ : ∃ a : actions B o, (problem B o).payoff a = vec B o ⟨k, r⟩ :=
    ⟨⟨vec B o ⟨k, r⟩, Set.mem_insert_of_mem _ ⟨_, rfl⟩⟩, rfl⟩
  have h1 := (problem B o).loss_le (fun i => w B o k i * b i) a
  rw [DecisionProblem.sum_mul_regret] at h1
  refine h1.trans_eq ?_
  have h2 : (problem B o).score (fun i => w B o k i * b i) a
      = ∑ i, w B o k i * b i * vec B o ⟨k, r⟩ i := by rw [DecisionProblem.score, ha]
  rw [h2, sum_mul_vec_self, hr]
  simp only [coef, mul_sub, Finset.sum_sub_distrib]
  have h3 : ∑ i, w B o k i * b i * (problem B o).bestPayoff i
      = ∑ i, b i * (w B o k i * (problem B o).bestPayoff i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h3]; ring

/-- At posteriors under which state `o` is likely enough, an action from the `k`th problem is
nearly optimal. -/
lemma le_loss (k : ℕ) (b : FinDist Ω) (hb : 1 ≤ (B k).R * b o) :
    ∑ i, b i * coef B o k i + α B k * (B k).problem.loss b - β B k / t B k * b o
      ≤ (problem B o).loss (fun i => w B o k i * b i) := by
  have hb0 : 0 ≤ b o := b.2.1 o
  have hb1 : ∑ i, b i = 1 := b.2.2
  have hb2 : 0 ≤ 1 - b o := by
    rw [← hb1]; exact sub_nonneg.2 (Finset.single_le_sum (fun i _ => b.2.1 i) (Finset.mem_univ o))
  have hp := p_pos k
  have ht := t_pos B k
  -- the best action in the `k`th problem loses little
  have hl : (B k).problem.loss b ≤ 1 - b o := by
    obtain ⟨r, hr⟩ := (B k).exists_lam_eq_zero o
    refine ((B k).loss_le b r).trans ?_
    have h1 := sum_ite_belief o b 0 1
    rw [one_mul, zero_mul, add_zero] at h1
    rw [← h1]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (b.2.1 i)
    split_ifs with h
    · rw [h, hr]
    · exact (B k).lam_le_one r i
  have hαl : α B k * (B k).problem.loss b ≤ p k / 16 * (1 - b o) :=
    mul_le_mul (α_le B k) hl ((B k).problem.loss_nonneg fun i => b.2.1 i) (by positivity)
  -- every action pays at most this much
  have key : ∀ a : actions B o, (problem B o).score (fun i => w B o k i * b i) a
      ≤ p k * (1 - b o) - α B k * (B k).problem.loss b := by
    rintro ⟨_, rfl | ⟨⟨j, r⟩, rfl⟩⟩
    · have h1 : (problem B o).score (fun i => w B o k i * b i) ⟨0, Set.mem_insert _ _⟩ = 0 :=
        Finset.sum_eq_zero fun i _ => mul_zero _
      refine (h1.le).trans ?_
      nlinarith
    · change ∑ i, w B o k i * b i * vec B o ⟨j, r⟩ i ≤ _
      rcases lt_trichotomy j k with hjk | rfl | hjk
      · refine (sum_mul_vec_le B o j k r b).trans ?_
        have h1 : p j * (1 - b o) ≤ β B j * (b o / t B k) := by
          have hR := R_pos B j
          have h2 : β B j * (b o / t B k) = p j * (t B j / (4 * (B j).R ^ 3 * t B k) * b o) := by
            unfold β; field_simp
          rw [h2]
          refine mul_le_mul_of_nonneg_left ?_ (p_pos j).le
          have h3 : ((B k).R : ℝ) ≤ t B j / (4 * (B j).R ^ 3 * t B k) := by
            rw [le_div_iff₀ (by positivity)]
            linarith [t_gap B hjk]
          have h4 := mul_le_mul_of_nonneg_right h3 hb0
          linarith
        nlinarith
      · rw [sum_mul_vec_self, sum_ite_belief]
        have h1 := mul_le_mul_of_nonneg_left ((B j).loss_le b r) (α_pos B j).le
        have h2 : 0 ≤ β B j / t B j * b o :=
          mul_nonneg (div_nonneg (β_pos B j).le ht.le) hb0
        linarith
      · refine (sum_mul_vec_le B o j k r b).trans ?_
        have h1 : p j ≤ p k / 4 := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hjk
          have : p (k + m + 1) = p k / 4 * (1 / 4) ^ m := by unfold p; ring
          rw [this]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
        have h2 : 0 ≤ β B j * (b o / t B k) :=
          mul_nonneg (β_pos B j).le (div_nonneg hb0 ht.le)
        nlinarith
  obtain ⟨a, ha⟩ := (problem B o).exists_loss_eq fun i => w B o k i * b i
  rw [ha, DecisionProblem.sum_mul_regret]
  have h1 := key a
  simp only [coef, mul_sub, Finset.sum_sub_distrib]
  rw [sum_ite_belief]
  have h3 : ∑ i, w B o k i * b i * (problem B o).bestPayoff i
      = ∑ i, b i * (w B o k i * (problem B o).bestPayoff i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h3]; linarith

end Bounds

end OneProblem

/-! ### Approximation by problems from the list -/

section Approximation

variable [Fintype Ω] [Nonempty Ω]

omit [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] in
/-- The loss in every decision problem is approximated by a multiple of the loss in a problem from
the list. -/
lemma exists_block_approx (g : DecisionProblem Ω A) [g.Continuous] {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (hN : 0 < N) (S : Finset (Ω → Fin (N + 1)))
      (hz : ∀ i, ∃ r ∈ S, r i = 0) (c : ℝ), 0 < c ∧
      ∀ (R : ℕ) (hR : 0 < R) (b : FinDist Ω),
        c * (OneProblem.Block.mk N S hz R hR hN).problem.loss b ≤ g.loss b ∧
        g.loss b ≤ c * (OneProblem.Block.mk N S hz R hR hN).problem.loss b + ε := by
  classical
  obtain ⟨C, hC0, hC⟩ := g.exists_regret_bound
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ a i, g.regret a i ≤ c :=
    ⟨C + 1, by linarith, fun a i => (hC a i).trans (by linarith)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (c / ε)
  have hN0 : (0 : ℝ) < N := (div_pos hc0 hε).trans hN
  have hNpos : 0 < N := by exact_mod_cast hN0
  have hNε : c / N ≤ ε := by
    rw [div_le_iff₀ hN0, mul_comm]; exact ((div_lt_iff₀ hε).1 hN).le
  -- round the losses down to multiples of `c / N`
  have hlt : ∀ a i, ⌊N * g.regret a i / c⌋₊ < N + 1 := fun a i => by
    refine Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)
    rw [div_le_iff₀ hc0]
    exact mul_le_mul_of_nonneg_left (hc a i) hN0.le
  let r : A → Ω → Fin (N + 1) := fun a i => ⟨⌊N * g.regret a i / c⌋₊, hlt a i⟩
  let S : Finset (Ω → Fin (N + 1)) := Finset.univ.filter fun s => ∃ a, r a = s
  have hz : ∀ i, ∃ s ∈ S, s i = 0 := fun i => by
    obtain ⟨a, ha⟩ := g.optimalIn_nonempty i
    refine ⟨r a, Finset.mem_filter.2 ⟨Finset.mem_univ _, a, rfl⟩, Fin.ext ?_⟩
    simp [r, g.regret_eq_zero_iff.2 ha]
  refine ⟨N, hNpos, S, hz, c, hc0, fun R hR b => ?_⟩
  have hlow : ∀ a i, c * ((r a i : ℕ) / N) ≤ g.regret a i := fun a i => by
    have h1 : ((r a i : ℕ) : ℝ) ≤ N * g.regret a i / c :=
      Nat.floor_le (div_nonneg (mul_nonneg hN0.le (g.regret_nonneg a i)) hc0.le)
    rw [le_div_iff₀ hc0] at h1
    rw [mul_div_assoc', div_le_iff₀ hN0]
    linarith
  have hup : ∀ a i, g.regret a i ≤ c * ((r a i : ℕ) / N) + ε := fun a i => by
    have h1 : N * g.regret a i / c < (r a i : ℕ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hc0] at h1
    have h2 : g.regret a i ≤ c * ((r a i : ℕ) / N) + c / N := by
      have : c * (((r a i : ℕ) : ℝ) / N) + c / N = ((r a i : ℕ) + 1) * c / N := by ring
      rw [this, le_div_iff₀ hN0]; linarith
    linarith
  have hb1 : ∑ i, b i = 1 := b.2.2
  constructor
  · obtain ⟨a, ha⟩ := g.exists_loss_eq b
    have h1 := (OneProblem.Block.mk N S hz R hR hNpos).loss_le b
      ⟨r a, Finset.mem_filter.2 ⟨Finset.mem_univ _, a, rfl⟩⟩
    refine (mul_le_mul_of_nonneg_left h1 hc0.le).trans ?_
    rw [ha, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hlow a i) (b.2.1 i)
  · obtain ⟨⟨s, hs⟩, h1⟩ := (OneProblem.Block.mk N S hz R hR hNpos).exists_loss_eq b
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hs).2
    refine (g.loss_le b a).trans ?_
    calc ∑ i, b i * g.regret a i
        ≤ ∑ i, b i * (c * ((r a i : ℕ) / N) + ε) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hup a i) (b.2.1 i)
      _ = c * (OneProblem.Block.mk N S hz R hR hNpos).problem.loss b + ε := by
          rw [h1, Finset.mul_sum]
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hb1, one_mul]
          congr 1
          exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma integrable_belief (P : Experiment Ω X) {f : FinDist Ω → ℝ} (hf : Continuous f) :
    Integrable f P.signalDist :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] in
lemma integrable_loss_belief (g : DecisionProblem Ω A) [g.Continuous] (P : Experiment Ω X) :
    Integrable (fun b : FinDist Ω => g.loss b) P.signalDist :=
  integrable_belief P (g.continuous_loss.comp continuous_subtype_val)

lemma integral_sum_belief (P : Experiment Ω X) (c : Ω → ℝ) :
    ∫ b : FinDist Ω, ∑ i, b i * c i ∂P.signalDist = (∑ i, c i) / Fintype.card Ω := by
  rw [Finset.sum_div, integral_finsetSum _ fun i _ =>
    (integrable_belief P (FinDist.continuous_apply i)).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const, integral_signalDist, one_div, inv_mul_eq_div]

/-- If `P` has a smaller expected loss than `Q` at the uniform prior in every problem, then `Q` is a
garbling of `P`. -/
lemma blackwellGE_of_integral_loss_le [StandardBorelSpace X] [StandardBorelSpace Y]
    {P : Experiment Ω X} {Q : Experiment Ω Y}
    (h : ∀ g : DecisionProblem Ω (FinDist Ω), g.Continuous →
      ∫ b : FinDist Ω, g.loss b ∂P.signalDist ≤ ∫ b : FinDist Ω, g.loss b ∂Q.signalDist) :
    P ⪰ᴮ Q := by
  refine blackwellGE_of_forall_le (A := FinDist Ω) (c := id) continuous_id Q.signalDist
    Measure.map_id fun d hd => ?_
  have h1 : ∀ b : FinDist Ω, d.loss (fun i => (FinDist.uniform : FinDist Ω) i * b i)
      = (Fintype.card Ω : ℝ)⁻¹ * d.loss b := fun b => by
    simp only [FinDist.uniform_apply]
    exact d.loss_smul (by positivity) b
  rw [value_eq_sub_loss_signalDist, value_eq_sub_loss_signalDist]
  simp only [h1, integral_const_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h d hd) (by positivity)) (by positivity)) _

end Approximation

/-! ### The result -/

namespace OneProblem

variable [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] {B : ℕ → Block Ω} {o : Ω}
  {P : Experiment Ω X} {Q : Experiment Ω Y}

variable (B o) in
lemma integrable_linear (P : Experiment Ω X) (k : ℕ) :
    Integrable (fun b : FinDist Ω => ∑ i, b i * coef B o k i) P.signalDist :=
  integrable_finsetSum _ fun i _ => (integrable_belief P (FinDist.continuous_apply i)).mul_const _

variable (B) in
omit [DecidableEq Ω] in
lemma integrable_scaled (P : Experiment Ω X) (k : ℕ) :
    Integrable (fun b : FinDist Ω => α B k * (B k).problem.loss b) P.signalDist :=
  (integrable_loss_belief _ P).const_mul _

/-- The ranking in the problem gives the ranking of expected losses in the `k`th problem at the
uniform prior, up to an error of `4 / R_k ^ 2`. -/
lemma integral_loss_le (h : P ⪰[problem B o] Q) (k : ℕ)
    (hP : ∀ᵐ b ∂P.signalDist, 1 ≤ (B k).R * (b : FinDist Ω) o) :
    ∫ b : FinDist Ω, (B k).problem.loss b ∂P.signalDist
      ≤ ∫ b : FinDist Ω, (B k).problem.loss b ∂Q.signalDist + 4 / (B k).R ^ 2 := by
  have h1 := h.integral_loss_le (w_pos B o k)
  have hR := R_pos B k
  have hα := α_pos B k
  have ht := t_pos B k
  have hp := p_pos k
  have hn : (1 : ℝ) ≤ Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have h2 : ∫ b, (problem B o).loss (fun i => w B o k i * b i) ∂Q.signalDist
      ≤ (∑ i, coef B o k i) / Fintype.card Ω
        + α B k * ∫ b : FinDist Ω, (B k).problem.loss b ∂Q.signalDist := by
    rw [← integral_sum_belief Q, ← integral_const_mul, ← integral_add (integrable_linear B o Q k)
      (integrable_scaled B Q k)]
    exact integral_mono
      (integrable_belief Q ((problem B o).continuous_loss.comp (continuous_mul_belief _)))
      ((integrable_linear B o Q k).add (integrable_scaled B Q k)) (loss_le B o k)
  have h3 : (∑ i, coef B o k i) / Fintype.card Ω
        + α B k * ∫ b : FinDist Ω, (B k).problem.loss b ∂P.signalDist
        - β B k / t B k * (1 / Fintype.card Ω)
      ≤ ∫ b, (problem B o).loss (fun i => w B o k i * b i) ∂P.signalDist := by
    have h5 := integral_mono_ae (((integrable_linear B o P k).add (integrable_scaled B P k)).sub
      ((integrable_belief P (FinDist.continuous_apply o)).const_mul (β B k / t B k)))
      (integrable_belief P ((problem B o).continuous_loss.comp (continuous_mul_belief _)))
      (hP.mono fun b hb => le_loss B o k b hb)
    rw [integral_sub' ((integrable_linear B o P k).add (integrable_scaled B P k))
      ((integrable_belief P (FinDist.continuous_apply o)).const_mul _),
      integral_add' (integrable_linear B o P k) (integrable_scaled B P k), integral_const_mul,
      integral_const_mul,
      integral_sum_belief, integral_signalDist] at h5
    exact h5
  have h4 : β B k / t B k * (1 / Fintype.card Ω) ≤ α B k * (4 / (B k).R ^ 2) := by
    have h5 : β B k / t B k = α B k * (4 / (B k).R ^ 2) := by
      unfold β α; field_simp; ring
    rw [h5]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [one_div]; exact inv_le_one_of_one_le₀ hn
  have h6 : α B k * ∫ b : FinDist Ω, (B k).problem.loss b ∂P.signalDist
      ≤ α B k * (∫ b : FinDist Ω, (B k).problem.loss b ∂Q.signalDist + 4 / (B k).R ^ 2) := by
    rw [mul_add]; linarith
  exact le_of_mul_le_mul_left h6 hα

/-- If the list contains every problem, then the ranking is Blackwell's. -/
lemma blackwellGE_of_rankGE [StandardBorelSpace X] [StandardBorelSpace Y]
    (hB : Function.Surjective B) (h : P ⪰[problem B o] Q) {κ : ℝ} (hκ : 0 < κ)
    (hP : ∀ᵐ b ∂P.signalDist, κ ≤ (b : FinDist Ω) o) : P ⪰ᴮ Q := by
  refine blackwellGE_of_integral_loss_le fun g _ => le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN, S, hz, c, hc0, hc⟩ := exists_block_approx g (half_pos hε)
  -- a large integer `R`
  obtain ⟨R, hR⟩ := exists_nat_gt (max (1 / κ) (max 1 (8 * c / ε)))
  have hR1 : 1 / κ < R := (le_max_left _ _).trans_lt hR
  have hR2 : (1 : ℝ) < R := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hR
  have hR3 : 8 * c / ε < R := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hR
  have hR0 : 0 < R := by exact_mod_cast zero_lt_one.trans hR2
  obtain ⟨k, hk⟩ := hB ⟨N, S, hz, R, hR0, hN⟩
  have h1 := integral_loss_le h k (by
    filter_upwards [hP] with b hb
    rw [hk]
    rw [div_lt_iff₀ hκ] at hR1
    exact hR1.le.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))
  rw [hk] at h1
  have := (Block.mk N S hz R hR0 hN).nonempty_κ
  have hiP := integrable_loss_belief (Block.mk N S hz R hR0 hN).problem P
  have hiQ := integrable_loss_belief (Block.mk N S hz R hR0 hN).problem Q
  have h2 : ∫ b : FinDist Ω, g.loss b ∂P.signalDist
      ≤ c * ∫ b : FinDist Ω, (Block.mk N S hz R hR0 hN).problem.loss b ∂P.signalDist + ε / 2 := by
    have h3 := integral_mono (integrable_loss_belief g P)
      ((hiP.const_mul c).add (integrable_const (ε / 2))) fun b => (hc R hR0 b).2
    rw [integral_add' (hiP.const_mul c) (integrable_const _), integral_const_mul] at h3
    simpa using h3
  have h4 : c * ∫ b : FinDist Ω, (Block.mk N S hz R hR0 hN).problem.loss b ∂Q.signalDist
      ≤ ∫ b : FinDist Ω, g.loss b ∂Q.signalDist := by
    rw [← integral_const_mul]
    exact integral_mono (hiQ.const_mul c) (integrable_loss_belief g Q)
      fun b => (hc R hR0 b).1
  have h5 : c * (4 / (R : ℝ) ^ 2) ≤ ε / 2 := by
    have h6 : (R : ℝ) ≤ R ^ 2 := by nlinarith
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hR3
    nlinarith
  have h7 := mul_le_mul_of_nonneg_left h1 hc0.le
  rw [mul_add] at h7
  change _ ≤ _ + c * (4 / (R : ℝ) ^ 2) at h7
  linarith

end OneProblem

@[expose] public section

variable [Fintype Ω] [Nonempty Ω]

private theorem exists_countable_problem_aux (o : Ω) : ∃ d : CompactDecisionProblem.{u, u} Ω,
    Countable d.Action ∧ (Nontrivial Ω → Infinite d.Action) ∧
    ∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
      (∃ κ > 0, ∀ᵐ x ∂P.sumLaw, κ ≤ P.likelihood x o) → (P ⪰[d.problem] Q ↔ P ⪰ᴮ Q) := by
  classical
  have := OneProblem.Block.countable (Ω := Ω)
  have : Nonempty (OneProblem.Block Ω) :=
    ⟨⟨1, Finset.univ, fun i => ⟨0, Finset.mem_univ _, rfl⟩, 1, one_pos, one_pos⟩⟩
  obtain ⟨B, hB⟩ := exists_surjective_nat (OneProblem.Block Ω)
  refine ⟨(OneProblem.problem B o).toCompact, inferInstanceAs (Countable (OneProblem.actions B o)),
    fun hΩ => by have : Nontrivial Ω := hΩ; exact OneProblem.infinite_actions B o,
    fun X Y _ _ _ _ P Q ⟨κ, hκ, hP⟩ => ⟨fun h => OneProblem.blackwellGE_of_rankGE hB h hκ ?_,
      fun h => h.rankGE _⟩⟩
  have hm : MeasurableSet {b : FinDist Ω | κ ≤ b o} :=
    measurableSet_le measurable_const (FinDist.measurable_apply o)
  rw [Experiment.signalDist]
  refine Measure.ae_smul_measure ((ae_map_iff P.measurable_posterior.aemeasurable hm).2 ?_) _
  filter_upwards [hP, P.posterior_eq_likelihood] with x hx h1
  exact hx.trans_eq (h1 o).symm

/-- **Proposition S4 (A single problem with countably many actions).** There is a decision problem
with a compact countable action space in which the ranking at every prior is Blackwell's, for every
experiment `Q` and every experiment `P` for which the likelihood of a given state `o` is bounded
away from zero almost surely. The bound may depend on `P`. -/
theorem exists_countable_problem (o : Ω) : ∃ d : CompactDecisionProblem.{u, u} Ω,
    Countable d.Action ∧
    ∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
      (∃ κ > 0, ∀ᵐ x ∂P.sumLaw, κ ≤ P.likelihood x o) → (P ⪰[d.problem] Q ↔ P ⪰ᴮ Q) := by
  obtain ⟨d, hd, -, h⟩ := exists_countable_problem_aux.{u, w} o
  exact ⟨d, hd, h⟩

omit [Nonempty Ω] in
/-- With at least two states, the actions of the problem in Proposition S4 can be taken to
be countably infinite. Each block supplies a different payoff vector. -/
theorem exists_countablyInfinite_problem [Nontrivial Ω] (o : Ω) :
    ∃ d : CompactDecisionProblem.{u, u} Ω,
      Countable d.Action ∧ Infinite d.Action ∧
      ∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
        [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
        (∃ κ > 0, ∀ᵐ x ∂P.sumLaw, κ ≤ P.likelihood x o) → (P ⪰[d.problem] Q ↔ P ⪰ᴮ Q) := by
  obtain ⟨d, hd, hi, h⟩ := exists_countable_problem_aux.{u, w} o
  exact ⟨d, hd, hi inferInstance, h⟩

/-- In particular, there is a decision problem with a compact countable action space in which the
ranking agrees with Blackwell's whenever the first experiment has bounded likelihood ratios. -/
theorem exists_countable_problem_of_ratioBounded : ∃ d : CompactDecisionProblem.{u, u} Ω,
    Countable d.Action ∧
    ∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
      (∃ R, P.RatioBounded R) → (P ⪰[d.problem] Q ↔ P ⪰ᴮ Q) := by
  obtain ⟨d, hd, h⟩ := exists_countable_problem.{u, w} (Classical.arbitrary Ω)
  refine ⟨d, hd, fun X Y _ _ _ _ P Q ⟨R, hR⟩ => h X Y P Q ?_⟩
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hM : (0 : ℝ) < max R 1 := lt_max_of_lt_right one_pos
  refine ⟨1 / (Fintype.card Ω * max R 1), by positivity, ?_⟩
  filter_upwards [hR, P.sum_likelihood] with x hx hs
  rw [div_le_iff₀ (by positivity)]
  have h0 := P.hasDensity_likelihood.nonneg x
  calc 1 = ∑ i, P.likelihood x i := hs.symm
    _ ≤ ∑ _i : Ω, max R 1 * P.likelihood x (Classical.arbitrary Ω) :=
        Finset.sum_le_sum fun i _ => (hx i _).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 _))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end

end MathEconLib.Information
