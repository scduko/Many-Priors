/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.EqualValues.Transfer
public import EveryPrior.Ranking.Basic
public import Mathlib.Data.Nat.Log

/-!
# The number of binary decisions

A collection of `k` decisions is a family indexed by `Fin k`.

## Main statements

* `exists_identify_iff`: with `r` actions in each problem, `k` problems can identify every
  experiment if and only if `r ^ k ≥ n` (**Remark 1**).
* `isLeast_card_identify`: **Corollary 2(i)**. The smallest number of binary decisions in which
  equal values identify every experiment is `⌈log₂ n⌉`.
* `isLeast_card_rank_binary`, `isLeast_card_rank`: **Corollary 2(ii)**. The smallest number of
  decisions whose ranking implies the ranking in every binary decision is `2 ^ (n - 1) - 1`, and
  this remains so if the decisions may have any number of actions.
* `isLeast_card_blackwell_two_signals`: the paragraph after Corollary 2 on two signals.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Corollary 2 and Remark 1.
-/

@[expose] public section

open Filter Topology TopologicalSpace MathEconLib.Probability

namespace MathEconLib.Information

universe u w

variable {Ω : Type u} [Fintype Ω]

/-! ### Experiments that reveal a label -/

section Reveal

variable {A C : Type*} [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [Fintype C] [DecidableEq C] [MeasurableSpace C] [DiscreteMeasurableSpace C]

/-- The experiment that reveals the label `f i` of the state `i` and nothing else. -/
private noncomputable def Experiment.revealLabel (f : Ω → C) : Experiment Ω C :=
  Experiment.ofMatrix (fun c i => if f i = c then 1 else 0)
    (fun c i => by split_ifs <;> norm_num) fun i => by simp

private lemma value_revealLabel (f : Ω → C) (d : DecisionProblem Ω A) [d.Continuous]
    (π : FinDist Ω) : value d (Experiment.revealLabel f) π = ∑ i, π i * d.bestPayoff i
      - ∑ c, d.loss fun i => π i * if f i = c then 1 else 0 :=
  Experiment.value_ofMatrix_eq_sub _ _ d π

/-- If the label determines an optimal action, then revealing it is worth as much as revealing the
state. -/
private lemma value_revealLabel_of_common (f : Ω → C) (d : DecisionProblem Ω A) [d.Continuous]
    (h : ∀ c, ∃ a, ∀ i, f i = c → a ∈ d.optimalIn i) (π : FinDist Ω) :
    value d (Experiment.revealLabel f) π = ∑ i, π i * d.bestPayoff i := by
  rw [value_revealLabel, sub_eq_self]
  refine Finset.sum_eq_zero fun c _ => ?_
  obtain ⟨a, ha⟩ := h c
  refine d.loss_eq_zero_of_common (a := a) (fun i => ?_) fun i hi => ha i ?_
  · split_ifs
    · rw [mul_one]; exact π.2.1 i
    · rw [mul_zero]
  · by_contra hne
    simp [hne] at hi

end Reveal

/-! ### Corollary 2(i) -/

section PartI

variable [Nonempty Ω]

/-- If equal values in the problems `D j` identify every experiment with finitely many signals, then
no two states have the same vector of optimal actions, however ties are resolved. -/
private theorem injective_of_identify {κ : Type*} {D : κ → CompactDecisionProblem Ω}
    (h : ∀ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)),
      (∀ j, P ∼[(D j).problem] Q) → P ∼ᴮ Q)
    {f : Ω → ∀ j, (D j).Action} (hf : ∀ i j, f i j ∈ (D j).problem.optimalIn i) :
    Function.Injective f := by
  classical
  intro i i' hii'
  by_contra hne
  -- compare the experiment that reveals the vector with the one that reveals the state
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range f)
  let lab : Ω → Fin m := fun i => e ⟨f i, i, rfl⟩
  let num := Fintype.equivFin Ω
  have hlab : ∀ {l l'}, lab l = lab l' → f l = f l' := fun h =>
    congrArg Subtype.val (e.injective h)
  have hval : ∀ j, Experiment.revealLabel lab ∼[(D j).problem] Experiment.revealLabel num :=
    fun j π _ => by
      rw [value_revealLabel_of_common, value_revealLabel_of_common]
      · intro c
        exact ⟨f (num.symm c) j, fun l' hl' => by rw [← hl', num.symm_apply_apply]; exact hf l' j⟩
      · intro c
        obtain ⟨_, l, hl⟩ := e.symm c
        by_cases hc : ∃ l, lab l = c
        · obtain ⟨l, rfl⟩ := hc
          exact ⟨f l j, fun l' hl' => by rw [← hlab hl']; exact hf l' j⟩
        · exact ⟨f l j, fun l' hl' => absurd ⟨l', hl'⟩ hc⟩
  -- the problem of naming the state distinguishes the two experiments
  let g : DecisionProblem Ω (Fin (Fintype.card Ω)) := DecisionProblem.label num
  have : Nonempty (Fin (Fintype.card Ω)) := ⟨num i⟩
  have h1 := (h _ _ _ _ hval).value_eq g FinDist.uniform
  rw [value_revealLabel_of_common num, value_revealLabel] at h1
  · have hu : ∀ i, (0 : ℝ) < (FinDist.uniform : FinDist Ω) i := fullSupport_uniform
    have hnn : ∀ c i,
        0 ≤ (FinDist.uniform : FinDist Ω) i * if lab i = c then (1 : ℝ) else 0 := fun c i =>
      mul_nonneg (hu i).le (by split_ifs <;> norm_num)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => g.loss_nonneg (hnn c)).1
      (by linarith) (lab i) (Finset.mem_univ _)
    obtain ⟨a, ha⟩ := g.exists_common_of_loss_eq_zero (hnn (lab i)) h2
    have h3 := ha i (by simpa using hu i)
    have h4 := ha i' (by
      rw [show lab i' = lab i from congrArg e (Subtype.ext hii'.symm)]; simpa using hu i')
    rw [DecisionProblem.optimalIn_label] at h3 h4
    exact hne (num.injective (h3.symm.trans h4))
  · intro c
    exact ⟨c, fun i' hi' => by rw [DecisionProblem.optimalIn_label]; exact hi'.symm⟩

/-- With at most `r` actions in each problem, `r ^ k ≥ n` is necessary to identify every
experiment. -/
private theorem card_le_pow_of_identify {k r : ℕ} {D : Fin k → CompactDecisionProblem Ω}
    (hD : ∀ j, ENat.card (D j).Action ≤ r)
    (h : ∀ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)),
      (∀ j, P ∼[(D j).problem] Q) → P ∼ᴮ Q) : Fintype.card Ω ≤ r ^ k := by
  have h0 := fun j => ENat.card_le_coe_iff.1 (hD j)
  have := fun j => (h0 j).1
  choose f hf using fun i j => (D j).problem.optimalIn_nonempty i
  have h1 := Nat.card_le_card_of_injective f (injective_of_identify h hf)
  rw [Nat.card_pi, Nat.card_eq_fintype_card] at h1
  exact h1.trans ((Finset.prod_le_prod fun j _ => (h0 j).2).trans (by simp))

/-- If `r ^ k ≥ n`, then `k` problems with `r` actions identify every experiment: give each state
its own vector of labels, and let problem `j` be to name entry `j`. -/
theorem exists_identify_of_card_le {k : ℕ} {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (hk : Fintype.card Ω ≤ Fintype.card A ^ k) :
    ∃ f : Fin k → Ω → A, ∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X]
      [MeasurableSpace Y] [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
      (∀ j, P ∼[DecisionProblem.label (f j)] Q) → P ∼ᴮ Q := by
  classical
  obtain ⟨f⟩ : Nonempty (Ω ↪ (Fin k → A)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hk)
  let D : Fin k → DecisionProblem Ω A := fun j => DecisionProblem.label fun i => f i j
  refine ⟨fun j i => f i j, fun X Y _ _ _ _ P Q h => ?_⟩
  refine SameValue.blackwellEquiv (d := DecisionProblem.sum D)
    (DecisionProblem.uniqueOptimal_sum D fun j => DecisionProblem.uniqueOptimal_label _)
    (fun i i' hii' => ?_) fun π hπ => ?_
  · rw [DecisionProblem.sameCell_sum] at hii'
    exact f.injective (funext fun j => (DecisionProblem.sameCell_label _).1 (hii' j))
  · rw [DecisionProblem.value_sum, DecisionProblem.value_sum]
    exact Finset.sum_congr rfl fun j _ => h j π hπ

omit [Nonempty Ω] in
/-- It is enough to identify experiments with signals in `Fin n`. -/
private lemma identify_fin {κ : Type*} {D : κ → CompactDecisionProblem Ω}
    (h : ∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
      (∀ j, P ∼[(D j).problem] Q) → P ∼ᴮ Q)
    (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n))
    (hPQ : ∀ j, P ∼[(D j).problem] Q) : P ∼ᴮ Q := by
  have hP := P.blackwellEquiv_map MeasurableEquiv.ulift.{0, w}.symm
  have hQ := Q.blackwellEquiv_map MeasurableEquiv.ulift.{0, w}.symm
  refine (hP.trans (h _ _ _ _ fun j π hπ => ?_)).trans hQ.symm
  rw [← hP.value_eq, ← hQ.value_eq]
  exact hPQ j π hπ

/-- **Remark 1, last claim.** If each problem has `r` actions and a unique optimal action for each
known state, then `k` problems can determine every experiment if and only if `r ^ k ≥ n`. -/
theorem exists_identify_iff {k r : ℕ} (hr : 0 < r) :
    (∃ D : Fin k → DecisionProblem Ω (Fin r), (∀ j, (D j).UniqueOptimal) ∧
      ∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
        [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
        (∀ j, P ∼[D j] Q) → P ∼ᴮ Q) ↔ Fintype.card Ω ≤ r ^ k := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  constructor
  · rintro ⟨D, -, h⟩
    exact card_le_pow_of_identify (D := fun j => (D j).toCompact) (r := r) (fun j => by simp)
      (identify_fin h)
  · intro h
    obtain ⟨f, hf⟩ := exists_identify_of_card_le (Ω := Ω) (k := k) (A := Fin r) (by simpa using h)
    exact ⟨_, fun j => DecisionProblem.uniqueOptimal_label _, hf⟩

/-- **Corollary 2(i).** The smallest number of binary decisions in which equal values identify every
experiment is `⌈log₂ n⌉`. -/
theorem isLeast_card_identify : IsLeast {k : ℕ | ∃ D : Fin k → DecisionProblem Ω Bool,
    ∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
      (∀ j, P ∼[D j] Q) → P ∼ᴮ Q}
    (Nat.clog 2 (Fintype.card Ω)) := by
  constructor
  · obtain ⟨f, hf⟩ := exists_identify_of_card_le (Ω := Ω) (k := Nat.clog 2 (Fintype.card Ω))
      (A := Bool) (by simpa using Nat.le_pow_clog one_lt_two _)
    exact ⟨_, hf⟩
  · rintro k ⟨D, h⟩
    exact Nat.clog_le_of_le_pow (card_le_pow_of_identify (D := fun j => (D j).toCompact) (r := 2)
      (fun j => by simp) (identify_fin h))

end PartI

/-! ### Corollary 2(ii) -/

section PartII

variable {A B X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace B]
  [CompactSpace B] [Nonempty B]

namespace DecisionProblem

private lemma HasBinaryLoss.compl [DecidableEq Ω] {d : DecisionProblem Ω A} {S : Finset Ω}
    {c : Ω → ℝ} (h : d.HasBinaryLoss S c) : d.HasBinaryLoss Sᶜ c := fun y hy => by
  rw [compl_compl, min_comm]; exact h y hy

/-- Every binary decision has a binary loss, where stakes may be zero in case of ties, and where
one of the two sets may be empty. -/
private theorem exists_hasBinaryLoss_nonneg [DecidableEq Ω] {g : DecisionProblem Ω B} [g.Continuous]
    (hB : ENat.card B ≤ 2) :
    ∃ (S : Finset Ω) (c : Ω → ℝ), (∀ i, 0 ≤ c i) ∧ g.HasBinaryLoss S c := by
  classical
  obtain ⟨a₁, a₂, hall⟩ := ENat.exists_forall_eq_or_eq hB
  let S : Finset Ω := Finset.univ.filter fun i => g.regret a₁ i = 0
  have r2 : ∀ i, i ∉ S → g.regret a₂ i = 0 := fun i hi => by
    have h1 : a₁ ∉ g.optimalIn i := fun h => hi (by simp [S, g.regret_eq_zero_iff.2 h])
    obtain ⟨a, ha⟩ := g.optimalIn_nonempty i
    rcases hall a with rfl | rfl
    exacts [absurd ha h1, g.regret_eq_zero_iff.2 ha]
  have r1 : ∀ i, i ∈ S → g.regret a₁ i = 0 := fun i hi => by simpa [S] using hi
  refine ⟨S, fun i => g.regret a₁ i + g.regret a₂ i,
    fun i => add_nonneg (g.regret_nonneg _ _) (g.regret_nonneg _ _), fun y hy => ?_⟩
  have e2 : ∑ i, y i * g.regret a₂ i = ∑ i ∈ S, (g.regret a₁ i + g.regret a₂ i) * y i := by
    rw [← Finset.sum_add_sum_compl S, Finset.sum_eq_zero (s := Sᶜ) fun i hi => by
      rw [r2 i (Finset.mem_compl.1 hi), mul_zero], add_zero]
    exact Finset.sum_congr rfl fun i hi => by rw [r1 i hi]; ring
  have e1 : ∑ i, y i * g.regret a₁ i = ∑ i ∈ Sᶜ, (g.regret a₁ i + g.regret a₂ i) * y i := by
    rw [← Finset.sum_add_sum_compl S, Finset.sum_eq_zero (s := S) fun i hi => by
      rw [r1 i hi, mul_zero], zero_add]
    exact Finset.sum_congr rfl fun i hi => by rw [r2 i (Finset.mem_compl.1 hi)]; ring
  rw [← e1, ← e2]
  refine le_antisymm (le_min (g.loss_le y a₂) (g.loss_le y a₁)) ?_
  obtain ⟨a, ha⟩ := g.exists_loss_eq y
  rw [ha]
  rcases hall a with rfl | rfl
  exacts [min_le_right _ _, min_le_left _ _]

/-- The division in a binary loss is determined by the loss. -/
private lemma HasBinaryLoss.loss_pair_eq_zero_iff [DecidableEq Ω] {d : DecisionProblem Ω A}
    {S : Finset Ω} {c : Ω → ℝ} (h : d.HasBinaryLoss S c) (hc : ∀ i, 0 < c i) (i j : Ω) :
    d.loss (Pi.single i 1 + Pi.single j 1) = 0 ↔ (i ∈ S ↔ j ∈ S) := by
  have hnn : ∀ l, 0 ≤ (Pi.single i 1 + Pi.single j 1 : Ω → ℝ) l := fun l => by
    simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> norm_num
  have hs : ∀ T : Finset Ω, ∑ l ∈ T, c l * (Pi.single i 1 + Pi.single j 1 : Ω → ℝ) l
      = (if i ∈ T then c i else 0) + if j ∈ T then c j else 0 := fun T => by
    simp [mul_add, Finset.sum_add_distrib, Pi.single_apply]
  rw [h _ hnn, hs, hs]
  have h1 := hc i
  have h2 := hc j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp only [hi, hj, Finset.mem_compl, ite_true, ite_false, not_true_eq_false, not_false_eq_true,
      add_zero, zero_add, iff_true, iff_false]
  · exact min_eq_right (by positivity)
  · exact (lt_min h1 h2).ne'
  · exact (lt_min h2 h1).ne'
  · exact min_eq_left (by positivity)

end DecisionProblem

open DecisionProblem

variable [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty Ω]

/-- If the loss is zero, then every experiment is worth as much as knowing the state. -/
private lemma value_eq_of_loss_eq_zero {g : DecisionProblem Ω B} [g.Continuous]
    (h : ∀ y : Ω → ℝ, (∀ i, 0 ≤ y i) → g.loss y = 0) (P : Experiment Ω X) (π : FinDist Ω) :
    value g P π = ∑ i, π i * g.bestPayoff i := by
  rw [value_eq_sub_loss_signalDist]
  have : ∀ b : FinDist Ω, g.loss (fun i => π i * b i) = 0 := fun b =>
    h _ fun i => mul_nonneg (π.2.1 i) (b.2.1 i)
  simp [this]

/-- If one of the two sets is empty, then all experiments are equally valuable. -/
private lemma rankGE_of_loss_eq_zero {g : DecisionProblem Ω B} [g.Continuous]
    (h : ∀ y : Ω → ℝ, (∀ i, 0 ≤ y i) → g.loss y = 0) (P : Experiment Ω X) (Q : Experiment Ω Y) :
    P ⪰[g] Q := by
  classical
  exact fun π _ => by rw [value_eq_of_loss_eq_zero h, value_eq_of_loss_eq_zero h]

/-- The divisions of the states into two nonempty sets, each represented by the set that does not
contain the state `i₀`. -/
private def divisions [DecidableEq Ω] (i₀ : Ω) : Finset (Finset Ω) :=
    (Finset.univ.erase i₀).powerset.erase ∅

omit [Nonempty Ω] in
private lemma mem_divisions [DecidableEq Ω] {i₀ : Ω} {S : Finset Ω} : S ∈ divisions i₀ ↔ S.Nonempty
    ∧ i₀ ∉ S := by
  simp only [divisions, Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
  refine and_congr_right fun _ => ⟨fun h hi => ?_, fun h j hj => ?_⟩
  · exact (Finset.mem_erase.1 (h hi)).1 rfl
  · exact Finset.mem_erase.2 ⟨fun hji => h (hji ▸ hj), Finset.mem_univ _⟩

omit [Nonempty Ω] in
private lemma card_divisions [DecidableEq Ω] (i₀ : Ω) : (divisions i₀).card = 2 ^
    (Fintype.card Ω - 1) - 1 := by
  rw [divisions, Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- One decision for each division is enough. -/
private theorem exists_rank_binary : ∃ D : Fin (2 ^ (Fintype.card Ω - 1) - 1) → DecisionProblem Ω
    Bool, ∀ (X Y : Type w) [MeasurableSpace X] [MeasurableSpace Y] (P : Experiment Ω X)
      (Q : Experiment Ω Y), (∀ j, P ⪰[D j] Q) → ∀ g : DecisionProblem Ω Bool, P ⪰[g] Q := by
  classical
  let i₀ : Ω := Classical.arbitrary Ω
  let e := Finset.equivFinOfCardEq (card_divisions i₀)
  let D : Fin (2 ^ (Fintype.card Ω - 1) - 1) → DecisionProblem Ω Bool := fun j =>
    label fun i => decide (i ∈ (e.symm j).1)
  refine ⟨D, fun X Y _ _ P Q h g => ?_⟩
  obtain ⟨S, c, hc, hgc⟩ := exists_hasBinaryLoss_nonneg (g := g) (by simp)
  -- a division without `i₀` in the first set
  have key : ∀ S : Finset Ω, i₀ ∉ S → g.HasBinaryLoss S c → P ⪰[g] Q := by
    intro S hS hgc
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine rankGE_of_loss_eq_zero (fun y hy => ?_) P Q
      rw [hgc y hy, Finset.sum_empty]
      exact min_eq_left (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hy i))
    · let j := e ⟨S, mem_divisions.2 ⟨hne, hS⟩⟩
      have hj : (e.symm j).1 = S := by simp [j]
      obtain ⟨c', hc', hDc⟩ := exists_hasBinaryLoss
        (g := label fun i => decide (i ∈ S)) (by simp) (uniqueOptimal_label _) hne
          ⟨i₀, Finset.mem_compl.2 hS⟩
        fun i i' => by rw [sameCell_label, decide_eq_decide]
      have h1 : P ⪰[label fun i => decide (i ∈ S)] Q := by
        have := h j
        simp only [D, hj] at this
        exact this
      exact h1.of_hasBinaryLoss hDc hgc hc' hc
  by_cases hi : i₀ ∈ S
  · exact key Sᶜ (by simpa using hi) hgc.compl
  · exact key S hi hgc

/-- A problem is needed for each division, whatever the numbers of actions. -/
private theorem le_of_rank_binary {k : ℕ} {D : Fin k → CompactDecisionProblem Ω}
    (h : ∀ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)),
      (∀ j, P ⪰[(D j).problem] Q) → ∀ g : DecisionProblem Ω Bool, P ⪰[g] Q) :
    2 ^ (Fintype.card Ω - 1) - 1 ≤ k := by
  classical
  let i₀ : Ω := Classical.arbitrary Ω
  have h1 : ∀ S : divisions i₀,
      ∃ j, ∃ c : Ω → ℝ, (∀ i, 0 < c i) ∧ (D j).problem.HasBinaryLoss S.1 c := by
    rintro ⟨S, hS⟩
    obtain ⟨hne, hi₀⟩ := mem_divisions.1 hS
    by_contra hcon
    obtain ⟨m, n, P, Q, h2, h3⟩ := exists_finite_reversal_binary (Set.finite_range D)
      (g := label fun i => decide (i ∈ S)) (by simp) (uniqueOptimal_label _) hne
      ⟨i₀, Finset.mem_compl.2 hi₀⟩ (fun i i' => by rw [sameCell_label, decide_eq_decide])
      (by rintro ⟨_, ⟨j, rfl⟩, c, hc, hD⟩; exact hcon ⟨j, c, hc, hD⟩)
    exact h3 (h m n P Q (fun j => h2 _ ⟨j, rfl⟩) _)
  choose f c hc hf using h1
  have hinj : Function.Injective f := by
    intro S T hST
    have h2 := hf S
    rw [hST] at h2
    have h3 : ∀ i, (i ∈ S.1 ↔ i₀ ∈ S.1) ↔ (i ∈ T.1 ↔ i₀ ∈ T.1) := fun i => by
      rw [← h2.loss_pair_eq_zero_iff (hc S), ← (hf T).loss_pair_eq_zero_iff (hc T)]
    have hS := (mem_divisions.1 S.2).2
    have hT := (mem_divisions.1 T.2).2
    refine Subtype.ext (Finset.ext fun i => ?_)
    have := h3 i
    tauto
  have := Fintype.card_le_of_injective f hinj
  rwa [Fintype.card_coe, card_divisions, Fintype.card_fin] at this

omit [Nonempty Ω] in
/-- It is enough to rank experiments with signals in `Fin n`. -/
private lemma rank_fin {κ : Type*} {D : κ → CompactDecisionProblem Ω}
    (h : ∀ (X Y : Type w) [MeasurableSpace X] [MeasurableSpace Y] (P : Experiment Ω X)
      (Q : Experiment Ω Y), (∀ j, P ⪰[(D j).problem] Q) →
      ∀ g : DecisionProblem Ω Bool, P ⪰[g] Q)
    (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n))
    (hPQ : ∀ j, P ⪰[(D j).problem] Q) (g : DecisionProblem Ω Bool) : P ⪰[g] Q := by
  classical
  have hP := P.blackwellEquiv_map MeasurableEquiv.ulift.{0, w}.symm
  have hQ := Q.blackwellEquiv_map MeasurableEquiv.ulift.{0, w}.symm
  exact (hP.rankGE_iff hQ g).2 (h _ _ _ _ (fun j => (hP.rankGE_iff hQ _).1 (hPQ j)) g)

/-- **Corollary 2(ii).** The smallest number of binary decisions whose ranking implies the ranking
in every binary decision is `2 ^ (n - 1) - 1`. By `RankGE.of_forall_bool` it does not matter how the
two actions are called. -/
theorem isLeast_card_rank_binary : IsLeast {k : ℕ | ∃ D : Fin k → DecisionProblem Ω Bool,
    ∀ (X Y : Type w) [MeasurableSpace X] [MeasurableSpace Y] (P : Experiment Ω X)
      (Q : Experiment Ω Y), (∀ j, P ⪰[D j] Q) → ∀ g : DecisionProblem Ω Bool, P ⪰[g] Q}
    (2 ^ (Fintype.card Ω - 1) - 1) := by
  classical
  exact ⟨exists_rank_binary, fun _ ⟨D, h⟩ =>
    le_of_rank_binary (D := fun j => (D j).toCompact) (rank_fin h)⟩

/-- **Corollary 2(ii), last sentence.** This remains the smallest number if the collection may
include problems with any number of actions. -/
theorem isLeast_card_rank : IsLeast {k : ℕ | ∃ D : Fin k → CompactDecisionProblem.{u, 0} Ω,
    ∀ (X Y : Type w) [MeasurableSpace X] [MeasurableSpace Y] (P : Experiment Ω X)
      (Q : Experiment Ω Y), (∀ j, P ⪰[(D j).problem] Q) →
      ∀ g : DecisionProblem Ω Bool, P ⪰[g] Q}
    (2 ^ (Fintype.card Ω - 1) - 1) := by
  classical
  obtain ⟨D, hD⟩ := exists_rank_binary (Ω := Ω)
  exact ⟨⟨fun j => (D j).toCompact, hD⟩, fun _ ⟨_, h⟩ => le_of_rank_binary (rank_fin h)⟩

/-- **After Corollary 2.** If `Q` is known to have at most two signals, then the smallest
number of problems in which the ranking implies Blackwell's is also `2 ^ (n - 1) - 1`. -/
theorem isLeast_card_blackwell_two_signals :
    IsLeast {k : ℕ | ∃ D : Fin k → CompactDecisionProblem.{u, 0} Ω,
      ∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
        [MeasurableSingletonClass Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
        ENat.card Y ≤ 2 → (∀ j, P ⪰[(D j).problem] Q) → P ⪰ᴮ Q}
      (2 ^ (Fintype.card Ω - 1) - 1) := by
  classical
  constructor
  · obtain ⟨D, hD⟩ := exists_rank_binary (Ω := Ω)
    refine ⟨fun j => (D j).toCompact, fun X Y _ _ _ _ P Q hY h => ?_⟩
    obtain ⟨hfin, hcard⟩ := (ENat.card_le_coe_iff (n := 2)).1 hY
    refine blackwellGE_of_binary ?_ fun d hd => .of_forall_bool (hD X Y P Q h) hd
    calc Q.beliefs.ncard ≤ (Set.range Q.posterior).ncard :=
          Set.ncard_le_ncard Q.beliefs_subset_range (Set.finite_range _)
      _ ≤ Nat.card Y := by
          rw [← Set.image_univ, ← Set.ncard_univ]
          exact Set.ncard_image_le Set.finite_univ
      _ ≤ 2 := hcard
  · rintro k ⟨D, hD⟩
    refine le_of_rank_binary (D := D) fun m n P Q h g π hπ => ?_
    obtain ⟨δ, hδ, hval⟩ := Q.exists_value_map_eq g π
    have hP := P.blackwellEquiv_map MeasurableEquiv.ulift.{0, w}.symm
    have hQ := (Q.map δ hδ).blackwellEquiv_map MeasurableEquiv.ulift.{0, w}.symm
    have hB := hD _ _ _ _ (by simp) fun j => (hP.rankGE_iff hQ _).1 fun π hπ =>
      ((BlackwellGE.of_map hδ fun _ => rfl).rankGE (D j).problem π hπ).trans (h j π hπ)
    rw [← hval, hP.value_eq, hQ.value_eq]
    exact hB.value_le g π

end PartII

end MathEconLib.Information
