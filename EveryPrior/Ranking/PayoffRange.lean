/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Ranking.BoundedRatios
public import EveryPrior.Ranking.Strict

/-!
# Counting distinct payoff vectors

The three parts of Theorem 2, their strict variants, and Proposition S3 allow repeated actions.
The bounds here count only the distinct vectors of payoffs across states.

## Main statements

* `CompactDecisionProblem.exists_payoffReduction` replaces any problem with finite payoff range
  by one with one action per distinct payoff vector.
* `DecisionProblem.loss_eq_of_range_payoff_eq` and `DecisionProblem.value_eq_of_range_payoff_eq`
  show that this replacement preserves losses and values.
* The statements ending in `_payoffRange` apply the reduction to the ranking results.
-/

@[expose] public section

open TopologicalSpace MathEconLib.Probability

namespace MathEconLib.Information

universe u v w z

variable {Ω : Type u} {A B X Y : Type*} [Fintype Ω] [MeasurableSpace X] [MeasurableSpace Y]

namespace DecisionProblem

variable {d : DecisionProblem Ω A} {g : DecisionProblem Ω B}

omit [Fintype Ω] in
private lemma optimalIn_of_payoff_eq (h : Set.range d.payoff = Set.range g.payoff)
    {a : A} {b : B} (he : d.payoff a = g.payoff b) {i : Ω} (ha : a ∈ d.optimalIn i) :
    b ∈ g.optimalIn i := by
  intro b'
  obtain ⟨a', ha'⟩ : g.payoff b' ∈ Set.range d.payoff := by rw [h]; exact ⟨b', rfl⟩
  rw [← he, ← ha']
  exact ha a'

omit [Fintype Ω] in
/-- Duplicating an action does not affect uniqueness of the optimal payoff vector. -/
lemma UniqueOptimal.of_range_payoff_eq (hd : d.UniqueOptimal)
    (h : Set.range d.payoff = Set.range g.payoff) : g.UniqueOptimal := by
  intro i b hb b' hb'
  obtain ⟨a, ha⟩ : g.payoff b ∈ Set.range d.payoff := by rw [h]; exact ⟨b, rfl⟩
  obtain ⟨a', ha'⟩ : g.payoff b' ∈ Set.range d.payoff := by rw [h]; exact ⟨b', rfl⟩
  rw [← ha, ← ha']
  exact hd i a (optimalIn_of_payoff_eq h.symm ha.symm hb)
    a' (optimalIn_of_payoff_eq h.symm ha'.symm hb')

omit [Fintype Ω] in
/-- States sharing an optimal action still share one after duplicate actions are removed. -/
lemma SameCell.of_range_payoff_eq {i j : Ω} (hd : d.SameCell i j)
    (h : Set.range d.payoff = Set.range g.payoff) : g.SameCell i j := by
  obtain ⟨a, hi, hj⟩ := hd
  obtain ⟨b, hb⟩ : d.payoff a ∈ Set.range g.payoff := by rw [← h]; exact ⟨a, rfl⟩
  exact ⟨b, optimalIn_of_payoff_eq h hb.symm hi, optimalIn_of_payoff_eq h hb.symm hj⟩

omit [Fintype Ω] in
private lemma iSup_payoff_eq (h : Set.range d.payoff = Set.range g.payoff) (f : (Ω → ℝ) → ℝ) :
    (⨆ a, f (d.payoff a)) = ⨆ b, f (g.payoff b) := by
  change sSup (Set.range (f ∘ d.payoff)) = sSup (Set.range (f ∘ g.payoff))
  rw [Set.range_comp, Set.range_comp, h]

/-- The best weighted score depends only on the distinct payoff vectors. -/
lemma maxScore_eq_of_range_payoff_eq (h : Set.range d.payoff = Set.range g.payoff) (y : Ω → ℝ) :
    d.maxScore y = g.maxScore y :=
  iSup_payoff_eq h fun p => ∑ i, y i * p i

/-- Removing copies of actions preserves the loss at all state weights. -/
lemma loss_eq_of_range_payoff_eq (h : Set.range d.payoff = Set.range g.payoff) (y : Ω → ℝ) :
    d.loss y = g.loss y := by
  have hb : ∀ i, d.bestPayoff i = g.bestPayoff i := fun i => iSup_payoff_eq h fun p => p i
  simp only [loss, hb, maxScore_eq_of_range_payoff_eq h]

/-- Removing copies of actions preserves value for every experiment and prior. -/
lemma value_eq_of_range_payoff_eq [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] [d.Continuous]
    [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B]
    [Nonempty B] [g.Continuous] (h : Set.range d.payoff = Set.range g.payoff)
    (P : Experiment Ω X) (π : FinDist Ω) : value d P π = value g P π := by
  simp only [value_eq_integral _ P.hasDensity_likelihood, maxScore_eq_of_range_payoff_eq h]

end DecisionProblem

-- A finite menu can be represented in any action universe. This lets us compare the witness
-- in the state universe with the smaller menus in the universe of the given family.
omit [Fintype Ω] in
private lemma payoffReduction (d : CompactDecisionProblem.{u, v} Ω)
    (hf : Finite (Set.range d.problem.payoff)) :
    ∃ g : CompactDecisionProblem.{u, w} Ω,
      ENat.card g.Action = ENat.card (Set.range d.problem.payoff) ∧
      Set.range g.problem.payoff = Set.range d.problem.payoff := by
  let S := Set.range d.problem.payoff
  let C := ULift.{w} (Fin (Nat.card S))
  let e : C ≃ S := Equiv.ulift.trans (Finite.equivFin S).symm
  let : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  let : MeasurableSpace C := ⊤
  have : DiscreteMeasurableSpace C := ⟨fun _ => trivial⟩
  have : Nonempty C := ⟨e.symm ⟨_, Classical.arbitrary d.Action, rfl⟩⟩
  let g : DecisionProblem Ω C := ⟨fun c => (e c).1⟩
  refine ⟨g.toCompact, ?_, ?_⟩
  · change ENat.card C = ENat.card S
    have := Fintype.ofFinite S
    rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_congr e]
  · change Set.range (fun c : C => (e c).1) = S
    ext p
    constructor
    · rintro ⟨c, rfl⟩
      exact (e c).2
    · exact fun hp => ⟨e.symm ⟨p, hp⟩, by simp⟩

omit [Fintype Ω] in
/-- Replace a problem with finite payoff range by one with exactly one action per vector.
The new action type lives in the same universe as the original one. -/
theorem CompactDecisionProblem.exists_payoffReduction (d : CompactDecisionProblem.{u, v} Ω)
    (hf : Finite (Set.range d.problem.payoff)) :
    ∃ g : CompactDecisionProblem.{u, v} Ω,
      ENat.card g.Action = ENat.card (Set.range d.problem.payoff) ∧
      Set.range g.problem.payoff = Set.range d.problem.payoff :=
  payoffReduction d hf

omit [Fintype Ω] in
private lemma card_payoffRange_le (d : CompactDecisionProblem Ω) {K : ℕ}
    (h : ENat.card d.Action ≤ K) : ENat.card (Set.range d.problem.payoff) ≤ K := by
  obtain ⟨hfin, hk⟩ := ENat.card_le_coe_iff.1 h
  have hex : ∀ p : Set.range d.problem.payoff, ∃ a, d.problem.payoff a = p.val := fun p => p.2
  choose f hf using hex
  have hi : Function.Injective f := by
    intro p q he
    exact Subtype.ext ((hf p).symm.trans ((congrArg d.problem.payoff he).trans (hf q)))
  exact ENat.card_le_coe_iff.2
    ⟨Finite.of_injective f hi, (Nat.card_le_card_of_injective f hi).trans hk⟩

section Sufficiency

variable [Nonempty Ω] [StandardBorelSpace X] [Finite Y] [MeasurableSingletonClass Y]
  {P : Experiment Ω X} {Q : Experiment Ω Y}

/-- For finite `Q`, let `m` count its distinct positive-mass posteriors. It suffices to test
menus with at most `m` distinct payoff vectors, regardless of the number of labels. -/
theorem blackwellGE_of_forall_card_le_ncard_payoffRange
    (h : ∀ d : CompactDecisionProblem.{u, u} Ω,
      ENat.card (Set.range d.problem.payoff) ≤ Q.beliefs.ncard → P ⪰[d.problem] Q) : P ⪰ᴮ Q :=
  blackwellGE_of_forall_card_le_ncard fun d hd => h d (card_payoffRange_le d hd)

/-- Theorem 2(iii) for at most two posteriors, allowing duplicate labels in every binary menu. -/
theorem blackwellGE_of_binary_payoffRange (hm : Q.beliefs.ncard ≤ 2)
    (h : ∀ d : CompactDecisionProblem.{u, u} Ω,
      ENat.card (Set.range d.problem.payoff) ≤ 2 → P ⪰[d.problem] Q) : P ⪰ᴮ Q :=
  blackwellGE_of_forall_card_le_ncard_payoffRange fun d hd => h d (hd.trans (by exact_mod_cast hm))

end Sufficiency

open DecisionProblem

section Binary

variable {C : Type z} [DecidableEq Ω] [TopologicalSpace C] [CompactSpace C] [MetrizableSpace C]
  [MeasurableSpace C] [BorelSpace C] [Nonempty C] {g : DecisionProblem Ω C} [g.Continuous]
  {S : Finset Ω}

omit [Fintype Ω] [DecidableEq Ω] in
private lemma exists_binary_reduction (hB : ENat.card (Set.range g.payoff) ≤ 2)
    (hU : g.UniqueOptimal) (hcell : ∀ i j, g.SameCell i j ↔ (i ∈ S ↔ j ∈ S)) :
    ∃ f : CompactDecisionProblem.{u, z} Ω, ENat.card f.Action ≤ 2 ∧ f.problem.UniqueOptimal ∧
      (∀ i j, f.problem.SameCell i j ↔ (i ∈ S ↔ j ∈ S)) ∧
      Set.range f.problem.payoff = Set.range g.payoff := by
  obtain ⟨f, hf, he⟩ := g.toCompact.exists_payoffReduction
    ((ENat.card_le_coe_iff (n := 2)).1 hB).1
  refine ⟨f, hf.le.trans hB, hU.of_range_payoff_eq he.symm, fun i j => ?_, he⟩
  rw [← hcell]
  exact ⟨fun hi => hi.of_range_payoff_eq he, fun hi => hi.of_range_payoff_eq he.symm⟩

/-- The binary loss formula holds for any number of copies of the two payoff vectors. -/
theorem DecisionProblem.exists_hasBinaryLoss_payoffRange
    (hB : ENat.card (Set.range g.payoff) ≤ 2) (hU : g.UniqueOptimal)
    (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) (hcell : ∀ i j, g.SameCell i j ↔ (i ∈ S ↔ j ∈ S)) :
    ∃ c : Ω → ℝ, (∀ i, 0 < c i) ∧ g.HasBinaryLoss S c := by
  obtain ⟨f, hf, hu, hs, he⟩ := exists_binary_reduction hB hU hcell
  obtain ⟨c, hc, h⟩ := exists_hasBinaryLoss hf hu hS hS' hs
  exact ⟨c, hc, fun y hy => (loss_eq_of_range_payoff_eq he y).symm.trans (h y hy)⟩

/-- Theorem 2(i) on standard Borel signal spaces, counting distinct payoff vectors. -/
theorem rankGE_imp_binary_iff_payoffRange {𝒟 : Set (CompactDecisionProblem Ω)} (h𝒟 : 𝒟.Finite)
    (hB : ENat.card (Set.range g.payoff) ≤ 2) (hU : g.UniqueOptimal)
    (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) (hcell : ∀ i j, g.SameCell i j ↔ (i ∈ S ↔ j ∈ S)) :
    (∀ (X Y : Type w) [MeasurableSpace X] [MeasurableSpace Y]
      [StandardBorelSpace X] [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
      (∀ d ∈ 𝒟, P ⪰[d.problem] Q) → P ⪰[g] Q) ↔
      ∃ d ∈ 𝒟, ∃ c : Ω → ℝ, (∀ i, 0 < c i) ∧ d.problem.HasBinaryLoss S c := by
  obtain ⟨f, hf, hu, hs, he⟩ := exists_binary_reduction hB hU hcell
  rw [← rankGE_imp_binary_iff_standardBorel.{u, w} h𝒟 hf hu hS hS' hs]
  simp only [RankGE, value_eq_of_range_payoff_eq he]

/-- A finite reversal in Theorem 2(i) even if the target has duplicate actions. -/
theorem exists_finite_reversal_binary_payoffRange {𝒟 : Set (CompactDecisionProblem Ω)}
    (h𝒟 : 𝒟.Finite) (hB : ENat.card (Set.range g.payoff) ≤ 2) (hU : g.UniqueOptimal)
    (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) (hcell : ∀ i j, g.SameCell i j ↔ (i ∈ S ↔ j ∈ S))
    (hne : ¬ ∃ d ∈ 𝒟, ∃ c : Ω → ℝ, (∀ i, 0 < c i) ∧ d.problem.HasBinaryLoss S c) :
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)),
      (∀ d ∈ 𝒟, P ⪰[d.problem] Q) ∧ ¬ P ⪰[g] Q := by
  obtain ⟨f, hf, hu, hs, he⟩ := exists_binary_reduction hB hU hcell
  obtain ⟨m, n, P, Q, hD, hrev⟩ := exists_finite_reversal_binary h𝒟 hf hu hS hS' hs hne
  exact ⟨m, n, P, Q, hD, by simpa only [RankGE, value_eq_of_range_payoff_eq he] using hrev⟩

/-- The strict binary reversal also permits duplicates in the target problem. -/
theorem exists_finite_reversal_binary_with_margin_payoffRange
    {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (h𝒟 : 𝒟.Finite)
    (hB : ENat.card (Set.range g.payoff) ≤ 2) (hU : g.UniqueOptimal)
    (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) (hcell : ∀ i j, g.SameCell i j ↔ (i ∈ S ↔ j ∈ S))
    (hne : ¬ ∃ d ∈ 𝒟, ∃ c : Ω → ℝ, (∀ i, 0 < c i) ∧ d.problem.HasBinaryLoss S c) :
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)), n ≤ 2 ∧
      ∃ ε : ℝ, 0 < ε ∧ (∀ d ∈ 𝒟, ∀ π : FinDist Ω,
        ε * d.problem.loss π ≤ value d.problem P π - value d.problem Q π) ∧ ¬ P ⪰[g] Q := by
  obtain ⟨f, hf, hu, hs, he⟩ := exists_binary_reduction hB hU hcell
  obtain ⟨m, n, P, Q, hn, ε, hε, hD, hrev⟩ :=
    exists_finite_reversal_binary_with_margin h𝒟 hf hu hS hS' hs hne
  refine ⟨m, n, P, Q, hn, ε, hε, hD, ?_⟩
  simpa only [RankGE, value_eq_of_range_payoff_eq he] using hrev

end Binary

/-- Theorem 2(ii), counting distinct payoff vectors. -/
theorem exists_rankGE_not_blackwellGE_payoffRange
    (hn : 3 ≤ Fintype.card Ω)
    {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (h𝒟 : 𝒟.Finite) (K : ℕ) :
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)),
      (∀ d ∈ 𝒟, P ⪰[d.problem] Q) ∧
      (∀ g : CompactDecisionProblem.{u, v} Ω,
        ENat.card (Set.range g.problem.payoff) ≤ K → P ⪰[g.problem] Q) ∧
      ¬ P ⪰ᴮ Q := by
  obtain ⟨m, n, P, Q, hD, hsmall, hB⟩ :=
    exists_rankGE_not_blackwellGE hn h𝒟 K
  refine ⟨m, n, P, Q, hD, fun g hg π hπ => ?_, hB⟩
  obtain ⟨f, hf, he⟩ := g.exists_payoffReduction (ENat.card_le_coe_iff.1 hg).1
  rw [← value_eq_of_range_payoff_eq he P π, ← value_eq_of_range_payoff_eq he Q π]
  exact hsmall f (hf.le.trans hg) π hπ

/-- Theorem 2(iii), for a given experiment, counting distinct payoff vectors. -/
theorem exists_better_not_blackwellGE_payoffRange
    (hn : 3 ≤ Fintype.card Ω)
    [Nonempty Ω] {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (h𝒟 : 𝒟.Finite)
    (Q : Experiment Ω Y) [Finite Y]
    [MeasurableSingletonClass Y] (hQ : ∀ x i, Q.law i {x} ≠ 0) (hm : 3 ≤ Q.beliefs.ncard) :
    ∃ (n : ℕ) (P : Experiment Ω (Fin n)), (∀ d ∈ 𝒟, P ⪰[d.problem] Q) ∧
      (∀ g : CompactDecisionProblem.{u, v} Ω,
        ENat.card (Set.range g.problem.payoff) < Q.beliefs.ncard →
        P ⪰[g.problem] Q) ∧ ¬ P ⪰ᴮ Q := by
  obtain ⟨n, P, hD, hsmall, hB⟩ :=
    exists_better_not_blackwellGE hn h𝒟 Q hQ hm
  refine ⟨n, P, hD, fun g hg π hπ => ?_, hB⟩
  obtain ⟨f, hf, he⟩ := g.exists_payoffReduction (ENat.card_lt_coe_iff.1 hg).1
  rw [← value_eq_of_range_payoff_eq he P π, ← value_eq_of_range_payoff_eq he Q π]
  exact hsmall f (hf.le.trans_lt hg) π hπ

/-- The strict version of Theorem 2(ii), counting distinct payoff vectors. -/
theorem exists_rankGE_not_blackwellGE_with_margin_payoffRange
    (hn : 3 ≤ Fintype.card Ω)
    {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (h𝒟 : 𝒟.Finite) (K : ℕ) :
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)) (ε : ℝ), 0 < ε ∧
      (∀ d ∈ 𝒟, ∀ π : FinDist Ω,
        ε * d.problem.loss π ≤ value d.problem P π - value d.problem Q π) ∧
      (∀ g : CompactDecisionProblem.{u, v} Ω,
        ENat.card (Set.range g.problem.payoff) ≤ K →
        ∀ π : FinDist Ω, ε * g.problem.loss π ≤ value g.problem P π - value g.problem Q π) ∧
      ¬ P ⪰ᴮ Q := by
  obtain ⟨m, n, P, Q, ε, hε, hD, hsmall, hB⟩ :=
    exists_rankGE_not_blackwellGE_with_margin hn h𝒟 K
  refine ⟨m, n, P, Q, ε, hε, hD, fun g hg π => ?_, hB⟩
  obtain ⟨f, hf, he⟩ := g.exists_payoffReduction (ENat.card_le_coe_iff.1 hg).1
  rw [← loss_eq_of_range_payoff_eq he,
    ← value_eq_of_range_payoff_eq he P π, ← value_eq_of_range_payoff_eq he Q π]
  exact hsmall f (hf.le.trans hg) π

-- Use this both for the menus being compared and for the reversal witness, whose action
-- type can belong to a different universe.
private lemma margin_of_payoffRange_lt {P : Experiment Ω X} {Q : Experiment Ω Y}
    {ε : ℝ} {m : ℕ}
    (h : ∀ f : CompactDecisionProblem.{u, v} Ω, ENat.card f.Action < m →
      ∀ π : FinDist Ω, ε * f.problem.loss π ≤ value f.problem P π - value f.problem Q π)
    (d : CompactDecisionProblem.{u, w} Ω) (hd : ENat.card (Set.range d.problem.payoff) < m)
    (π : FinDist Ω) :
    ε * d.problem.loss π ≤ value d.problem P π - value d.problem Q π := by
  obtain ⟨f, hf, he⟩ := payoffReduction.{u, w, v} d (ENat.card_lt_coe_iff.1 hd).1
  rw [← loss_eq_of_range_payoff_eq he,
    ← value_eq_of_range_payoff_eq he P π, ← value_eq_of_range_payoff_eq he Q π]
  exact h f (hf.le.trans_lt hd) π

/-- For the fixed experiment in Theorem 2(iii), one margin works for all smaller menus and
the reversal at the uniform prior uses exactly `m` distinct payoff vectors. -/
theorem exists_better_uniform_reversal_with_margin_payoffRange
    (hn : 3 ≤ Fintype.card Ω)
    [Nonempty Ω] {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (h𝒟 : 𝒟.Finite)
    (Q : Experiment Ω Y) [Finite Y] [MeasurableSingletonClass Y] (hQ : ∀ x i, Q.law i {x} ≠ 0)
    (hm : 3 ≤ Q.beliefs.ncard) :
    ∃ (n : ℕ) (P : Experiment Ω (Fin n)) (ε : ℝ), 0 < ε ∧
      (∀ d ∈ 𝒟, ∀ π : FinDist Ω,
        ε * d.problem.loss π ≤ value d.problem P π - value d.problem Q π) ∧
      (∀ g : CompactDecisionProblem.{u, v} Ω,
        ENat.card (Set.range g.problem.payoff) < Q.beliefs.ncard →
        ∀ π : FinDist Ω, ε * g.problem.loss π ≤ value g.problem P π - value g.problem Q π) ∧
      ∃ g : CompactDecisionProblem.{u, u} Ω,
        ENat.card (Set.range g.problem.payoff) = Q.beliefs.ncard ∧
        value g.problem P FinDist.uniform < value g.problem Q FinDist.uniform := by
  obtain ⟨n, P, ε, hε, hD, hsmall, g, hg, hlt⟩ :=
    exists_better_uniform_reversal_with_margin hn h𝒟 Q hQ hm
  refine ⟨n, P, ε, hε, hD, margin_of_payoffRange_lt hsmall, g, ?_, hlt⟩
  -- If two labels were duplicates, the margin for smaller menus would rule out the reversal.
  refine le_antisymm (card_payoffRange_le g hg.le) (le_of_not_gt fun h => ?_)
  let π : FinDist Ω := FinDist.uniform
  have h0 := mul_nonneg hε.le (g.problem.loss_nonneg (y := π) π.nonneg)
  exact hlt.not_ge (sub_nonneg.mp (h0.trans (margin_of_payoffRange_lt hsmall g h π)))

/-- The strict version of Theorem 2(iii), counting distinct payoff vectors. -/
theorem exists_better_not_blackwellGE_with_margin_payoffRange
    (hn : 3 ≤ Fintype.card Ω)
    [Nonempty Ω] {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (h𝒟 : 𝒟.Finite)
    (Q : Experiment Ω Y) [Finite Y] [MeasurableSingletonClass Y] (hQ : ∀ x i, Q.law i {x} ≠ 0)
    (hm : 3 ≤ Q.beliefs.ncard) :
    ∃ (n : ℕ) (P : Experiment Ω (Fin n)) (ε : ℝ), 0 < ε ∧
      (∀ d ∈ 𝒟, ∀ π : FinDist Ω,
        ε * d.problem.loss π ≤ value d.problem P π - value d.problem Q π) ∧
      (∀ g : CompactDecisionProblem.{u, v} Ω,
        ENat.card (Set.range g.problem.payoff) < Q.beliefs.ncard →
        ∀ π : FinDist Ω, ε * g.problem.loss π ≤ value g.problem P π - value g.problem Q π) ∧
      ¬ P ⪰ᴮ Q := by
  obtain ⟨n, P, ε, hε, hD, hsmall, g, -, hlt⟩ :=
    exists_better_uniform_reversal_with_margin_payoffRange hn h𝒟 Q hQ hm
  exact ⟨n, P, ε, hε, hD, hsmall, fun h => hlt.not_ge (h.value_le g.problem FinDist.uniform)⟩

/-- Proposition S3, counting distinct payoff vectors. -/
theorem exists_rankGE_not_blackwellGE_ratioBounded_payoffRange
    (hn : 3 ≤ Fintype.card Ω) (K : ℕ) {R : ℝ} (hR : 1 < R) :
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)), P.RatioBounded R ∧
      Q.RatioBounded R ∧
      (∀ d : CompactDecisionProblem.{u, v} Ω,
        ENat.card (Set.range d.problem.payoff) ≤ K → P ⪰[d.problem] Q) ∧
      ¬ P ⪰ᴮ Q := by
  have : Nonempty Ω := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨m, n, P, Q, hP, hQ, hsmall, hB⟩ :=
    exists_rankGE_not_blackwellGE_ratioBounded.{u, v} hn K hR
  refine ⟨m, n, P, Q, hP, hQ, fun g hg π hπ => ?_, hB⟩
  obtain ⟨f, hf, he⟩ := g.exists_payoffReduction (ENat.card_le_coe_iff.1 hg).1
  rw [← value_eq_of_range_payoff_eq he P π, ← value_eq_of_range_payoff_eq he Q π]
  exact hsmall f (hf.le.trans hg) π hπ

end MathEconLib.Information
