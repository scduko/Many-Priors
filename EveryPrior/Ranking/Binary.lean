/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Ranking.Limits
public import EveryPrior.Experiment.Constructions

/-!
# Rankings in binary decisions

A binary decision is a problem whose action space has at most two elements,
`ENat.card d.Action ≤ 2`.

## Main definitions

* `DecisionProblem.HasBinaryLoss d S c`: the loss of `d` is the binary loss of eq. (8), with
  division `S`, `Sᶜ` and stakes `c`.
* `DecisionProblem.pair d a₁ a₂`: the problem with the two actions `a₁` and `a₂` only.

## Main statements

* `DecisionProblem.exists_hasBinaryLoss`: a binary decision with a unique optimal action in each
  known state that divides the states into `S` and `Sᶜ` has such a loss.
* `DecisionProblem.HasBinaryLoss.exists_pair`: a problem with this loss can be reduced to two
  actions without affecting value (footnote to eq. (8)).
* `rankGE_imp_binary_iff`: **Theorem 2(i)**.
* `exists_finite_reversal_binary`: the claim in Theorem 2(i) about finite experiments.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section 4.1 and Theorem 2(i).
-/

@[expose] public section

open Filter Topology TopologicalSpace Matrix MathEconLib.Probability

namespace MathEconLib.Information

universe u w

variable {Ω : Type u} {A B X Y : Type*} [Fintype Ω]

omit [Fintype Ω] in
/-- Two continuous functions that agree at positive weights agree at nonnegative weights. -/
private lemma eq_of_eq_on_pos {f g : (Ω → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : Ω → ℝ, (∀ i, 0 < y i) → f y = g y) {y : Ω → ℝ} (hy : ∀ i, 0 ≤ y i) : f y = g y := by
  have hc : Continuous fun δ : ℝ => fun i => y i + δ := by fun_prop
  have hlim : ∀ {φ : (Ω → ℝ) → ℝ}, Continuous φ →
      Tendsto (fun δ : ℝ => φ fun i => y i + δ) (𝓝[>] 0) (𝓝 (φ y)) := fun {φ} hφ => by
    have := (hφ.comp hc).tendsto 0
    simp only [Function.comp_def, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (hlim hf) ((hlim hg).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (h _ fun i => add_pos_of_nonneg_of_pos (hy i) hδ).symm

/-- If `g.loss` can be approximated by sums of rescaled losses with nonnegative weights, then its
normalization is in the closed convex hull of the normalized rescaled losses. -/
private lemma mem_closure_convexHull_of_approximable {𝒟 : Set (CompactDecisionProblem Ω)}
    {g : DecisionProblem Ω B}
    (hg : Approximable 𝒟 (Set.Ici 0) g.loss) (h1 : 0 < g.loss fun _ => 1) :
    (fun y : PosWeights Ω => g.loss y.1 / g.loss fun _ => 1) ∈
      closure (convexHull ℝ (rescaledClass 𝒟)) := by
  set N := g.loss fun _ => 1 with hN
  refine mem_closure_convexHull_of_close (div_self h1.ne') fun T ε hε => ?_
  set M := 1 + ∑ y ∈ T, ∑ i, y.1 i with hM
  have hyM : ∀ y ∈ T, ∀ i, y.1 i ≤ M := fun y hy i => by
    have h2 : y.1 i ≤ ∑ j, y.1 j :=
      Finset.single_le_sum (fun j _ => (y.2 j).le) (Finset.mem_univ i)
    have h3 : ∑ j, y.1 j ≤ ∑ y ∈ T, ∑ j, y.1 j :=
      Finset.single_le_sum (f := fun y : PosWeights Ω => ∑ j, y.1 j)
        (fun y _ => Finset.sum_nonneg fun j _ => (y.2 j).le) hy
    linarith
  have hM0 : 0 < M := by
    have : 0 ≤ ∑ y ∈ T, ∑ i, y.1 i :=
      Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun i _ => (y.2 i).le
    linarith
  obtain ⟨ψ, hψ, hclose⟩ := hg (ε * N / (2 * M)) (by positivity)
  refine ⟨N⁻¹ • ψ, hψ.smul (fun c hc t ht => mul_nonneg ht hc) (inv_nonneg.2 h1.le),
    fun y hy => ?_⟩
  have h2 := hclose (M⁻¹ • y.1) fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]
    refine ⟨mul_nonneg (inv_nonneg.2 hM0.le) (y.2 i).le, ?_⟩
    rw [inv_mul_le_iff₀ hM0, mul_one]
    exact hyM y hy i
  rw [hψ.apply_smul (inv_nonneg.2 hM0.le), g.loss_smul (inv_nonneg.2 hM0.le), ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.2 hM0), inv_mul_le_iff₀ hM0] at h2
  rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, ← sub_div, abs_div, abs_of_pos h1,
    div_lt_iff₀ h1]
  calc |ψ y.1 - g.loss y.1| ≤ M * (ε * N / (2 * M)) := h2
    _ = ε * N / 2 := by field_simp
    _ < ε * N := half_lt_self (by positivity)

/-- A minimum of linear forms depends on every coordinate on which some form depends. -/
lemma MinOfForms.dep {κ : Type*} [Finite κ] {L : PosWeights Ω → ℝ} {lam : κ → Ω → ℝ}
    {p : κ → PosWeights Ω} (h : MinOfForms L lam p) {k : κ} {i : Ω} (hi : 0 < lam k i) :
    ∃ y y' : PosWeights Ω, (∀ j, j ≠ i → y'.1 j = y.1 j) ∧ L y < L y' := by
  classical
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := ((h.eventually_eq k (Pi.single i 1)).and
    (eventually_pos (p k) (Pi.single i 1)) |>.and self_mem_nhdsWithin).exists
  have hδ : (0 : ℝ) < δ := h3
  refine ⟨p k, ⟨_, h2⟩, fun j hj => by simp [hj], ?_⟩
  rw [h1 h2, h.eq_at, dotProduct_add, dotProduct_smul, dotProduct_single_one, smul_eq_mul]
  exact lt_add_of_pos_right _ (mul_pos hδ hi)

namespace DecisionProblem

variable [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B]

variable [DecidableEq Ω]

/-- The loss of `d` is the binary loss (8) with division `S`, `Sᶜ` and stakes `c`. -/
def HasBinaryLoss {A : Type*} (d : DecisionProblem Ω A) (S : Finset Ω) (c : Ω → ℝ) : Prop :=
  ∀ y : Ω → ℝ, (∀ i, 0 ≤ y i) → d.loss y = min (∑ i ∈ S, c i * y i) (∑ i ∈ Sᶜ, c i * y i)

omit [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B] in
/-- A binary decision with a unique optimal action for each known state that divides the states
into the nonempty sets `S` and `Sᶜ` has the loss (8). -/
theorem exists_hasBinaryLoss {g : DecisionProblem Ω B} [g.Continuous] (hB : ENat.card B ≤ 2)
    (hU : g.UniqueOptimal) {S : Finset Ω} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    (hcell : ∀ i j, g.SameCell i j ↔ (i ∈ S ↔ j ∈ S)) :
    ∃ c : Ω → ℝ, (∀ i, 0 < c i) ∧ g.HasBinaryLoss S c := by
  obtain ⟨i₀, hi₀⟩ := hS
  obtain ⟨j₀, hj₀⟩ := hS'
  rw [Finset.mem_compl] at hj₀
  obtain ⟨a₁, ha₁⟩ := g.optimalIn_nonempty i₀
  obtain ⟨a₂, ha₂⟩ := g.optimalIn_nonempty j₀
  have h1 : ∀ i, a₁ ∈ g.optimalIn i ↔ i ∈ S := fun i => by
    rw [← hU.sameCell_iff ha₁, hcell]; simp [hi₀]
  have h2 : ∀ i, a₂ ∈ g.optimalIn i ↔ i ∉ S := fun i => by
    rw [← hU.sameCell_iff ha₂, hcell]; simp [hj₀]
  have hne : a₁ ≠ a₂ := fun h => hj₀ ((h1 j₀).1 (h ▸ ha₂))
  have hall : ∀ a, a = a₁ ∨ a = a₂ := by
    obtain ⟨b₁, b₂, hb⟩ := ENat.exists_forall_eq_or_eq hB
    intro a
    rcases hb a₁ with h | h <;> rcases hb a₂ with h' | h' <;> rcases hb a with h'' | h'' <;>
      subst_vars <;> simp_all
  have r1 : ∀ i, i ∈ S → g.regret a₁ i = 0 := fun i hi => g.regret_eq_zero_iff.2 ((h1 i).2 hi)
  have r2 : ∀ i, i ∉ S → g.regret a₂ i = 0 := fun i hi => g.regret_eq_zero_iff.2 ((h2 i).2 hi)
  have r1' : ∀ i, i ∉ S → 0 < g.regret a₁ i := fun i hi =>
    (g.regret_nonneg _ _).lt_of_ne fun h => hi ((h1 i).1 (g.regret_eq_zero_iff.1 h.symm))
  have r2' : ∀ i, i ∈ S → 0 < g.regret a₂ i := fun i hi =>
    (g.regret_nonneg _ _).lt_of_ne fun h => (h2 i).1 (g.regret_eq_zero_iff.1 h.symm) hi
  refine ⟨fun i => g.regret a₁ i + g.regret a₂ i, fun i => ?_, fun y hy => ?_⟩
  · beta_reduce
    by_cases hi : i ∈ S
    · rw [r1 i hi, zero_add]; exact r2' i hi
    · rw [r2 i hi, add_zero]; exact r1' i hi
  · have e2 : ∑ i, y i * g.regret a₂ i = ∑ i ∈ S, (g.regret a₁ i + g.regret a₂ i) * y i := by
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

/-- The two linear forms of the binary loss. -/
private def binaryForm (S : Finset Ω) (c : Ω → ℝ) (k : Bool) (i : Ω) : ℝ :=
  if (i ∈ S) ↔ k = true then c i else 0

private lemma binaryForm_true (S : Finset Ω) (c y : Ω → ℝ) :
    binaryForm S c true ⬝ᵥ y = ∑ i ∈ S, c i * y i := by
  simp [binaryForm, dotProduct, ite_mul, Finset.sum_ite_mem]

private lemma binaryForm_false (S : Finset Ω) (c y : Ω → ℝ) :
    binaryForm S c false ⬝ᵥ y = ∑ i ∈ Sᶜ, c i * y i := by
  have : ∀ i, binaryForm S c false i * y i = if i ∈ Sᶜ then c i * y i else 0 := fun i => by
    by_cases hi : i ∈ S <;> simp [binaryForm, hi]
  simp only [dotProduct, this, Finset.sum_ite_mem, Finset.univ_inter]

/-- Points at which one of the two pieces is strictly smaller, or at which both are equal. -/
private noncomputable def binaryPoint (S : Finset Ω) (c : Ω → ℝ) (hc : ∀ i, 0 < c i) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) : PosWeights Ω :=
  ⟨fun i => (if i ∈ S then s / S.card else t / Sᶜ.card) / c i, fun i => by
    refine div_pos ?_ (hc i)
    split_ifs with hi
    · exact div_pos hs (by exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩)
    · exact div_pos ht (by exact_mod_cast Finset.card_pos.2 ⟨i, Finset.mem_compl.2 hi⟩)⟩

private lemma binaryForm_true_point {S : Finset Ω} (hS : S.Nonempty) {c : Ω → ℝ} (hc : ∀ i, 0 < c i)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    binaryForm S c true ⬝ᵥ (binaryPoint S c hc s t hs ht).1 = s := by
  rw [binaryForm_true]
  have h0 : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  calc _ = ∑ i ∈ S, s / S.card := Finset.sum_congr rfl fun i hi => by
        have := (hc i).ne'
        simp only [binaryPoint, hi, ite_true]; field_simp
    _ = s := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp

private lemma binaryForm_false_point {S : Finset Ω} (hS : Sᶜ.Nonempty) {c : Ω → ℝ}
    (hc : ∀ i, 0 < c i) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    binaryForm S c false ⬝ᵥ (binaryPoint S c hc s t hs ht).1 = t := by
  rw [binaryForm_false]
  have h0 : (Sᶜ.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  calc _ = ∑ i ∈ Sᶜ, t / Sᶜ.card := Finset.sum_congr rfl fun i hi => by
        have := (hc i).ne'
        simp only [binaryPoint, Finset.mem_compl.1 hi, ite_false]; field_simp
    _ = t := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp

/-- The points at which the two pieces of the binary loss are strictly smallest. -/
private noncomputable def binaryPoints (S : Finset Ω) (c : Ω → ℝ) (hc : ∀ i, 0 < c i) (k : Bool) :
    PosWeights Ω :=
  bif k then binaryPoint S c hc 1 2 one_pos two_pos else binaryPoint S c hc 2 1 two_pos one_pos

private lemma minOfForms_binary {L : PosWeights Ω → ℝ} {S : Finset Ω} {c : Ω → ℝ}
    (hL : ∀ y, L y = min (∑ i ∈ S, c i * y.1 i) (∑ i ∈ Sᶜ, c i * y.1 i))
    (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) (hc : ∀ i, 0 < c i) :
    MinOfForms L (binaryForm S c) (binaryPoints S c hc) where
  nonneg k i := by
    unfold binaryForm; split_ifs
    exacts [(hc i).le, le_rfl]
  exists_zero i := ⟨!decide (i ∈ S), by simp [binaryForm]⟩
  le y k := by
    rw [hL]
    cases k
    · rw [binaryForm_false]; exact min_le_right _ _
    · rw [binaryForm_true]; exact min_le_left _ _
  exists_eq y := by
    rw [hL]
    rcases min_choice (∑ i ∈ S, c i * y.1 i) (∑ i ∈ Sᶜ, c i * y.1 i) with h | h
    · exact ⟨true, by rw [binaryForm_true]; exact h⟩
    · exact ⟨false, by rw [binaryForm_false]; exact h⟩
  lt k j hjk := by
    cases k <;> cases j <;> simp only [ne_eq, not_true_eq_false] at hjk
    · change _ ⬝ᵥ (binaryPoint S c hc 2 1 two_pos one_pos).1 <
        _ ⬝ᵥ (binaryPoint S c hc 2 1 two_pos one_pos).1
      rw [binaryForm_true_point hS, binaryForm_false_point hS']; norm_num
    · change _ ⬝ᵥ (binaryPoint S c hc 1 2 one_pos two_pos).1 <
        _ ⬝ᵥ (binaryPoint S c hc 1 2 one_pos two_pos).1
      rw [binaryForm_true_point hS, binaryForm_false_point hS']; norm_num

private lemma rigid_binaryForm {S : Finset Ω} {c : Ω → ℝ} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    (hc : ∀ i, 0 < c i) : Rigid (binaryForm S c) := by
  intro u hu
  obtain ⟨γ, hγ⟩ := hu true false (binaryPoint S c hc 1 1 one_pos one_pos) (by simp)
    (by rw [binaryForm_true_point hS, binaryForm_false_point hS']) (by simp)
  refine ⟨γ, fun j k => ?_⟩
  cases j <;> cases k
  · simp
  · rw [← neg_sub (u true), hγ, ← smul_neg, neg_sub]
  · exact hγ
  · simp

/-- The problem that keeps only the actions `a₁` and `a₂`. -/
def pair {A : Type*} (d : DecisionProblem Ω A) (a₁ a₂ : A) : DecisionProblem Ω Bool where
  payoff k := d.payoff (bif k then a₁ else a₂)

omit [DecidableEq Ω] in
/-- If every action has the payoffs of `a₁` or of `a₂`, then keeping only these two does not affect
the value of any experiment. -/
private lemma value_pair (d : DecisionProblem Ω A) [d.Continuous] {a₁ a₂ : A}
    (h : ∀ a, d.payoff a = d.payoff a₁ ∨ d.payoff a = d.payoff a₂) {X : Type*} [MeasurableSpace X]
    (P : Experiment Ω X) (π : FinDist Ω) : value (d.pair a₁ a₂) P π = value d P π := by
  classical
  have hh : ∀ y : Ω → ℝ, (d.pair a₁ a₂).maxScore y = d.maxScore y := fun y => by
    refine le_antisymm ((d.pair a₁ a₂).maxScore_le fun a => d.score_le_maxScore y _)
      (d.maxScore_le fun a => ?_)
    rcases h a with h | h
    · rw [score, h]; exact (d.pair a₁ a₂).score_le_maxScore y true
    · rw [score, h]; exact (d.pair a₁ a₂).score_le_maxScore y false
  simp only [value_eq_integral _ P.hasDensity_likelihood, hh]

/-- A problem with a binary loss can be reduced to two actions without affecting value. -/
theorem HasBinaryLoss.exists_pair {d : DecisionProblem Ω A} [d.Continuous]
    {S : Finset Ω} {c : Ω → ℝ} (hd : d.HasBinaryLoss S c) (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    (hc : ∀ i, 0 < c i) :
    ∃ a₁ a₂ : A, ∀ {X : Type*} [MeasurableSpace X] (P : Experiment Ω X) (π : FinDist Ω),
      value (d.pair a₁ a₂) P π = value d P π := by
  have hm := minOfForms_binary (L := fun y => d.loss y.1) (fun y => hd y.1 fun i => (y.2 i).le)
    hS hS' hc
  have hdot : ∀ (y : Ω → ℝ) (a : A), d.regret a ⬝ᵥ y = ∑ i, y i * d.regret a i :=
    fun y a => dotProduct_comm _ _
  have hex := hm.exists_eq_form (C := d.regret) (fun y a => by rw [hdot]; exact d.loss_le _ _)
    fun y => by
      obtain ⟨a, ha⟩ := d.exists_loss_eq y.1
      exact ⟨a, by rw [hdot]; exact ha⟩
  obtain ⟨a₁, ha₁⟩ := hex true
  obtain ⟨a₂, ha₂⟩ := hex false
  refine ⟨a₁, a₂, fun {X} _ P π => ?_⟩
  have hh : ∀ y : Ω → ℝ, (∀ i, 0 ≤ y i) → (d.pair a₁ a₂).maxScore y = d.maxScore y := by
    intro y hy
    refine le_antisymm ((d.pair a₁ a₂).maxScore_le fun a => d.score_le_maxScore y _) ?_
    have hs : ∀ a, d.score y a = ∑ i, y i * d.bestPayoff i - d.regret a ⬝ᵥ y := fun a => by
      rw [hdot, sum_mul_regret]; ring
    rw [d.maxScore_eq_sub_loss, hd y hy, ← binaryForm_true S c y, ← binaryForm_false S c y, ← ha₁,
      ← ha₂]
    rcases min_choice (d.regret a₁ ⬝ᵥ y) (d.regret a₂ ⬝ᵥ y) with h | h
    · rw [h, ← hs]; exact (d.pair a₁ a₂).score_le_maxScore y (true : Bool)
    · rw [h, ← hs]; exact (d.pair a₁ a₂).score_le_maxScore y (false : Bool)
  rw [value_eq_integral _ P.hasDensity_likelihood, value_eq_integral _ P.hasDensity_likelihood]
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x =>
    hh _ fun i => mul_nonneg (π.2.1 i) (P.hasDensity_likelihood.nonneg x i))

end DecisionProblem

open DecisionProblem

variable [DecidableEq Ω] [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace A]
  [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B]

omit [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] in
/-- If no problem in the finite set `𝒟` has the binary loss with this division, for any stakes, then
sums of rescaled losses do not approximate it. -/
private theorem not_approximable_binary {𝒟 : Set (CompactDecisionProblem Ω)} (h𝒟 : 𝒟.Finite)
    {g : DecisionProblem Ω B} {S : Finset Ω} {c : Ω → ℝ} (hg : g.HasBinaryLoss S c)
    (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) (hc : ∀ i, 0 < c i)
    (hne : ¬ ∃ d ∈ 𝒟, ∃ c' : Ω → ℝ, (∀ i, 0 < c' i) ∧ d.problem.HasBinaryLoss S c') :
    ¬ Approximable 𝒟 (Set.Ici 0) g.loss := by
  intro happ
  have : Nonempty Ω := ⟨hS.choose⟩
  have h1 : 0 < g.loss fun _ => 1 := by
    rw [hg _ fun _ => zero_le_one]
    simp only [mul_one]
    exact lt_min (Finset.sum_pos (fun i _ => hc i) hS) (Finset.sum_pos (fun i _ => hc i) hS')
  set N := g.loss fun _ => 1 with hN
  -- normalize the stakes
  have hc' : ∀ i, 0 < c i / N := fun i => div_pos (hc i) h1
  have hL : ∀ y : PosWeights Ω, g.loss y.1 / N
      = min (∑ i ∈ S, c i / N * y.1 i) (∑ i ∈ Sᶜ, c i / N * y.1 i) := fun y => by
    rw [hg y.1 fun i => (y.2 i).le, ← min_div_div_right h1.le, Finset.sum_div, Finset.sum_div]
    simp only [div_mul_eq_mul_div]
  have hm := minOfForms_binary hL hS hS' hc'
  have hext := hm.mem_extremePoints (div_self h1.ne') (rigid_binaryForm hS hS' hc')
  have hmem := mem_closure_convexHull_of_approximable happ h1
  refine notMem_closure_convexHull h𝒟 hm hext (r := 0) (by simp) (fun i => ?_) (fun d hd => ?_)
    (closure_mono (convexHull_mono ?_) hmem)
  · exact hm.dep (k := decide (i ∈ S)) (by simpa [binaryForm] using hc' i)
  · rintro ⟨s, hs⟩
    refine hne ⟨d, hd, fun i => c i / N / s.1 i, fun i => div_pos (hc' i) (s.2 i), fun y hy => ?_⟩
    refine eq_of_eq_on_pos (f := d.problem.loss) (g := fun y => min (∑ i ∈ S, c i / N / s.1 i * y i)
      (∑ i ∈ Sᶜ, c i / N / s.1 i * y i)) d.problem.continuous_loss (by fun_prop) (fun y hy => ?_) hy
    have h2 := hs ⟨fun i => y i / s.1 i, fun i => div_pos (hy i) (s.2 i)⟩
    have h3 : (fun i => s.1 i * (y i / s.1 i)) = y :=
      funext fun i => mul_div_cancel₀ _ (s.2 i).ne'
    rw [hL, h3] at h2
    rw [← h2]
    simp only [mul_div_assoc', div_mul_eq_mul_div]
  · rw [rescaledClass_union]; exact Set.subset_union_left

/-- **The last claim in Theorem 2, for part (i).** If no problem in the finite collection `𝒟` has
the binary loss with this division, then the implication fails for some finite experiments. -/
theorem exists_finite_reversal_binary {𝒟 : Set (CompactDecisionProblem Ω)} (h𝒟 : 𝒟.Finite)
    {g : DecisionProblem Ω B} [g.Continuous] (hB : ENat.card B ≤ 2) (hU : g.UniqueOptimal)
    {S : Finset Ω} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    (hcell : ∀ i j, g.SameCell i j ↔ (i ∈ S ↔ j ∈ S))
    (hne : ¬ ∃ d ∈ 𝒟, ∃ c : Ω → ℝ, (∀ i, 0 < c i) ∧ d.problem.HasBinaryLoss S c) :
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)),
      (∀ d ∈ 𝒟, P ⪰[d.problem] Q) ∧ ¬ P ⪰[g] Q := by
  have : Nonempty Ω := ⟨hS.choose⟩
  obtain ⟨c, hc, hgc⟩ := exists_hasBinaryLoss hB hU hS hS' hcell
  exact exists_finite_reversal (not_approximable_binary h𝒟 hgc hS hS' hc hne)

/-- The ranking in a problem with a binary loss implies the ranking in every problem with a binary
loss for the same division, allowing zero stakes in the second problem. -/
theorem RankGE.of_hasBinaryLoss {d : DecisionProblem Ω A} [d.Continuous]
    {g : DecisionProblem Ω B}
    [g.Continuous] {S : Finset Ω} {c c' : Ω → ℝ} (hd : d.HasBinaryLoss S c)
    (hg : g.HasBinaryLoss S c') (hc : ∀ i, 0 < c i) (hc' : ∀ i, 0 ≤ c' i) {P : Experiment Ω X}
    {Q : Experiment Ω Y} (h : P ⪰[d] Q) : P ⪰[g] Q := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · intro π; exact absurd π.2.2 (by simp)
  intro π _
  let y : Ω → ℝ := fun i => c' i / c i * π i
  have hy : ∀ i, 0 ≤ y i := fun i => mul_nonneg (div_nonneg (hc' i) (hc i).le) (π.2.1 i)
  have he : ∀ b : FinDist Ω, d.loss (fun i => y i * b i) = g.loss (fun i => π i * b i) := by
    intro b
    rw [hd (fun i => y i * b i) fun i => mul_nonneg (hy i) (b.2.1 i),
      hg (fun i => π i * b i) fun i => mul_nonneg (π.2.1 i) (b.2.1 i)]
    have hh : ∀ i, c i * (y i * b i) = c' i * (π i * b i) := fun i => by
      change c i * (c' i / c i * π i * b i) = _
      rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (hc i).ne', mul_assoc]
    simp only [hh]
  have hle := h.integral_loss_le_of_nonneg (y := y) hy
  simp only [he] at hle
  rw [value_eq_sub_loss_signalDist, value_eq_sub_loss_signalDist]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) _

omit [DecidableEq Ω] in
/-- A ranking in all decisions between two actions called `true` and `false` is a ranking in all
problems with at most two actions. -/
theorem RankGE.of_forall_bool {P : Experiment Ω X} {Q : Experiment Ω Y}
    (h : ∀ g : DecisionProblem Ω Bool, P ⪰[g] Q) {d : DecisionProblem Ω A} [d.Continuous]
    (hA : ENat.card A ≤ 2) : P ⪰[d] Q := by
  classical
  obtain ⟨a₁, a₂, ha⟩ := ENat.exists_forall_eq_or_eq hA
  have h1 : ∀ a, d.payoff a = d.payoff a₁ ∨ d.payoff a = d.payoff a₂ := fun a =>
    (ha a).imp (congrArg _) (congrArg _)
  intro π hπ
  rw [← d.value_pair h1, ← d.value_pair h1]
  exact h _ π hπ

/-- **Theorem 2(i).** Let `𝒟` be a finite collection of decision problems, and let `g` be a binary
decision with a unique optimal action for each known state that divides the states into the nonempty
sets `S` and `Sᶜ`. The ranking in `𝒟` implies the ranking in `g` if and only if some problem in `𝒟`
has the binary loss (8) for this division and some positive stakes. -/
theorem rankGE_imp_binary_iff {𝒟 : Set (CompactDecisionProblem Ω)} (h𝒟 : 𝒟.Finite)
    {g : DecisionProblem Ω B} [g.Continuous] (hB : ENat.card B ≤ 2) (hU : g.UniqueOptimal)
    {S : Finset Ω} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    (hcell : ∀ i j, g.SameCell i j ↔ (i ∈ S ↔ j ∈ S)) :
    (∀ (X Y : Type w) [MeasurableSpace X] [MeasurableSpace Y] (P : Experiment Ω X)
      (Q : Experiment Ω Y), (∀ d ∈ 𝒟, P ⪰[d.problem] Q) → P ⪰[g] Q) ↔
      ∃ d ∈ 𝒟, ∃ c : Ω → ℝ, (∀ i, 0 < c i) ∧ d.problem.HasBinaryLoss S c := by
  constructor
  · intro h
    have : Nonempty Ω := ⟨hS.choose⟩
    by_contra hne
    obtain ⟨c, hc, hgc⟩ := exists_hasBinaryLoss hB hU hS hS' hcell
    exact not_approximable_binary h𝒟 hgc hS hS' hc hne
      ((rankGE_imp_iff_approximable.{u, w} 𝒟 g).1 h)
  · rintro ⟨d, hd, c, hc, hdc⟩ X Y _ _ P Q h
    obtain ⟨c', hc', hgc⟩ := exists_hasBinaryLoss hB hU hS hS' hcell
    exact (h d hd).of_hasBinaryLoss hdc hgc hc fun i => (hc' i).le

/-- **Theorem 2(i)** for standard Borel signal spaces. -/
theorem rankGE_imp_binary_iff_standardBorel {𝒟 : Set (CompactDecisionProblem Ω)} (h𝒟 : 𝒟.Finite)
    {g : DecisionProblem Ω B} [g.Continuous] (hB : ENat.card B ≤ 2) (hU : g.UniqueOptimal)
    {S : Finset Ω} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    (hcell : ∀ i j, g.SameCell i j ↔ (i ∈ S ↔ j ∈ S)) :
    (∀ (X Y : Type w) [MeasurableSpace X] [MeasurableSpace Y]
      [StandardBorelSpace X] [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
      (∀ d ∈ 𝒟, P ⪰[d.problem] Q) → P ⪰[g] Q) ↔
      ∃ d ∈ 𝒟, ∃ c : Ω → ℝ, (∀ i, 0 < c i) ∧ d.problem.HasBinaryLoss S c := by
  have : Nonempty Ω := ⟨hS.choose⟩
  rw [rankGE_imp_iff_approximable_standardBorel.{u, w},
    ← rankGE_imp_iff_approximable.{u, w}]
  exact rankGE_imp_binary_iff.{u, w} h𝒟 hB hU hS hS' hcell

omit [DecidableEq Ω] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] in
/-- The loss in a binary decision is the minimum of two linear forms. -/
lemma DecisionProblem.exists_loss_eq_min {d : DecisionProblem Ω A} [d.Continuous]
    (hA : ENat.card A ≤ 2) :
    ∃ r₁ r₂ : Ω → ℝ, ∀ y : Ω → ℝ, d.loss y = min (∑ i, y i * r₁ i) (∑ i, y i * r₂ i) := by
  classical
  obtain ⟨a₁, a₂, ha⟩ := ENat.exists_forall_eq_or_eq hA
  refine ⟨d.regret a₁, d.regret a₂, fun y =>
    le_antisymm (le_min (d.loss_le y a₁) (d.loss_le y a₂)) ?_⟩
  obtain ⟨a, h⟩ := d.exists_loss_eq y
  rw [h]
  rcases ha a with rfl | rfl
  exacts [min_le_left _ _, min_le_right _ _]

end MathEconLib.Information
