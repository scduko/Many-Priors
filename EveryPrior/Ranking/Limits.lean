/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Ranking.Extreme
public import EveryPrior.ForMathlib.ENatCard
public import EveryPrior.Ranking.Cone

/-!
# Limits of rescaled losses

## Main definitions

* `rescaledClass 𝒟`: the set `ℰ` of rescaled losses of problems in `𝒟`, normalized to equal one at
  `(1, …, 1)`.
* `smallProblems Ω r`: the decision problems with at most `r` actions.

## Main statements

* `mem_closure_convexHull_of_close`: a function that is approximated by sums of rescaled losses is
  in the closed convex hull of `ℰ`.
* `notMem_closure_convexHull`: an extreme loss with more than `r` linear pieces, which is not a
  rescaled loss of a problem in the finite set `𝒟`, is not a limit of sums of rescaled losses of
  problems that are in `𝒟` or have at most `r` actions.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Theorem 2 and Appendix B.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MathEconLib.Information

universe u v

variable {Ω : Type u} [Fintype Ω]

/-- The set `ℰ` of rescaled losses of problems in `𝒟` that equal one at `(1, …, 1)`. -/
def rescaledClass (𝒟 : Set (CompactDecisionProblem Ω)) : Set (PosWeights Ω → ℝ) :=
  {f | ∃ d ∈ 𝒟, ∃ s : PosWeights Ω, f = (fun y => d.problem.loss fun i => s.1 i * y.1 i)
    ∧ f PosWeights.one = 1}

/-- The decision problems with at most `r` actions. -/
def smallProblems (Ω : Type u) (r : ℕ) : Set (CompactDecisionProblem.{u, v} Ω) :=
  {g | ENat.card g.Action ≤ r}

/-- Rescaled losses of a union of two collections. -/
lemma rescaledClass_union (𝒟 𝒟' : Set (CompactDecisionProblem Ω)) :
    rescaledClass (𝒟 ∪ 𝒟') = rescaledClass 𝒟 ∪ rescaledClass 𝒟' := by
  ext f
  constructor
  · rintro ⟨d, hd | hd, h⟩
    exacts [.inl ⟨d, hd, h⟩, .inr ⟨d, hd, h⟩]
  · rintro (⟨d, hd, h⟩ | ⟨d, hd, h⟩)
    exacts [⟨d, .inl hd, h⟩, ⟨d, .inr hd, h⟩]

private lemma rescaledClass_eq_biUnion (𝒟 : Set (CompactDecisionProblem Ω)) :
    rescaledClass 𝒟 = ⋃ d ∈ 𝒟, rescaledClass {d} := by
  ext f
  simp only [rescaledClass, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    exists_eq_left, exists_prop]

private lemma rescaledClass_subset (𝒟 : Set (CompactDecisionProblem Ω)) :
    rescaledClass 𝒟 ⊆ normalized Ω := by
  rintro _ ⟨d, -, s, rfl, h1⟩
  refine ⟨fun y => d.problem.loss_nonneg fun i => (mul_pos (s.2 i) (y.2 i)).le, fun y y' z hz => ?_,
    fun t ht y z hz => ?_, h1⟩
  · refine (d.problem.loss_add_le _ _).trans_eq (congrArg d.problem.loss ?_)
    ext i; simp only [Pi.add_apply, hz]; ring
  · change d.problem.loss (fun i => s.1 i * z.1 i) = t * d.problem.loss fun i => s.1 i * y.1 i
    rw [← d.problem.loss_smul ht.le]
    refine congrArg d.problem.loss (funext fun i => ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul]; ring

/-- Normalized sums of rescaled losses with nonnegative weights are convex combinations. -/
private lemma RescaledSum.div_mem_convexHull {𝒟 : Set (CompactDecisionProblem Ω)} {ψ : (Ω → ℝ) → ℝ}
    (hψ : RescaledSum 𝒟 (Set.Ici 0) ψ) (h1 : 0 < ψ fun _ => 1) :
    (fun y : PosWeights Ω => ψ y.1 / ψ fun _ => 1) ∈ convexHull ℝ (rescaledClass 𝒟) := by
  classical
  obtain ⟨K, _, c, d, s, hc, hd, hs, h⟩ := hψ
  -- the values of the terms at `(1, …, 1)`
  set N : K → ℝ := fun k => (d k).problem.loss (s k) with hN
  have hN0 : ∀ k, 0 ≤ N k := fun k => (d k).problem.loss_nonneg fun i => (hs k i).le
  have hψ1 : ψ (fun _ => 1) = ∑ k, c k * N k := by
    rw [h]; simp only [mul_one, hN]
  -- a term that is zero at `(1, …, 1)` is zero everywhere
  have hzero : ∀ k, N k = 0 → ∀ y : PosWeights Ω, (d k).problem.loss (fun i => s k i * y.1 i)
      = 0 := by
    intro k hk y
    refine le_antisymm ?_ ((d k).problem.loss_nonneg fun i => (mul_pos (hs k i) (y.2 i)).le)
    set t := ∑ i, y.1 i with ht
    have ht0 : 0 ≤ t := Finset.sum_nonneg fun i _ => (y.2 i).le
    calc (d k).problem.loss (fun i => s k i * y.1 i) ≤ (d k).problem.loss (t • s k) := by
          refine (d k).problem.loss_mono fun i => ?_
          rw [Pi.smul_apply, smul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ => (y.2 j).le) (Finset.mem_univ i)) (hs k i).le
      _ = 0 := by
        rw [(d k).problem.loss_smul ht0, show (d k).problem.loss (s k) = 0 from hk, mul_zero]
  let F := Finset.univ.filter fun k => N k ≠ 0
  have hFpos : ∀ k ∈ F, 0 < N k := fun k hk =>
    (hN0 k).lt_of_ne (Ne.symm (Finset.mem_filter.1 hk).2)
  let e : K → PosWeights Ω → ℝ := fun k y => (d k).problem.loss fun i => (s k i / N k) * y.1 i
  have he : ∀ k ∈ F, ∀ y, e k y = (d k).problem.loss (fun i => s k i * y.1 i) / N k :=
      fun k hk y => by
    rw [div_eq_inv_mul, ← (d k).problem.loss_smul (inv_nonneg.2 (hN0 k))]
    refine congrArg (d k).problem.loss (funext fun i => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hmem : ∀ k ∈ F, e k ∈ rescaledClass 𝒟 := fun k hk => by
    refine ⟨d k, hd k, ⟨fun i => s k i / N k, fun i => div_pos (hs k i) (hFpos k hk)⟩, rfl, ?_⟩
    rw [he k hk]
    simp only [PosWeights.one, mul_one]
    exact div_self (hFpos k hk).ne'
  have hrep : (fun y : PosWeights Ω => ψ y.1 / ψ fun _ => 1)
      = ∑ k ∈ F, (c k * N k / ψ fun _ => 1) • e k := by
    ext y
    rw [Finset.sum_apply, h y.1, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : N k = 0
    · simp [hk, hzero k hk y]
    · rw [ite_eq_left hk, Pi.smul_apply, smul_eq_mul, he k (by simp [F, hk])]
      field_simp
  rw [hrep]
  refine (convex_convexHull ℝ _).sum_mem (fun k _ => ?_) ?_ fun k hk =>
    subset_convexHull ℝ _ (hmem k hk)
  · exact div_nonneg (mul_nonneg (hc k) (hN0 k)) h1.le
  · rw [← Finset.sum_div, div_eq_one_iff_eq h1.ne', hψ1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : N k = 0 <;> simp [hk]

/-- Closures for pointwise convergence. -/
private lemma mem_closure_pi_iff {ι : Type*} {A : Set (ι → ℝ)} {x : ι → ℝ} :
    x ∈ closure A ↔ ∀ T : Finset ι, ∀ ε > 0, ∃ a ∈ A, ∀ i ∈ T, |a i - x i| < ε := by
  constructor
  · intro hx T ε hε
    have hU : (T : Set ι).pi (fun i => Metric.ball (x i) ε) ∈ 𝓝 x :=
      set_pi_mem_nhds T.finite_toSet fun i _ => Metric.ball_mem_nhds _ hε
    obtain ⟨a, haU, haA⟩ := mem_closure_iff_nhds.1 hx _ hU
    exact ⟨a, haA, fun i hi => by simpa [Real.dist_eq] using haU i hi⟩
  · intro h
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨T, t, ht, hsub⟩ := hU
    choose ε hε hball using fun i => Metric.mem_nhds_iff.1 (ht i)
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, ∀ i ∈ T, δ ≤ ε i := by
      rcases T.eq_empty_or_nonempty with rfl | hT
      · exact ⟨1, one_pos, by simp⟩
      · obtain ⟨j, -, hj⟩ := T.exists_min_image ε hT
        exact ⟨ε j, hε j, hj⟩
    obtain ⟨a, haA, ha⟩ := h T δ hδ
    refine ⟨a, hsub fun i hi => hball i ?_, haA⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact (ha i hi).trans_le (hδε i hi)

/-- **Approximation on finite sets.** If sums of rescaled losses with nonnegative weights come
close to `L` at any finitely many points, then `L` is in the closed convex hull of `ℰ`. -/
theorem mem_closure_convexHull_of_close {𝒟 : Set (CompactDecisionProblem Ω)} {L : PosWeights Ω → ℝ}
    (hL1 : L PosWeights.one = 1)
    (h : ∀ T : Finset (PosWeights Ω), ∀ ε > 0, ∃ ψ, RescaledSum 𝒟 (Set.Ici 0) ψ ∧
      ∀ y ∈ T, |ψ y.1 - L y| < ε) : L ∈ closure (convexHull ℝ (rescaledClass 𝒟)) := by
  classical
  rw [mem_closure_pi_iff]
  intro T ε hε
  set M := ∑ y ∈ T, |L y| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun y _ => abs_nonneg _
  set δ := min (1 / 2) (ε / (2 * (1 + M))) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨ψ, hψ, hclose⟩ := h (insert PosWeights.one T) δ hδ0
  have h1 := hclose PosWeights.one (Finset.mem_insert_self _ _)
  rw [hL1] at h1
  have hψ1 : ψ (PosWeights.one : PosWeights Ω).1 = ψ fun _ => 1 := rfl
  rw [hψ1] at h1
  set a := ψ fun _ => 1 with ha
  have h2 := abs_lt.1 h1
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have ha0 : 1 / 2 ≤ a := by linarith
  refine ⟨_, hψ.div_mem_convexHull (by rw [← ha]; linarith), fun y hy => ?_⟩
  have h3 := hclose y (Finset.mem_insert_of_mem hy)
  have hLy : |L y| ≤ M := Finset.single_le_sum (f := fun y => |L y|) (fun y _ => abs_nonneg _) hy
  rw [← ha, show ψ y.1 / a - L y = ((ψ y.1 - L y) + L y * (1 - a)) / a by field_simp; ring,
    abs_div, abs_of_pos (by linarith : 0 < a), div_lt_iff₀ (by linarith)]
  calc |ψ y.1 - L y + L y * (1 - a)| ≤ |ψ y.1 - L y| + |L y| * |1 - a| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ < δ + M * δ := by
        rw [abs_sub_comm 1 a]
        exact add_lt_add_of_lt_of_le h3 (mul_le_mul hLy h1.le (abs_nonneg _) hM0)
    _ = (1 + M) * δ := by ring
    _ ≤ (1 + M) * (ε / (2 * (1 + M))) := by gcongr; exact min_le_right _ _
    _ = ε * (1 / 2) := by field_simp
    _ ≤ ε * a := by gcongr

/-! ### Limits along ultrafilters -/

private lemma exists_ultrafilter_tendsto {α β : Type*} [TopologicalSpace β] {F : α → β} {Z : Set α}
    {x : β} (hx : x ∈ closure (F '' Z)) : ∃ 𝒱 : Ultrafilter α, Z ∈ 𝒱 ∧ Tendsto F 𝒱 (𝓝 x) := by
  obtain ⟨𝒰, h𝒰, hlim⟩ := mem_closure_iff_ultrafilter.1 hx
  refine ⟨Ultrafilter.ofComapInfPrincipal h𝒰, Ultrafilter.ofComapInfPrincipal_mem h𝒰, ?_⟩
  change map F _ ≤ _
  rw [← Ultrafilter.coe_map, Ultrafilter.ofComapInfPrincipal_eq_of_map h𝒰]
  exact hlim

private lemma exists_tendsto_of_compact {α β : Type*} [TopologicalSpace β] [CompactSpace β]
    (𝒱 : Ultrafilter α) (f : α → β) : ∃ x, Tendsto f 𝒱 (𝓝 x) := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (𝒱.map f) (by simp)
  exact ⟨x, hx⟩

/-- **Rescalings of one problem.** A limit of rescaled losses of one decision problem
that depends on every coordinate is a rescaled loss of this problem. -/
private theorem exists_rescale_of_mem_closure {d : CompactDecisionProblem Ω} {L : PosWeights Ω → ℝ}
    (hL : L ∈ closure (rescaledClass {d}))
    (hdep : ∀ i, ∃ y y' : PosWeights Ω, (∀ j, j ≠ i → y'.1 j = y.1 j) ∧ L y < L y') :
    ∃ s : PosWeights Ω, ∀ y, L y = d.problem.loss fun i => s.1 i * y.1 i := by
  let F : PosWeights Ω → PosWeights Ω → ℝ := fun s y => d.problem.loss fun i => s.1 i * y.1 i
  have hsub : rescaledClass {d} ⊆ F '' Set.univ := by
    rintro _ ⟨d', rfl, s, rfl, -⟩; exact ⟨s, trivial, rfl⟩
  obtain ⟨𝒱, -, hlim⟩ := exists_ultrafilter_tendsto (closure_mono hsub hL)
  have hlim' : ∀ y, Tendsto (fun s : PosWeights Ω => d.problem.loss fun i => s.1 i * y.1 i) 𝒱
      (𝓝 (L y)) :=
    fun y => tendsto_pi_nhds.1 hlim y
  choose S hS using fun i => exists_tendsto_of_compact 𝒱 fun s : PosWeights Ω =>
    ENNReal.ofReal (s.1 i)
  -- finite limits are limits of real numbers
  have hfin : ∀ i, S i ≠ ∞ → Tendsto (fun s : PosWeights Ω => s.1 i) 𝒱 (𝓝 (S i).toReal) :=
      fun i hi => by
    refine ((ENNReal.tendsto_toReal hi).comp (hS i)).congr fun s => ?_
    exact ENNReal.toReal_ofReal (s.2 i).le
  have hinf : ∀ i, S i = ∞ → Tendsto (fun s : PosWeights Ω => s.1 i) 𝒱 atTop := fun i hi => by
    have := hS i
    rw [hi] at this
    exact ENNReal.tendsto_ofReal_nhds_top.1 this
  -- no limit is zero or infinite
  have hgood : ∀ i, S i ≠ 0 ∧ S i ≠ ∞ := by
    classical
    intro i
    by_contra hbad
    have hbad : S i = 0 ∨ S i = ∞ := by tauto
    obtain ⟨y, y', hyy', hlt⟩ := hdep i
    choose a ha using fun s : PosWeights Ω => d.problem.exists_loss_eq fun j => s.1 j * y.1 j
    obtain ⟨a₀, ha₀⟩ := exists_tendsto_of_compact 𝒱 a
    have hreg : ∀ j, Tendsto (fun s => d.problem.regret (a s) j) 𝒱
      (𝓝 (d.problem.regret a₀ j)) := fun j =>
      ((d.problem.continuous_regret j).tendsto a₀).comp ha₀
    have hterm : ∀ (s : PosWeights Ω) (j : Ω), s.1 j * y.1 j * d.problem.regret (a s) j
        ≤ d.problem.loss fun j => s.1 j * y.1 j := fun s j => by
      rw [ha s]
      exact Finset.single_le_sum (f := fun j => s.1 j * y.1 j * d.problem.regret (a s) j)
        (fun j _ => mul_nonneg (mul_pos (s.2 j) (y.2 j)).le (d.problem.regret_nonneg _ j))
        (Finset.mem_univ j)
    -- the limiting action has no regret in states with an infinite weight
    have hzero : ∀ j, S j = ∞ → d.problem.regret a₀ j = 0 := by
      intro j hj
      have h1 : Tendsto (fun s : PosWeights Ω => (d.problem.loss fun j => s.1 j * y.1 j)
        / (s.1 j * y.1 j))
          𝒱 (𝓝 0) := (hlim' y).div_atTop ((hinf j hj).atTop_mul_const (y.2 j))
      refine le_antisymm (le_of_tendsto_of_tendsto' (hreg j) h1 fun s => ?_)
        (d.problem.regret_nonneg _ j)
      rw [le_div_iff₀ (mul_pos (s.2 j) (y.2 j)), mul_comm]
      exact hterm s j
    let J := Finset.univ.filter fun j => S j ≠ ∞
    have h1 : ∀ z : PosWeights Ω, L z ≤ ∑ j ∈ J, (S j).toReal * z.1 j * d.problem.regret a₀ j := by
      intro z
      refine le_of_tendsto_of_tendsto' (hlim' z) (tendsto_finsetSum J fun j hj =>
        ((hfin j (Finset.mem_filter.1 hj).2).mul_const (z.1 j)).mul_const _) fun s => ?_
      refine (d.problem.loss_le _ a₀).trans_eq ?_
      refine (Finset.sum_subset (Finset.subset_univ J) fun j _ hj => ?_).symm
      have : S j = ∞ := by simpa [J] using hj
      rw [hzero j this, mul_zero]
    have h2 : ∑ j ∈ J, (S j).toReal * y.1 j * d.problem.regret a₀ j ≤ L y := by
      refine le_of_tendsto_of_tendsto' (tendsto_finsetSum J fun j hj =>
        ((hfin j (Finset.mem_filter.1 hj).2).mul_const (y.1 j)).mul (hreg j)) (hlim' y) fun s => ?_
      rw [ha s]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun j _ _ =>
        mul_nonneg (mul_pos (s.2 j) (y.2 j)).le (d.problem.regret_nonneg _ j)
    have h3 : ∑ j ∈ J, (S j).toReal * y'.1 j * d.problem.regret a₀ j
        = ∑ j ∈ J, (S j).toReal * y.1 j * d.problem.regret a₀ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hji : j = i
      · subst hji
        have : S j = 0 := hbad.resolve_right (Finset.mem_filter.1 hj).2
        simp [this]
      · rw [hyy' j hji]
    linarith [h1 y']
  refine ⟨⟨fun i => (S i).toReal, fun i => ENNReal.toReal_pos (hgood i).1 (hgood i).2⟩,
    fun y => ?_⟩
  refine tendsto_nhds_unique (hlim' y) ?_
  refine (d.problem.continuous_loss.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
  exact (hfin i (hgood i).2).mul_const _

/-- **A bounded number of actions.** A limit of losses of problems with at
most `r` actions has at most `r` linear pieces. -/
private theorem card_le_of_mem_closure_small {κ : Type*} [Finite κ] {L : PosWeights Ω → ℝ}
    {lam : κ → Ω → ℝ} {p : κ → PosWeights Ω} (h : MinOfForms L lam p) {r : ℕ}
    (hL : L ∈ closure (rescaledClass (smallProblems Ω r))) : Nat.card κ ≤ r := by
  classical
  let Z : Set ((Fin r → Ω → ℝ) × (PosWeights Ω → Fin r)) := {q | (∀ j i, 0 ≤ q.1 j i) ∧
    ∀ y j, q.1 (q.2 y) ⬝ᵥ y.1 ≤ q.1 j ⬝ᵥ y.1}
  let F : (Fin r → Ω → ℝ) × (PosWeights Ω → Fin r) → PosWeights Ω → ℝ := fun q y =>
    q.1 (q.2 y) ⬝ᵥ y.1
  have hsub : rescaledClass (smallProblems Ω r) ⊆ F '' Z := by
    rintro _ ⟨g, hg, s, rfl, -⟩
    obtain ⟨hfin, hcard⟩ := ENat.card_le_coe_iff.1 hg
    have := Fintype.ofFinite g.Action
    have hr : Nat.card g.Action ≤ Nat.card (Fin r) := by simpa using hcard
    obtain ⟨e, he⟩ : ∃ e : Fin r → g.Action, Function.Surjective e := by
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
        (α := g.Action) (β := Fin r) (by simpa using hcard)
      exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩
    choose a ha using fun y : PosWeights Ω => g.problem.exists_loss_eq fun i => s.1 i * y.1 i
    choose j hj using fun y => he (a y)
    have hdot : ∀ (k : Fin r) (y : PosWeights Ω), (fun i => s.1 i * g.problem.regret (e k) i) ⬝ᵥ y.1
        = ∑ i, s.1 i * y.1 i * g.problem.regret (e k) i := fun k y =>
      Finset.sum_congr rfl fun i _ => by ring
    refine ⟨(fun k i => s.1 i * g.problem.regret (e k) i, j), ⟨fun k i =>
      mul_nonneg (s.2 i).le (g.problem.regret_nonneg _ i), fun y k => ?_⟩, funext fun y => ?_⟩
    · change (fun i => s.1 i * g.problem.regret (e (j y)) i) ⬝ᵥ y.1 ≤ (fun i => _) ⬝ᵥ y.1
      rw [hdot, hdot, hj, ← ha]
      exact g.problem.loss_le _ _
    · change (fun i => s.1 i * g.problem.regret (e (j y)) i) ⬝ᵥ y.1 = _
      rw [hdot, hj, ← ha]
  obtain ⟨𝒱, hZ, hlim⟩ := exists_ultrafilter_tendsto (closure_mono hsub hL)
  have hlim' : ∀ y, Tendsto (fun q => F q y) 𝒱 (𝓝 (L y)) := fun y => tendsto_pi_nhds.1 hlim y
  choose S hS using fun (j : Fin r) (i : Ω) => exists_tendsto_of_compact 𝒱
    fun q : (Fin r → Ω → ℝ) × (PosWeights Ω → Fin r) => ENNReal.ofReal (q.1 j i)
  have hfin : ∀ j i, S j i ≠ ∞ →
      Tendsto (fun q : (Fin r → Ω → ℝ) × (PosWeights Ω → Fin r) => q.1 j i)
      𝒱 (𝓝 (S j i).toReal) := fun j i hi => by
    refine ((ENNReal.tendsto_toReal hi).comp (hS j i)).congr' ?_
    filter_upwards [hZ] with q hq using ENNReal.toReal_ofReal (hq.1 j i)
  -- the forms whose coefficients all have finite limits
  let J : Type := {j : Fin r // ∀ i, S j i ≠ ∞}
  let C : J → Ω → ℝ := fun j i => (S j.1 i).toReal
  have hdotlim : ∀ (j : J) (y : PosWeights Ω),
      Tendsto (fun q : (Fin r → Ω → ℝ) × (PosWeights Ω → Fin r) => q.1 j.1 ⬝ᵥ y.1) 𝒱
        (𝓝 (C j ⬝ᵥ y.1)) := fun j y =>
    tendsto_finsetSum _ fun i _ => (hfin j.1 i (j.2 i)).mul_const _
  have hle : ∀ y (j : J), L y ≤ C j ⬝ᵥ y.1 := fun y j => by
    refine le_of_tendsto_of_tendsto (hlim' y) (hdotlim j y) ?_
    filter_upwards [hZ] with q hq using hq.2 y _
  have hex : ∀ y, ∃ j : J, L y = C j ⬝ᵥ y.1 := by
    intro y
    obtain ⟨j, hj⟩ : ∃ j : Fin r,
        ∀ᶠ q : (Fin r → Ω → ℝ) × (PosWeights Ω → Fin r) in 𝒱, q.2 y = j := by
      have : ∀ᶠ q : (Fin r → Ω → ℝ) × (PosWeights Ω → Fin r) in 𝒱, ∃ j, q.2 y = j :=
        Eventually.of_forall fun q => ⟨_, rfl⟩
      exact Ultrafilter.eventually_exists_iff.1 this
    have hj' : Tendsto (fun q : (Fin r → Ω → ℝ) × (PosWeights Ω → Fin r) => q.1 j ⬝ᵥ y.1) 𝒱
        (𝓝 (L y)) := (hlim' y).congr' (by filter_upwards [hj] with q hq; simp only [F, hq])
    have hjJ : ∀ i, S j i ≠ ∞ := by
      intro i hi
      have h1 : Tendsto (fun q : (Fin r → Ω → ℝ) × (PosWeights Ω → Fin r) => q.1 j i) 𝒱 atTop := by
        have := hS j i
        rw [hi] at this
        exact ENNReal.tendsto_ofReal_nhds_top.1 this
      have h2 := h1.atTop_mul_const (y.2 i)
      refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ ?_ h2) (L y) hj'
      filter_upwards [hZ] with q hq
      exact Finset.single_le_sum (f := fun i => q.1 j i * y.1 i)
        (fun i _ => mul_nonneg (hq.1 j i) (y.2 i).le) (Finset.mem_univ i)
    exact ⟨⟨j, hjJ⟩, tendsto_nhds_unique hj' (hdotlim ⟨j, hjJ⟩ y)⟩
  choose e he using h.exists_eq_form hle hex
  have hinj : Function.Injective e := fun k k' hkk' => h.injective (by rw [← he k, ← he k', hkk'])
  have : Finite J := Subtype.finite
  calc Nat.card κ ≤ Nat.card J := Nat.card_le_card_of_injective e hinj
    _ ≤ Nat.card (Fin r) := Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = r := by simp

/-- **Excluding the target loss.** An extreme loss with more than `r` pieces that depends on every
coordinate, and that is not a rescaled loss of any problem in the finite set `𝒟`, is not in the
closed convex hull of the rescaled losses of problems in `𝒟` and of problems with at most `r`
actions. -/
theorem notMem_closure_convexHull {𝒟 : Set (CompactDecisionProblem Ω)} (h𝒟 : 𝒟.Finite) {κ : Type*}
    [Finite κ] {L : PosWeights Ω → ℝ} {lam : κ → Ω → ℝ} {p : κ → PosWeights Ω}
    (h : MinOfForms L lam p) (hext : L ∈ (normalized Ω).extremePoints ℝ) {r : ℕ}
    (hr : r < Nat.card κ) (hdep : ∀ i, ∃ y y' : PosWeights Ω, (∀ j, j ≠ i → y'.1 j = y.1 j) ∧
      L y < L y')
    (hne : ∀ d ∈ 𝒟, ¬ ∃ s : PosWeights Ω, ∀ y, L y = d.problem.loss fun i => s.1 i * y.1 i) :
    L ∉ closure (convexHull ℝ (rescaledClass (𝒟 ∪ smallProblems Ω r))) := by
  intro hmem
  have h1 := mem_closure_of_mem_extremePoints_of_mem_closure_convexHull isCompact_normalized
    convex_normalized (rescaledClass_subset _) hext hmem
  rw [rescaledClass_union, closure_union, rescaledClass_eq_biUnion, h𝒟.closure_biUnion] at h1
  rcases h1 with h1 | h1
  · obtain ⟨d, hd, h2⟩ := Set.mem_iUnion₂.1 h1
    exact hne d hd (exists_rescale_of_mem_closure h2 hdep)
  · exact absurd (card_le_of_mem_closure_small h h1) (not_le.2 hr)

end MathEconLib.Information
