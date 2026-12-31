/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Algebra.BigOperators.Field

/-!
# A minimax theorem for families of functions

A one-sided form of Fan's minimax theorem for functions that are affine-like in the point. In
contrast to Mathlib's `Sion.exists_isSaddlePointOn`, it needs no linear structure on the compact
space, and the convex set of functions need not be compact.

## Main statements

* `exists_forall_pos_of_forall_exists_pos`: let `Y` be a convex set of continuous functions on a
  compact space. If at every point some function in `Y` is positive, then some function in `Y` is
  positive at every point.

## References

* Ky Fan (1953), *Minimax Theorems*, Proceedings of the National Academy of Sciences **39**(1),
  42–47. [DOI: 10.1073/pnas.39.1.42](https://doi.org/10.1073/pnas.39.1.42).
-/

@[expose] public section

open Set Topology

/-- Let `Y` be a convex set of continuous functions on a compact space `X` in which any two points
have mixtures with respect to `Y`. If for every point of `X` some function in `Y` is positive,
then some function in `Y` is positive everywhere. -/
theorem exists_forall_pos_of_forall_exists_pos {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {Y : Set (X → ℝ)} (hY : Convex ℝ Y) (hcont : ∀ y ∈ Y, Continuous y)
    (hmix : ∀ x₁ x₂ : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ x, ∀ y ∈ Y, y x = (1 - t) * y x₁ + t * y x₂)
    (h : ∀ x, ∃ y ∈ Y, 0 < y x) : ∃ y ∈ Y, ∀ x, 0 < y x := by
  classical
  choose y hyY hy using h
  obtain ⟨F, hF⟩ := isCompact_univ.elim_nhds_subcover (fun x => {z | 0 < y x z}) fun x _ =>
    (isOpen_lt continuous_const (hcont _ (hyY x))).mem_nhds (hy x)
  have hF := hF.2
  -- the image of `X` under finitely many of the functions
  let Φ : X → F → ℝ := fun z x => y x z
  have hΦc : Continuous Φ := continuous_pi fun x => hcont _ (hyY x)
  have hcomp : IsCompact (range Φ) := isCompact_range hΦc
  have hconv : Convex ℝ (range Φ) := by
    rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ s t hs ht hst
    obtain ⟨x, hx⟩ := hmix x₁ x₂ t ht (by linarith)
    refine ⟨x, funext fun z => ?_⟩
    change y z x = s * y z x₁ + t * y z x₂
    rw [hx _ (hyY z), ← hst]; ring
  let N : Set (F → ℝ) := {v | ∀ x, v x ≤ 0}
  have hNconv : Convex ℝ N := by
    intro v hv w hw s t hs ht _ x
    have := mul_nonpos_of_nonneg_of_nonpos hs (hv x)
    have := mul_nonpos_of_nonneg_of_nonpos ht (hw x)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hNcl : IsClosed N := by
    have : N = ⋂ x, {v | v x ≤ 0} := by ext; simp [N]
    rw [this]
    exact isClosed_iInter fun x => isClosed_le (continuous_apply x) continuous_const
  have hdisj : Disjoint N (range Φ) := by
    rw [Set.disjoint_left]
    rintro _ hv ⟨z, rfl⟩
    obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 (hF (mem_univ z))
    exact absurd (hv ⟨x, hx⟩) (not_le.2 hz)
  obtain ⟨f, u, v, h1, huv, h2⟩ :=
    geometric_hahn_banach_closed_compact hNconv hNcl hconv hcomp hdisj
  have hf : ∀ w : F → ℝ, f w = ∑ x, w x * f (Pi.single x 1) := fun w => by
    conv_lhs => rw [show w = ∑ x, w x • (Pi.single x (1 : ℝ) : F → ℝ) by
      ext z; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum]
  have hu : 0 < u := by simpa using h1 0 fun x => le_rfl
  -- the coefficients are nonnegative
  have hc : ∀ x, 0 ≤ f (Pi.single x 1) := fun x => by
    by_contra! hneg
    have h3 := h1 ((u / f (Pi.single x 1)) • Pi.single x 1) fun z => by
      have : u / f (Pi.single x 1) ≤ 0 := (div_neg_of_pos_of_neg hu hneg).le
      by_cases hz : z = x
      · subst hz; simpa using this
      · simp [hz]
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at h3
    exact lt_irrefl _ h3
  have hpos : ∀ z, 0 < ∑ x : F, y x z * f (Pi.single x 1) := fun z => by
    rw [← hf (Φ z)]
    exact hu.trans (huv.trans (h2 _ ⟨z, rfl⟩))
  set c := ∑ x : F, f (Pi.single x 1) with hcdef
  have hc0 : 0 < c := by
    refine (Finset.sum_nonneg fun x _ => hc x).lt_of_ne fun h0 => ?_
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hc x).1 h0.symm
    obtain ⟨z⟩ := ‹Nonempty X›
    have := hpos z
    rw [Finset.sum_eq_zero fun x hx => by rw [h3 x hx, mul_zero]] at this
    exact lt_irrefl _ this
  refine ⟨∑ x : F, (f (Pi.single x 1) / c) • y x, ?_, fun z => ?_⟩
  · refine hY.sum_mem (fun x _ => div_nonneg (hc x) hc0.le) ?_ fun x _ => hyY x
    rw [← Finset.sum_div, div_self hc0.ne']
  · have : (∑ x : F, (f (Pi.single x 1) / c) • y x) z
        = (∑ x : F, y x z * f (Pi.single x 1)) / c := by
      rw [Finset.sum_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this]
    exact div_pos (hpos z) hc0
