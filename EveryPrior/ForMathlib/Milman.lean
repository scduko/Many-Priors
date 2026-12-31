/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Milman's partial converse of the Krein–Milman theorem

Mathlib has the Krein–Milman theorem (`closure_convexHull_extremePoints`) but not this converse.

## Main statements

* `mem_closure_of_mem_extremePoints_of_mem_closure_convexHull`: if `K` is a compact convex set in a
  Hausdorff locally convex space, `A ⊆ K`, and an extreme point `x` of `K` is in the closed convex
  hull of `A`, then `x` is in the closure of `A`.

## References

* Robert R. Phelps (2001), *Lectures on Choquet's Theorem*, 2nd ed., Section 1.
  [DOI: 10.1007/b76887](https://doi.org/10.1007/b76887).
-/

@[expose] public section

open Set Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

/-- The join of two compact sets is compact. -/
private lemma IsCompact.convexJoin' {s t : Set E} (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact (convexJoin ℝ s t) := by
  have h : convexJoin ℝ s t
      = (fun p : ℝ × E × E => (1 - p.1) • p.2.1 + p.1 • p.2.2) '' (Icc 0 1 ×ˢ s ×ˢ t) := by
    ext x
    simp only [mem_convexJoin, mem_image, mem_prod, Prod.exists, segment_eq_image]
    constructor
    · rintro ⟨a, ha, b, hb, θ, hθ, rfl⟩
      exact ⟨θ, a, b, ⟨hθ, ha, hb⟩, rfl⟩
    · rintro ⟨θ, a, b, ⟨hθ, ha, hb⟩, rfl⟩
      exact ⟨a, ha, b, hb, θ, hθ, rfl⟩
  rw [h]
  exact (isCompact_Icc.prod (hs.prod ht)).image (by fun_prop)

/-- The convex hull of a finite union of compact convex sets `C j` is compact, and it adds no
extreme points. -/
private lemma isCompact_convexHull_biUnion {ι : Type*} (F : Finset ι) {C : ι → Set E}
    (hC : ∀ j ∈ F, IsCompact (C j)) (hconv : ∀ j ∈ F, Convex ℝ (C j)) :
    IsCompact (convexHull ℝ (⋃ j ∈ F, C j)) ∧
      ∀ K : Set E, Convex ℝ K → (∀ j ∈ F, C j ⊆ K) → ∀ x ∈ K.extremePoints ℝ,
        x ∈ convexHull ℝ (⋃ j ∈ F, C j) → ∃ j ∈ F, x ∈ C j := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j hj => hC j (Finset.mem_insert_of_mem hj))
      (fun j hj => hconv j (Finset.mem_insert_of_mem hj))
    have hCa := hC a (Finset.mem_insert_self a F)
    have hva := hconv a (Finset.mem_insert_self a F)
    rw [Finset.set_biUnion_insert]
    rcases (C a).eq_empty_or_nonempty with h0 | h0
    · rw [h0, empty_union]
      refine ⟨ih1, fun K hK hsub x hx hmem => ?_⟩
      obtain ⟨j, hj, h⟩ := ih2 K hK (fun j hj => hsub j (Finset.mem_insert_of_mem hj)) x hx hmem
      exact ⟨j, Finset.mem_insert_of_mem hj, h⟩
    rcases (⋃ j ∈ F, C j).eq_empty_or_nonempty with h1 | h1
    · rw [h1, union_empty, hva.convexHull_eq]
      exact ⟨hCa, fun K _ _ x _ hmem => ⟨a, Finset.mem_insert_self a F, hmem⟩⟩
    rw [convexHull_union h0 h1, hva.convexHull_eq]
    refine ⟨hCa.convexJoin' ih1, fun K hK hsub x hx hmem => ?_⟩
    obtain ⟨p, hp, q, hq, hpq⟩ := mem_convexJoin.1 hmem
    have hqK : q ∈ K := convexHull_min
      (iUnion₂_subset fun j hj => hsub j (Finset.mem_insert_of_mem hj)) hK hq
    have hpK : p ∈ K := hsub a (Finset.mem_insert_self a F) hp
    rcases (mem_extremePoints_iff_forall_segment.1 hx).2 p hpK q hqK hpq with h | h
    · exact ⟨a, Finset.mem_insert_self a F, h ▸ hp⟩
    · obtain ⟨j, hj, h⟩ := ih2 K hK (fun j hj => hsub j (Finset.mem_insert_of_mem hj)) x hx
        (h ▸ hq)
      exact ⟨j, Finset.mem_insert_of_mem hj, h⟩

/-- **Milman's theorem.** An extreme point of a compact convex set `K` that lies in the closed
convex hull of `A ⊆ K` is in the closure of `A`. -/
theorem mem_closure_of_mem_extremePoints_of_mem_closure_convexHull [T2Space E]
    [LocallyConvexSpace ℝ E] {K A : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hA : A ⊆ K)
    {x : E} (hx : x ∈ K.extremePoints ℝ) (hmem : x ∈ closure (convexHull ℝ A)) :
    x ∈ closure A := by
  by_contra hxA
  have hcl : closure A ⊆ K := hK.isClosed.closure_subset_iff.2 hA
  have hcomp : IsCompact (closure A) := hK.of_isClosed_subset isClosed_closure hcl
  -- separate `x` from each point of the closure by a closed half-space
  have hsep : ∀ k ∈ closure A, ∃ (f : StrongDual ℝ E) (c : ℝ), f k < c ∧ c < f x := fun k hk => by
    have hne : k ≠ x := fun h => hxA (h ▸ hk)
    obtain ⟨f, hf⟩ := geometric_hahn_banach_point_point hne
    obtain ⟨c, h1, h2⟩ := exists_between hf
    exact ⟨f, c, h1, h2⟩
  choose! f c h1 h2 using hsep
  obtain ⟨F, hF, hcov⟩ := hcomp.elim_nhds_subcover (fun k => {z | f k z < c k}) fun k hk =>
    (isOpen_lt (f k).continuous continuous_const).mem_nhds (h1 k hk)
  let C : E → Set E := fun k => K ∩ {z | f k z ≤ c k}
  have hCc : ∀ k ∈ F, IsCompact (C k) := fun k _ =>
    hK.inter_right (isClosed_le (f k).continuous continuous_const)
  have hCv : ∀ k ∈ F, Convex ℝ (C k) := fun k _ =>
    hconv.inter (convex_halfSpace_le (f k).toLinearMap.isLinear _)
  obtain ⟨hcpt, hext⟩ := isCompact_convexHull_biUnion F hCc hCv
  have hsub : A ⊆ ⋃ k ∈ F, C k := fun a ha => by
    obtain ⟨k, hk, hak⟩ := mem_iUnion₂.1 (hcov (subset_closure ha))
    exact mem_iUnion₂.2 ⟨k, hk, hA ha, (show f k a < c k from hak).le⟩
  obtain ⟨k, hk, hxk⟩ := hext K hconv (fun k _ => inter_subset_left) x hx
    ((hcpt.isClosed.closure_subset_iff.2 (convexHull_mono hsub)) hmem)
  exact absurd hxk.2 (not_le.2 (h2 k (hF k hk)))
