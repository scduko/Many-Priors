/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology

/-!
# Testing equality on a polytope

## Main statements

* `Set.finite_extremePoints_halfspaces`: a finite intersection of halfspaces has finitely many
  extreme points.
* `Set.exists_finset_forall_eq_zero`: on a compact polytope, finitely many evaluations determine
  whether a convex function vanishes identically.
-/

public section

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Finite J] {ℓ : J → E →ₗ[ℝ] ℝ} {c : J → ℝ}

/-- A set given by finitely many linear inequalities has finitely many extreme points, since the
constraints that bind at an extreme point determine it. -/
theorem Set.finite_extremePoints_halfspaces :
    (Set.extremePoints ℝ {x : E | ∀ j, ℓ j x ≤ c j}).Finite := by
  classical
  cases nonempty_fintype J
  have hinj : Set.InjOn (fun x : E => {j | ℓ j x = c j}) (Set.extremePoints ℝ
      {x : E | ∀ j, ℓ j x ≤ c j}) := by
    intro x hx y hy hxy
    by_contra hne
    have h1 : ∀ j, ∀ᶠ t : ℝ in 𝓝[>] 0, ℓ j (x + t • (x - y)) ≤ c j := by
      intro j
      by_cases hj : ℓ j x = c j
      · have hj' : ℓ j y = c j := by
          have h : {j | ℓ j x = c j} = {j | ℓ j y = c j} := hxy
          have : j ∈ {j | ℓ j x = c j} := hj
          rwa [h] at this
        refine Eventually.of_forall fun t => ?_
        rw [map_add, map_smul, map_sub, hj, hj', sub_self, smul_zero, add_zero]
      · have hlt : ℓ j x < c j := lt_of_le_of_ne (hx.1 j) hj
        have hc : Continuous fun t : ℝ => ℓ j (x + t • (x - y)) :=
          (ℓ j).continuous_of_finiteDimensional.comp (by fun_prop)
        have h2 : Tendsto (fun t : ℝ => ℓ j (x + t • (x - y))) (𝓝[>] 0) (𝓝 (ℓ j x)) := by
          have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
          simpa using this
        exact (h2.eventually (gt_mem_nhds hlt)).mono fun t ht => ht.le
    obtain ⟨t, ht, ht0⟩ := ((eventually_all.2 h1).and self_mem_nhdsWithin).exists
    have ht0' : (0 : ℝ) < t := ht0
    -- `x` lies strictly between `x + t (x - y)` and `y`
    have hseg : x ∈ openSegment ℝ (x + t • (x - y)) y := by
      refine ⟨1 / (1 + t), t / (1 + t), by positivity, by positivity, by field_simp, ?_⟩
      have h3 : (1 + t) ≠ 0 := by positivity
      rw [smul_add, smul_smul, smul_sub]
      have h4 : (1 / (1 + t) * t) = t / (1 + t) := by field_simp
      rw [h4, add_assoc, sub_add_cancel, ← add_smul]
      have h5 : 1 / (1 + t) + t / (1 + t) = 1 := by field_simp
      rw [h5, one_smul]
    exact hne (hx.2 ht hy.1 hseg ▸ (mem_extremePoints.1 hx).2 _ ht _ hy.1 hseg |>.2.symm)
  exact Set.Finite.of_injOn (Set.mapsTo_univ _ _) hinj Set.finite_univ

/-- On a compact intersection of finitely many closed halfspaces a convex function vanishing at
the vertices and their average vanishes everywhere. This includes lower-dimensional faces. -/
theorem Set.exists_finset_forall_eq_zero
    (hC : IsCompact {x : E | ∀ j, ℓ j x ≤ c j}) :
    ∃ F : Finset E, (∀ x ∈ F, ∀ j, ℓ j x ≤ c j) ∧ ∀ f : E → ℝ,
      ConvexOn ℝ {x : E | ∀ j, ℓ j x ≤ c j} f → (∀ x ∈ F, f x = 0) →
        ∀ x, (∀ j, ℓ j x ≤ c j) → f x = 0 := by
  classical
  set C : Set E := {x | ∀ j, ℓ j x ≤ c j} with hCdef
  have hconv : Convex ℝ C := by
    rw [hCdef, Set.ofPred_forall]
    exact convex_iInter fun j => convex_halfSpace_le (ℓ j).isLinear _
  have hfin : (C.extremePoints ℝ).Finite := Set.finite_extremePoints_halfspaces
  set X := hfin.toFinset with hX
  have hXC : ∀ e ∈ X, e ∈ C := fun e he => (hfin.mem_toFinset.1 he).1
  have hhull : C = convexHull ℝ (X : Set E) := by
    rw [hX, hfin.coe_toFinset]
    exact (closure_convexHull_extremePoints hC hconv).symm.trans
      (hfin.isClosed_convexHull ℝ).closure_eq
  -- the average of the corners
  set θ : ℝ := (X.card : ℝ)⁻¹ with hθ
  set m : E := ∑ e ∈ X, θ • e with hm
  by_cases hne : X.Nonempty
  swap
  · refine ⟨∅, by simp, fun f _ _ x hx => ?_⟩
    have : x ∈ C := hx
    rw [hhull, Finset.not_nonempty_iff_eq_empty.1 hne] at this
    simp at this
  have hcard : (0 : ℝ) < X.card := by exact_mod_cast hne.card_pos
  have hθ0 : 0 < θ := inv_pos.2 hcard
  have hθ1 : ∑ _e ∈ X, θ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ hcard.ne'
  have hmC : m ∈ C := hconv.sum_mem (fun _ _ => hθ0.le) hθ1 hXC
  refine ⟨insert m X, fun x hx => ?_, fun f hf h0 x hx => ?_⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    exacts [hmC, hXC x hx]
  have hxC : x ∈ C := hx
  have h0X : ∀ e ∈ X, f e = 0 := fun e he => h0 e (Finset.mem_insert_of_mem he)
  have hxh := hxC
  rw [hhull, Finset.mem_convexHull'] at hxh
  obtain ⟨w, hw0, hw1, hwx⟩ := hxh
  refine le_antisymm ?_ ?_
  · -- Jensen's inequality
    have h1 := hf.map_sum_le (t := X) (w := w) (p := id) hw0 hw1 hXC
    simp only [id, hwx, smul_eq_mul] at h1
    rw [Finset.sum_eq_zero fun e he => by rw [h0X e he, mul_zero]] at h1
    exact h1
  · -- the average is a convex combination of `x` and the corners
    have hw1' : ∀ e ∈ X, w e ≤ 1 := fun e he => by
      rw [← hw1]; exact Finset.single_le_sum hw0 he
    have hmx : m = θ • x + ∑ e ∈ X, (θ * (1 - w e)) • e := by
      rw [← hwx, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [smul_smul, ← add_smul]; congr 1; ring
    have hsum : θ + ∑ e ∈ X, θ * (1 - w e) = 1 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hw1, Finset.sum_const, nsmul_eq_mul, mul_one,
        mul_sub, mul_one, hθ, inv_mul_cancel₀ hcard.ne']
      ring
    have h1 := hf.map_add_sum_le (t := X) (w := fun e => θ * (1 - w e)) (p := id) (v := θ)
      (q := x) (fun e he => mul_nonneg hθ0.le (sub_nonneg.2 (hw1' e he))) hsum hXC hθ0.le hxC
    simp only [id, smul_eq_mul] at h1
    rw [← hmx, h0 m (Finset.mem_insert_self _ _),
      Finset.sum_eq_zero fun e he => by rw [h0X e he, mul_zero], add_zero] at h1
    exact nonneg_of_mul_nonneg_right h1 hθ0
