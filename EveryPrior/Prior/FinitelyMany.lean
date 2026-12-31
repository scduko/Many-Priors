/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Convexity
public import EveryPrior.ForMathlib.Polytope

/-!
# Finitely many priors are enough for a given finite experiment

If `d` has finitely many actions and `P` finitely many signals, then the value function of `P` is
linear on each of finitely many polytopes that cover the simplex. The finite set of priors consists
of the vertices and their average, a relative interior point, for each nonempty polytope.

## Main statements

* `exists_finite_priors_determine`: there is a finite set `F` of priors such that every experiment
  with the same values in `d` as `P` on `F` has the same value as `P` at every prior.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section S.4.2 and Remark S1.
-/

@[expose] public section

open MeasureTheory TopologicalSpace MathEconLib.Probability

namespace MathEconLib.Information

variable {Ω A X : Type*} [Fintype Ω] [MeasurableSpace X]
  [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  (d : DecisionProblem Ω A) [d.Continuous]

-- The simplex membership and compactness facts use FinDist's underlying stdSimplex.
set_option linter.deprecated false in
/-- **Remark S1 (A given finite experiment).** Let `d` have finitely many actions and
`P` finitely many signals. Then there is a finite set of priors such that every experiment with the
same values in `d` as `P` at these priors has the same value as `P` at every prior. -/
theorem exists_finite_priors_determine.{w} [Finite A] (P : Experiment Ω X) [Finite X] :
    ∃ F : Finset (FinDist Ω), ∀ (Y : Type w) [MeasurableSpace Y] (Q : Experiment Ω Y),
      (∀ π ∈ F, value d Q π = value d P π) →
      ∀ π, value d Q π = value d P π := by
  classical
  let R := {δ : X → A // Measurable δ}
  have : Finite R := inferInstance
  have := Fintype.ofFinite R
  let J := Ω ⊕ Bool ⊕ R
  -- the inequalities for the priors at which the rule `δ` is optimal
  let ℓ : R → J → (Ω → ℝ) →ₗ[ℝ] ℝ := fun δ => Sum.elim (fun i => -LinearMap.proj i)
    (Sum.elim (fun k => (if k then (1 : ℝ) else -1) • ∑ i, LinearMap.proj i)
      fun δ' => rulePayoffForm d P δ'.1 - rulePayoffForm d P δ.1)
  let c : J → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun k => if k then 1 else -1) fun _ => 0)
  have hmem : ∀ δ x, (∀ j, ℓ δ j x ≤ c j) ↔ x ∈ stdSimplex ℝ Ω ∧
      ∀ δ' : R, rulePayoffForm d P δ'.1 x ≤ rulePayoffForm d P δ.1 x := by
    intro δ x
    simp only [J, Sum.forall, Bool.forall_bool, ℓ, c, Sum.elim_inl, Sum.elim_inr,
      LinearMap.neg_apply, LinearMap.proj_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.sub_apply, ite_true, Bool.false_eq_true, ite_false, smul_eq_mul, one_mul,
      neg_mul, neg_le_neg_iff, sub_nonpos, neg_nonpos, stdSimplex, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨⟨h1, le_antisymm h3 h2⟩, h4⟩
    · rintro ⟨⟨h1, h2⟩, h4⟩; exact ⟨h1, ⟨h2.ge, h2.le⟩, h4⟩
  have hcomp : ∀ δ, IsCompact {x | ∀ j, ℓ δ j x ≤ c j} := fun δ => by
    refine (isCompact_stdSimplex ℝ Ω).of_isClosed_subset ?_ fun x hx => ((hmem δ x).1 hx).1
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j =>
      isClosed_le (ℓ δ j).continuous_of_finiteDimensional continuous_const
  choose F hF1 hF2 using fun δ => Set.exists_finset_forall_eq_zero (hcomp δ)
  have hFs : ∀ δ, ∀ x ∈ F δ, x ∈ stdSimplex ℝ Ω := fun δ x hx => ((hmem δ x).1 (hF1 δ x hx)).1
  let F' : Finset (FinDist Ω) := Finset.univ.biUnion fun δ : R =>
    (F δ).attach.image fun x => ⟨x.1, hFs δ x.1 x.2⟩
  have hval : ∀ δ x, (∀ j, ℓ δ j x ≤ c j) → valueOnSimplex d P x = rulePayoffForm d P δ.1 x := by
    intro δ x hx
    obtain ⟨hx1, hx2⟩ := (hmem δ x).1 hx
    obtain ⟨δ', hδ', hmax⟩ := exists_isMaxOn_rule d P ⟨x, hx1⟩
    rw [valueOnSimplex, dite_eq_left hx1]
    refine le_antisymm ?_ ?_
    · rw [hmax]
      exact (rulePayoffForm_apply d P δ' x).symm.trans_le (hx2 ⟨δ', hδ'⟩)
    · rw [rulePayoffForm_apply]; exact sum_rulePayoff_le_value d P ⟨x, hx1⟩ δ.2
  refine ⟨F', fun Y _ Q hQ π => ?_⟩
  -- an optimal rule at `π`
  obtain ⟨δ', hδ', hmax⟩ := exists_isMaxOn_rule d P π
  let δ : R := ⟨δ', hδ'⟩
  have hπ : ∀ j, ℓ δ j π ≤ c j := by
    refine (hmem δ π).2 ⟨π.2, fun δ'' => ?_⟩
    rw [rulePayoffForm_apply, rulePayoffForm_apply]
    exact (sum_rulePayoff_le_value d P π δ''.2).trans_eq hmax
  have hconv : ConvexOn ℝ {x | ∀ j, ℓ δ j x ≤ c j}
      (fun x => valueOnSimplex d Q x - rulePayoffForm d P δ.1 x) := by
    have h1 : Convex ℝ {x | ∀ j, ℓ δ j x ≤ c j} := by
      rw [Set.ofPred_forall]
      exact convex_iInter fun j => convex_halfSpace_le (ℓ δ j).isLinear _
    exact ((convexOn_valueOnSimplex d Q).subset (fun x hx => ((hmem δ x).1 hx).1) h1).sub
      ((rulePayoffForm d P δ.1).concaveOn h1)
  have h1 := hF2 δ _ hconv (fun x hx => ?_) π hπ
  · rw [← valueOnSimplex_coe d Q π, ← valueOnSimplex_coe d P π, hval δ π hπ]
    exact sub_eq_zero.1 h1
  · have hxs := hFs δ x hx
    have h2 := hQ ⟨x, hxs⟩ (Finset.mem_biUnion.2 ⟨δ, Finset.mem_univ _,
      Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩⟩)
    change valueOnSimplex d Q x - rulePayoffForm d P δ.1 x = 0
    rw [sub_eq_zero, ← hval δ x (hF1 δ x hx), valueOnSimplex, valueOnSimplex, dite_eq_left hxs,
      dite_eq_left hxs, h2]

end MathEconLib.Information
