/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
import EveryPrior.Experiment.CompactStates
import EveryPrior.ForMathlib.Polytope

/-!
# Degenerate polytopes and repeated states

A segment in the plane has empty ambient interior. Testing a convex function at finitely many
points must still work. A finite prior can likewise collapse onto a single state.
-/

open MeasureTheory MathEconLib.Probability MathEconLib.Information

namespace EveryPriorTest

private def flatSegment : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 0

example : ∃ F : Finset (ℝ × ℝ), (∀ x ∈ F, x ∈ flatSegment) ∧ ∀ f : ℝ × ℝ → ℝ,
    ConvexOn ℝ flatSegment f → (∀ x ∈ F, f x = 0) → ∀ x ∈ flatSegment, f x = 0 := by
  let ℓ : Bool ⊕ Bool → (ℝ × ℝ) →ₗ[ℝ] ℝ := Sum.elim
    (fun b => if b then LinearMap.fst ℝ ℝ ℝ else -LinearMap.fst ℝ ℝ ℝ)
    (fun b => if b then LinearMap.snd ℝ ℝ ℝ else -LinearMap.snd ℝ ℝ ℝ)
  let c : Bool ⊕ Bool → ℝ := Sum.elim (fun b => if b then 1 else 0) (fun _ => 0)
  have h : flatSegment = {x | ∀ j, ℓ j x ≤ c j} := by
    ext x
    simp only [flatSegment, Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq, Sum.forall,
      Bool.forall_bool, ℓ, c, Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true,
      ite_false, LinearMap.neg_apply, LinearMap.fst_apply, LinearMap.snd_apply, neg_nonpos]
  have hc : IsCompact flatSegment := isCompact_Icc.prod isCompact_Icc
  rw [h] at hc ⊢
  exact Set.exists_finset_forall_eq_zero hc

-- Every index maps to the same state, so its singleton receives all the mass.
example {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (π : FinDist ι) (ω : Ω) : (finitePrior (fun _ => ω) π : Measure Ω) {ω} = 1 := by
  classical
  have h : ∑ i, π i = 1 := π.2.2
  have h0 : ∀ i, 0 ≤ π i := π.2.1
  rw [finitePrior_apply_singleton]
  simp only [ite_true]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i, h, ENNReal.ofReal_one]

end EveryPriorTest
