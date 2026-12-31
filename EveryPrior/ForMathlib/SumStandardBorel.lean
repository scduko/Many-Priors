/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.Basic

/-!
# Disjoint unions of standard Borel spaces

## Main definitions

* `ProbabilityTheory.Kernel.sumElim κ η`: two kernels glued along a disjoint union of their sources.

## Main statements

* `Sum.instBorelSpace`, `Sum.instStandardBorelSpace`: the disjoint union of two standard Borel
  spaces is standard Borel.
-/

@[expose] public section

open MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

instance Sum.instBorelSpace [TopologicalSpace α] [BorelSpace α] [TopologicalSpace β]
    [BorelSpace β] : BorelSpace (α ⊕ β) := by
  constructor
  refine le_antisymm ?_ ?_
  · intro s hs
    have h1 : MeasurableSet (Sum.inl ⁻¹' s : Set α) := measurable_inl hs
    have h2 : MeasurableSet (Sum.inr ⁻¹' s : Set β) := measurable_inr hs
    have hsplit : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) := by
      ext x; cases x <;> simp
    let : MeasurableSpace (α ⊕ β) := borel _
    have : BorelSpace (α ⊕ β) := ⟨rfl⟩
    rw [hsplit]
    exact (Topology.IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.2 h1).union
      (Topology.IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.2 h2)
  · refine MeasurableSpace.generateFrom_le fun s hs => ?_
    have hs' := isOpen_sum_iff.1 hs
    exact measurableSet_sum_iff.2 ⟨hs'.1.measurableSet, hs'.2.measurableSet⟩

instance Sum.instStandardBorelSpace [StandardBorelSpace α] [StandardBorelSpace β] :
    StandardBorelSpace (α ⊕ β) := by
  let := upgradeStandardBorel α
  let := upgradeStandardBorel β
  infer_instance

namespace ProbabilityTheory.Kernel

/-- Glue two kernels along the disjoint union of their sources. -/
noncomputable def sumElim {γ : Type*} [MeasurableSpace γ] (κ : Kernel α γ) (η : Kernel β γ) :
    Kernel (α ⊕ β) γ where
  toFun := Sum.elim κ η
  measurable' := measurable_fun_sum κ.measurable η.measurable

variable {γ : Type*} [MeasurableSpace γ] (κ : Kernel α γ) (η : Kernel β γ)

/-- The glued kernel at a point of the first space. -/
@[simp] lemma sumElim_inl (a : α) : sumElim κ η (Sum.inl a) = κ a := rfl

/-- The glued kernel at a point of the second space. -/
@[simp] lemma sumElim_inr (b : β) : sumElim κ η (Sum.inr b) = η b := rfl

instance [IsMarkovKernel κ] [IsMarkovKernel η] : IsMarkovKernel (sumElim κ η) :=
  ⟨by rintro (a | b) <;> simp only [sumElim_inl, sumElim_inr] <;> infer_instance⟩

end ProbabilityTheory.Kernel
