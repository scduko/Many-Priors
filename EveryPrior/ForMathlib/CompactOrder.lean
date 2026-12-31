/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Compact linear orders

A compact topology on a linear order in which the order is closed is the order topology. For
example, this applies to compact sets of real numbers.

## Main statements

* `orderTopology_of_compactSpace`: the topology is the order topology.
* `exists_isLUB_of_compactSpace`: every nonempty set has a least upper bound.
-/

public section

variable {α : Type*} [TopologicalSpace α] [LinearOrder α] [CompactSpace α] [OrderClosedTopology α]

omit [TopologicalSpace α] [CompactSpace α] [OrderClosedTopology α] in
private lemma t2Space_preorderTopology : @T2Space α (Preorder.topology α) := by
  let : TopologicalSpace α := Preorder.topology α
  have : OrderTopology α := ⟨rfl⟩
  infer_instance

variable (α) in
/-- A compact topology in which the order is closed is the order topology. -/
theorem orderTopology_of_compactSpace : OrderTopology α := by
  have hle : ‹TopologicalSpace α› ≤ Preorder.topology α := by
    refine le_generateFrom ?_
    rintro s ⟨a, rfl | rfl⟩
    exacts [isOpen_Ioi, isOpen_Iio]
  exact ⟨le_antisymm hle (continuous_id_iff_le.1
    (@Continuous.continuous_symm_of_equiv_compact_to_t2 α α _ (Preorder.topology α) _
      t2Space_preorderTopology (Equiv.refl α) (continuous_id_iff_le.2 hle)))⟩

/-- In a compact linear order every nonempty set has a least upper bound. -/
theorem exists_isLUB_of_compactSpace {s : Set α} (hs : s.Nonempty) : ∃ a, IsLUB s a := by
  obtain ⟨a, -, ha⟩ := isClosed_closure.isCompact.exists_isLUB hs.closure
  exact ⟨a, by rwa [IsLUB, upperBounds_closure] at ha⟩
