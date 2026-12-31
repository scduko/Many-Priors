/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Metrizable.Basic

/-!
# Compact metrizable spaces are standard Borel

Mathlib finds this instance for a compact metric space. The lemma is for a compact space that is
only known to be metrizable.

## Main statements

* `standardBorelSpace_of_compactSpace`: a compact metrizable space is standard Borel.
-/

@[expose] public section

open TopologicalSpace

/-- A compact metrizable space with its Borel `σ`-algebra is a standard Borel space. -/
theorem standardBorelSpace_of_compactSpace {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] : StandardBorelSpace A := by
  let := metrizableSpaceMetric A
  infer_instance
