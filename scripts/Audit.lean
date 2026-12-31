/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
import EveryPrior
import EveryPriorExamples

/-!
# Axiom audit

`lake env lean scripts/Audit.lean` collects the axioms used by every declaration of the library and
its examples, auxiliary and private ones included, and fails if there is any besides the three
standard axioms of Lean's logic. In particular it fails if a proof uses `sorry`.

This file is deliberately not a `module`, so that it can see the proofs.
-/

open Lean

run_meta do
  let env ← getEnv
  let isOurs (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!.getRoot ∈ [`EveryPrior, `EveryPriorExamples]
    | none => false
  let ours := env.constants.fold (init := #[]) fun acc n _ => if isOurs n then acc.push n else acc
  let theorems := ours.filter fun n => match env.find? n with
    | some (.thmInfo _) => true
    | _ => false
  if theorems.size < 100 then throwError "the library was not loaded"
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut used : NameSet := {}
  for n in ours do
    let axs ← collectAxioms n
    used := axs.foldl (·.insert ·) used
    unless axs.all standard.contains do logError m!"{n} depends on {axs}"
  logInfo m!"{ours.size} declarations, {theorems.size} of them theorems; axioms: {used.toList}"
