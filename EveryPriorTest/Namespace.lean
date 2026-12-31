/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
import EveryPrior
import EveryPriorExamples
import Lean

/-!
# Namespace checks

Every declaration of the core library is in the namespace `MathEconLib`, and every example is in
`MathEconLibExamples`, so that the files can move to MathEconLib without renaming. As there,
`ForMathlib` declarations keep Mathlib-style names, and names that Lean generates are excluded.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for moduleIdx in [:env.header.modules.size] do
    let moduleName := env.header.modules[moduleIdx]!.module
    let root := moduleName.getRoot
    let expected ← match root with
      | `EveryPrior => pure `MathEconLib
      | `EveryPriorExamples => pure `MathEconLibExamples
      | _ => continue
    if (`EveryPrior.ForMathlib).isPrefixOf moduleName then continue
    for name in env.header.moduleData[moduleIdx]!.constNames do
      unless name.isInternal || isReservedName env name || name.getRoot == expected do
        logError m!"Declaration {name} from {moduleName} must be in the {expected} namespace."
