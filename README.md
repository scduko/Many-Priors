<!--
Copyright (c) 2026 Joshua S. Gans and Scott Duke Kominers. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-->

# What a Decision Reveals About an Experiment

This is a Lean 4 formalization of *What a Decision Reveals About an Experiment* by Joshua S. Gans and Scott Duke Kominers.
It builds on [Mathlib](https://github.com/leanprover-community/mathlib4) and [MathEconLib](https://github.com/matheconlib/matheconlib).

Blackwell fixes the prior and compares experiments across decision problems. Here we fix a decision problem and vary the prior. For example, two medical tests can be equally valuable for deciding whether to treat in every population and still differ in how well they guide the choice of dose.

## Results

A **ranking** in one problem means that the first experiment is at least as valuable as the second at every prior. For Theorem 1 and Corollary 1, suppose that each known state has a unique optimal action in the original problem. Actions with identical payoffs in every state count as one.

| Paper | Result | Lean entry point |
| --- | --- | --- |
| Theorem 1 | The experiments with the same value at every prior form an interval in the Blackwell order. Its endpoints give sharp bounds on value in every other decision problem. | [Equal values](EveryPrior/EqualValues/Basic.lean) · [Sharp bounds](EveryPrior/EqualValues/Transfer.lean) |
| Corollary 1 | Equal values carry over to a second problem exactly when each group of states with the same optimal action in the first problem has a common optimal action in the second. | [Transfer](EveryPrior/EqualValues/Transfer.lean) |
| Theorem 2 | With at least three states, rankings in a finite list of problems cannot recover the Blackwell order, even when supplemented by all problems with a fixed bound on the number of actions. | [Action bounds](EveryPrior/Ranking/PayoffRange.lean) · [Strict rankings](EveryPrior/Ranking/Strict.lean) |
| Corollary 2 | With $n$ states, the minimum number of binary decisions is $\lceil\log_2 n\rceil$ to identify experiments up to Blackwell equivalence from values, and $2^{n-1}-1$ to infer all binary rankings. | [Binary decisions](EveryPrior/Ranking/Count.lean) |
| Proposition 1 | Equal values carry over exactly when sums of rescaled losses approximate the target loss uniformly. Rankings carry over exactly when nonnegative weights suffice. | [Comparing losses](EveryPrior/Ranking/Cone.lean) |

The [three tests in Figure 3](EveryPriorExamples/FigureThree.lean) all give the same value for treatment at every prior. When healthy, mildly ill and severely ill patients are equally common, the probabilities of [choosing the right dose](EveryPriorExamples/MedicalTests.lean#L470) are $1/2$, $7/12$ and $2/3$.

## Repository layout

The [Many-Priors repository](https://github.com/scduko/Many-Priors) contains the following directories.

| Directory | Contents |
| --- | --- |
| [`EveryPrior/`](EveryPrior/) | The [model](EveryPrior/Experiment/Basic.lean) and the proofs of the main and supplemental results |
| [`EveryPriorExamples/`](EveryPriorExamples/) | Worked examples, including the medical tests and the hospital’s decision to wait |
| [`EveryPriorTest/`](EveryPriorTest/) | [Statement checks](EveryPriorTest/ApiStability.lean) and tests of boundary and degenerate cases |
| [`docs/`](docs/) | The [paper-to-Lean guide](docs/paper-to-lean.md) and [notes on the proofs and scope](docs/statements-and-scope.md) |
| [`scripts/`](scripts/) | Checks for import lists, copyright headers and axioms |

## Build and verify

With Lean installed through [elan](https://github.com/leanprover/elan), clone the repository and run the checks.

```sh
git clone https://github.com/scduko/Many-Priors.git
cd Many-Priors
lake exe cache get
lake build
lake lint
lake env lean scripts/Audit.lean
```

The build includes the library, examples and tests. The [axiom audit](scripts/Audit.lean) checks every declaration in the library and examples for dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. To use the library, write `import EveryPrior`.

## Citation and license

Joshua S. Gans and Scott Duke Kominers, *What a Decision Reveals About an Experiment*, December 2026 manuscript.

If you use the Lean formalization, please also cite [scduko/Many-Priors](https://github.com/scduko/Many-Priors) and the commit you used. [CITATION.cff](CITATION.cff) gives the paper as the preferred citation.

The formalization is licensed under the [Apache License, Version 2.0](LICENSE).
