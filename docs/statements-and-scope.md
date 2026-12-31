# Statements, proofs and scope

[What a Decision Reveals About an Experiment](../README.md) · [Paper-to-Lean guide](paper-to-lean.md)

## Comparing the statements

### Decisions and experiments

A [decision problem](../EveryPrior/Experiment/Basic.lean) specifies a payoff for
each action and state. An experiment specifies a probability law on signals for
each state. The state, action and signal spaces are parameters. Theorems impose
compactness, continuity and standard Borel hypotheses where needed.
`CompactDecisionProblem` packages a problem with its action space, so a collection
can include problems with different menus.

The library uses MathEconLib’s `FinDist` for priors and beliefs and Mathlib’s Markov
kernels for garblings. The [existence of an optimal rule](../EveryPrior/Experiment/Value.lean)
uses measurable selection from MathEconLib. The real suprema in `value` and
`DecisionProblem.maxScore` are maxima under the paper’s assumptions. Outside
those assumptions, a supremum of an empty or unbounded set of real payoffs
returns zero in Lean. The [boundary tests](../EveryPriorTest/Boundary.lean)
include an unbounded menu.

`RankGE` compares values at every full-support prior. Homogeneity extends the
comparison to positive state weights, and continuity extends it to nonnegative
weights. Applying this [argument](../EveryPrior/Experiment/Comparison.lean) in
both directions gives the boundary result for `SameValue`.

The versions of Theorem 2(i) and Proposition 1 ending in `_standardBorel` quantify
over the signal spaces in the paper. The versions for arbitrary measurable
signals are also available. A universal comparison quantifies over signal types
in a fixed Lean universe. For two given experiments with signals in different
universes, use `SameValue.transfer`, `sameValue_of_approximable` or
`rankGE_of_approximable_nonneg`, as appropriate.

### Actions, cells and ties

Two labels can have the same payoff in every state. The condition
`DecisionProblem.UniqueOptimal` says that in each known state, all maximizers
give the same payoff vector. Attainment supplies existence. Under these
conditions, the states that share an optimal action form a cell.

With ties, every pair of states can share an optimal action even when no action
is optimal in all of them. For example, choose one of three states to rule out,
losing one if that state is true. Any pair can rule out the third state, but at
the uniform prior the loss is $1/3$. The [three-state test](../EveryPriorTest/Boundary.lean)
shows why interpreting `settleProb` as the probability of settling the decision
requires the uniqueness assumption in Theorem 1.

The [payoff reduction](../EveryPrior/Ranking/PayoffRange.lean) replaces a menu
with finitely many distinct payoff vectors by one label per vector. This
preserves loss and value at every prior. For example, a third label duplicating
one of two actions leaves the problem binary. For statements that bound the
number of actions in Theorem 2 and Proposition S3, use the versions ending in
`_payoffRange` to count distinct vectors. Corollary 2 uses families indexed by
`Fin k` to count the number of decisions.

### The supplemental appendix

- Proposition S1 uses `HolderWith` for the sup metric on beliefs. Equivalence of
  norms in finite dimensions gives the condition in the paper.
- In Example S2, mutual information is the expected logarithmic score less its
  value without a signal.
- Proposition S2 uses Mathlib’s `tvDist` for total variation.
  `Experiment.tvContinuous_iff` expresses the condition in terms of event probabilities.
- Proposition S4 allows any state to play the role of state $n$.
- Proposition S5 uses measurable signal labels. Distinct signals can have the same label.
- Proposition S6 covers both full-support priors and the entire simplex.
  `choiceProb` compares the two named actions, even if the menu contains others.
  It selects the first action at ties. The equivalence with values assumes a binary menu.

## Comparing the proofs

- **Blackwell’s theorem.** The paper cites the theorem. The [Lean proof](../EveryPrior/Ranking/Blackwell.lean)
  uses minimax on joint laws of the posterior and the action. The [decision-rule interpretation](../EveryPrior/Ranking/DecisionRules.lean)
  uses the same construction to obtain a randomized rule under $P$ that matches
  or improves on a given measurable rule under $Q$ in every state.
- **Equivalent experiments.** The paper uses conditional Jensen to show that
  equivalent experiments have the same posterior law under the uniform prior.
  Lean applies Theorem 1 to the problem of guessing the state.
- **Lemma 2.** In [recovery of likelihoods](../EveryPrior/EqualValues/Basic.lean),
  two finite measures represent the signed measure by their difference.
  Lean compares their weighted images under log likelihood ratios using a
  Laplace transform. Exponentiation gives equality for the ordinary ratios.
  The proof derives the moment identity (A.2) from the same equality.
- **Proposition 1.** The paper separates losses by the Riesz representation
  theorem in part (i) and on a finite grid in part (ii). The [formal proof](../EveryPrior/Ranking/Cone.lean)
  uses minimax on pairs of probability measures in both parts.
- **Theorem 2.** Both proofs construct a target loss determined up to scale by
  its regions of optimality and vary the last slope to exclude a finite list.
  Appendix B uses squared distances for the first forms. Lean chooses the
  [ratios at which consecutive forms cross](../EveryPrior/Ranking/Fan.lean).
  The target is an [extreme point](../EveryPrior/Ranking/Extreme.lean) of a
  compact convex set of functions. By Milman’s theorem, approximation by sums
  of rescaled losses would imply approximation by individual rescaled losses,
  which the regions of optimality rule out. Proposition 1 gives part (i).
  For part (iii), [minimax on a finite set of beliefs](../EveryPrior/Ranking/Given.lean)
  keeps $Q$ fixed.
- **Strict rankings.** A [small announced probability of revealing the state](../EveryPrior/Ranking/Strict.lean)
  under $P$ preserves the reversal. In part (i), $Q$ withholds its signal with
  the same probability. In part (iii), $Q$ stays fixed. One interior posterior
  of positive mass bounds the gain from revelation uniformly over the required
  problems and all priors. For $m$ distinct positive-mass posteriors, the
  reversing problem has exactly $m$ distinct payoff vectors. A duplicate would
  put it among the smaller menus for which $P$ has the advantage.
- **Corollary 2(ii).** For a fixed division of states, the [binary comparison](../EveryPrior/Ranking/Binary.lean)
  rescales state weights directly. Nonnegative weights allow a target stake of
  zero, where the paper takes a limit.
- **The hospital that can wait.** The [explicit reporting rules](../EveryPriorExamples/Waiting.lean)
  work because at least two of the three binary responses agree. When waiting
  pays $(3/4,3/4,0)$ and the prior is $(1/2,1/3,1/6)$, the values are $31/48$
  for $P$ and $2/3$ for $Q$. The general existence proof applies Proposition 1(ii)
  to a violation of Hlawka’s inequality.
- **Example S2.** The paper takes a mixed derivative. Lean uses iterated differences.
- **Proposition S2.** Both proofs embed signals in a compact space. The paper
  uses the unit interval and a subsequence. Lean uses Cantor space and an ultrafilter.

## Limits of the formalization

- Example 1 treats value. The willingness-to-pay interpretation with quasilinear
  utility is outside the formalization.
- Examples 2 and 3 apply Theorem 1 in words to tuberculosis and Covid-19.
  These discussions and the numerical illustrations in Figures 1 and 2 are
  outside the formalization. The [endpoints in Figure 3](../EveryPriorExamples/FigureThree.lean)
  are proved in Lean.
- The cited density result at the end of Section 4.2 about losses that cannot
  be decomposed into sums of other losses is omitted.
- Example S3 proves optimization over real actions at interior beliefs. The
  payoff and counterexample extend to the boundary. The extended-real actions
  in the paper are omitted.
- Proposition S6 uses the specified tie rule throughout. Invariance of the
  integral under other tie rules is omitted.
