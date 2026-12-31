# From the paper to Lean

[What a Decision Reveals About an Experiment](../README.md) · [Model](#the-model-section-2) · [Equal values](#equal-values-section-3-and-appendix-a) · [Rankings](#rankings-section-4-and-appendix-b) · [Supplement](#supplemental-appendix) · [Scope and proofs](statements-and-scope.md)

The numbering follows the December 2026 manuscript and its supplemental appendix.
Every numbered theorem, corollary, lemma and proposition has a Lean counterpart.
The tables link directly to the declarations. Library names are relative to
`MathEconLib.Information` and example names to `MathEconLibExamples.Information`.

For a first reading, compare the [definitions](../EveryPrior/Experiment/Basic.lean)
with the [statement checks](../EveryPriorTest/ApiStability.lean). Then follow the
[medical tests](../EveryPriorExamples/MainResults.lean) through the main theorems.
The [scope notes](statements-and-scope.md#limits-of-the-formalization) list the
parts of the paper outside the formalization.

Paths below start at the root of [scduko/Many-Priors](https://github.com/scduko/Many-Priors).
The Lake package is `many-priors`. The Lean library is `EveryPrior`.

| Directory | Content |
| --- | --- |
| [`EveryPrior/`](../EveryPrior/) | The model and the results of the paper |
| [`EveryPrior/ForMathlib/`](../EveryPrior/ForMathlib/) | General results on Laplace transforms, extreme points, minimax, polytopes, measures, couplings and kernels |
| [`EveryPriorExamples/`](../EveryPriorExamples/) | Worked examples and applications of the main results |
| [`EveryPriorTest/`](../EveryPriorTest/) | Definition and statement checks plus named applications in [`ApiStability.lean`](../EveryPriorTest/ApiStability.lean), economic edge cases in [`Boundary.lean`](../EveryPriorTest/Boundary.lean), degenerate cases in [`Geometry.lean`](../EveryPriorTest/Geometry.lean), and namespace checks in [`Namespace.lean`](../EveryPriorTest/Namespace.lean) |

## The model (Section 2)

| Paper | Lean |
| --- | --- |
| States, priors and beliefs | a finite type `Ω` and distributions `MathEconLib.Probability.FinDist Ω` |
| Decision problem `(A, u)`, with `A` compact metric and `u` continuous in the action | [`DecisionProblem`](../EveryPrior/Experiment/Basic.lean#L85), [`CompactDecisionProblem`](../EveryPrior/Experiment/Basic.lean#L233) |
| Experiment on a measurable signal space, standard Borel in the paper | [`Experiment`](../EveryPrior/Experiment/Basic.lean#L90) |
| Value `V_d(P, π)`, eq. (1), and an optimal decision rule | [`value`](../EveryPrior/Experiment/Basic.lean#L180), [`exists_isMaxOn_rule`](../EveryPrior/Experiment/Value.lean#L345) |
| Value as an integral over signals or a finite sum | [`value_eq_integral`](../EveryPrior/Experiment/Value.lean#L329), [`Experiment.value_ofMatrix`](../EveryPrior/Experiment/Constructions.lean#L372) |
| For a payoff upper bound `C`, the Bayes risk for loss `C − u` is `C − V` | [`bayesRisk_toKernel`](../EveryPrior/Experiment/BayesRisk.lean#L92) |
| `h_d` and the loss `ℓ_d`, eq. (2) | [`DecisionProblem.maxScore`](../EveryPrior/Experiment/Basic.lean#L141), [`DecisionProblem.loss`](../EveryPrior/Experiment/Basic.lean#L145) |
| Garbling and equivalence | [`BlackwellGE`](../EveryPrior/Experiment/Basic.lean#L169) (`P ⪰ᴮ Q`), [`BlackwellEquiv`](../EveryPrior/Experiment/Basic.lean#L173) (`P ∼ᴮ Q`) |
| Blackwell’s theorem at a fixed full-support prior and at every prior | [`blackwellGE_iff_forall_value_le`](../EveryPrior/Ranking/Blackwell.lean#L285), [`blackwellGE_iff`](../EveryPrior/Ranking/Blackwell.lean#L267) |
| Ranking and equal values at every full-support prior | [`RankGE`](../EveryPrior/Experiment/Basic.lean#L193) (`P ⪰[d] Q`), [`SameValue`](../EveryPrior/Experiment/Basic.lean#L197) (`P ∼[d] Q`) |
| Both extend to the boundary of `Δ` | [`RankGE.value_le`](../EveryPrior/Experiment/Comparison.lean#L117), [`SameValue.value_eq`](../EveryPrior/Experiment/Comparison.lean#L139) |
| Continuity and convexity in the prior | [`continuous_value`](../EveryPrior/Experiment/Comparison.lean#L72), [`convexOn_valueOnSimplex`](../EveryPrior/Experiment/Convexity.lean#L71), [`value_mixture_le`](../EveryPrior/Experiment/Convexity.lean#L87) |
| For each measurable decision rule under `Q`, some randomized rule under `P` does at least as well in every state | [`rankGE_iff_forall_rule`](../EveryPrior/Ranking/DecisionRules.lean#L80) |
| Zero loss with arbitrary ties | [`DecisionProblem.loss_eq_zero_iff`](../EveryPrior/Experiment/Loss.lean#L325) |
| Posterior `b(x)` and its distribution `μ_P` | [`Experiment.posterior`](../EveryPrior/Experiment/Basic.lean#L220), [`Experiment.signalDist`](../EveryPrior/Experiment/Basic.lean#L225) |
| Eq. (3), for value and for the expected loss | [`value_eq_signalDist`](../EveryPrior/Experiment/Value.lean#L374), [`value_eq_sub_loss_signalDist`](../EveryPrior/Experiment/Value.lean#L382) |
| Any distribution with mean `(1/n, …, 1/n)` is `μ_P` for some experiment | [`integral_signalDist`](../EveryPrior/Experiment/Value.lean#L392), [`Experiment.signalDist_ofSignalDist`](../EveryPrior/Experiment/Constructions.lean#L422) |
| Reporting `b(x)` is equivalent to `P`. Two experiments are equivalent exactly when their posterior laws agree | [`Experiment.blackwellEquiv_report`](../EveryPrior/Experiment/Garbling.lean#L320), [`signalDist_eq_iff_blackwellEquiv`](../EveryPrior/EqualValues/Transfer.lean#L218) |

## Equal values (Section 3 and Appendix A)

Suppose each known state has a unique optimal payoff vector. The states for which
the same vector is optimal form a cell. A signal settles the decision if all the
states it leaves possible belong to one cell. The lower endpoint then reports the
cell and the upper endpoint reports the state. Both preserve the information in
signals that leave the decision open.

| Paper | Lean |
| --- | --- |
| Uniqueness of the optimal payoff vector in each known state and the resulting cells | [`DecisionProblem.UniqueOptimal`](../EveryPrior/Experiment/Basic.lean#L122), [`DecisionProblem.cell`](../EveryPrior/Experiment/Basic.lean#L131) |
| Beliefs in `U_d` leave the decision open under uniqueness | [`DecisionProblem.undecidedBeliefs`](../EveryPrior/Experiment/Basic.lean#L153), [`DecisionProblem.UniqueOptimal.notMem_undecidedBeliefs_iff`](../EveryPrior/Experiment/Loss.lean#L365) |
| `q_i`, eq. (4); the experiments `P_d^-` and `P_d^+`, eq. (5) | [`settleProb`](../EveryPrior/EqualValues/Endpoints.lean#L335), [`settleProb_eq`](../EveryPrior/EqualValues/Endpoints.lean#L351), [`lowerExperiment`](../EveryPrior/EqualValues/Endpoints.lean#L342), [`upperExperiment`](../EveryPrior/EqualValues/Endpoints.lean#L338) |
| Theorem 1 | [`sameValue_tfae`](../EveryPrior/EqualValues/Basic.lean#L216) |
| Theorem 1, when all experiments in the interval are equivalent | [`forall_between_blackwellEquiv_iff`](../EveryPrior/EqualValues/Transfer.lean#L100) |
| Identification with a different unique optimal payoff vector in every state | [`SameValue.blackwellEquiv`](../EveryPrior/EqualValues/Transfer.lean#L137) |
| Identification with mutually absolutely continuous state laws and at least two distinct known-state optima under uniqueness | [`SameValue.blackwellEquiv_of_absolutelyContinuous`](../EveryPrior/EqualValues/AllPossible.lean#L73) |
| Sharp bounds on value in `g`, eq. (6) | [`setOf_value_eq_Icc`](../EveryPrior/EqualValues/Transfer.lean#L225) |
| Width of the bounds, eq. (7), and when it is zero | [`value_upperExperiment_sub_value_lowerExperiment`](../EveryPrior/EqualValues/Endpoints.lean#L395), [`value_upperExperiment_eq_value_lowerExperiment_iff`](../EveryPrior/EqualValues/Endpoints.lean#L464) |
| Corollary 1 | [`sameValue_transfer_iff`](../EveryPrior/EqualValues/Transfer.lean#L284), [`sameValue_transfer_iff_refines`](../EveryPrior/EqualValues/Transfer.lean#L312) |
| Example 1 (Providing information) | [`isLeast_cost_lowerExperiment_of_standardBorel`](../EveryPrior/EqualValues/Transfer.lean#L354), [`isLeast_cost_lowerExperiment`](../EveryPrior/EqualValues/Transfer.lean#L370) |
| Remark 1 (Several decisions) | [`sameValue_sum_iff`](../EveryPrior/EqualValues/Transfer.lean#L336), [`exists_identify_iff`](../EveryPrior/Ranking/Count.lean#L182) |
| Remark 2 (Ties and other payoffs) | see Propositions S1 and S2 |
| Remark 3 (Finitely many priors) | see Proposition S7 |
| Section 3.2 (Medical tests) and Figure 3 | [`Hospital.treatment_error`](../EveryPriorExamples/MedicalTests.lean#L399), [`Hospital.value_treat`](../EveryPriorExamples/MedicalTests.lean#L436), [`Hospital.value_dose_test`](../EveryPriorExamples/MedicalTests.lean#L470), [`Hospital.choiceProb_test_eq`](../EveryPriorExamples/MainResults.lean#L107), [`Hospital.test_between_endpoints`](../EveryPriorExamples/MainResults.lean#L101), [`Hospital.test_endpoints`](../EveryPriorExamples/FigureThree.lean#L130) |
| Lemma 1 | [`DecisionProblem.exists_interaction_loss_ne_zero_iff`](../EveryPrior/EqualValues/Interaction.lean#L330) |
| Lemma 2 (Recovering likelihoods), with eq. (A.2) | [`recover_likelihoods`](../EveryPrior/EqualValues/Basic.lean#L141), [`recover_ratioLaw`](../EveryPrior/EqualValues/Recover.lean#L408), [`integral_prod_rpow_eq`](../EveryPrior/EqualValues/Recover.lean#L488) |

## Rankings (Section 4 and Appendix B)

The action bounds below count distinct payoff vectors. The variants without
`_payoffRange` count action labels. For a fixed finite experiment `Q`, let `m` be the
number of distinct posteriors of positive probability under the uniform prior.
Testing problems with at most `m` actions suffices for Blackwell dominance. If there are at least three
states, `m ≥ 3`, and every signal of `Q` is possible in every state, the bound is
sharp even if we also test an arbitrary finite list of problems.

| Paper | Lean |
| --- | --- |
| Example 4 (An action used only under uncertainty) and its footnote | [`ThirdAction.sameValue_d_iff_sameValue_g`](../EveryPriorExamples/MedicalTests.lean#L279), [`ThirdAction.rankGE_d`](../EveryPriorExamples/MedicalTests.lean#L197), [`ThirdAction.value_uniform`](../EveryPriorExamples/MedicalTests.lean#L254), [`ThirdAction.not_rankGE_g`](../EveryPriorExamples/MedicalTests.lean#L266), [`ThirdAction.value_lossesFootnote_P_lt_value_Q`](../EveryPriorExamples/MedicalTests.lean#L346) |
| Binary loss, eq. (8), and the reduction to two actions | [`DecisionProblem.HasBinaryLoss`](../EveryPrior/Ranking/Binary.lean#L121), [`DecisionProblem.exists_hasBinaryLoss_payoffRange`](../EveryPrior/Ranking/PayoffRange.lean#L186), [`DecisionProblem.HasBinaryLoss.exists_pair`](../EveryPrior/Ranking/Binary.lean#L279) |
| Blackwell comparison of the two sides of a division, for each pair of within-side distributions | [`rankGE_iff_blackwellGE_sideExperiment`](../EveryPrior/Ranking/SideComparison.lean#L167) |
| Theorem 2(i), binary targets and finite counterexamples | [`rankGE_imp_binary_iff_payoffRange`](../EveryPrior/Ranking/PayoffRange.lean#L195), [`exists_finite_reversal_binary_payoffRange`](../EveryPrior/Ranking/PayoffRange.lean#L207) |
| Theorem 2(ii), a finite list and all menus of bounded size | [`exists_rankGE_not_blackwellGE_payoffRange`](../EveryPrior/Ranking/PayoffRange.lean#L235) |
| Theorem 2(iii), at most two posteriors | [`blackwellGE_of_binary_payoffRange`](../EveryPrior/Ranking/PayoffRange.lean#L158) |
| Theorem 2(iii), the reversal at the uniform prior with exactly `m` distinct payoff vectors | [`exists_better_uniform_reversal_with_margin_payoffRange`](../EveryPrior/Ranking/PayoffRange.lean#L302) |
| Theorem 2(iii), failure of Blackwell dominance with `Q` fixed | [`exists_better_not_blackwellGE_payoffRange`](../EveryPrior/Ranking/PayoffRange.lean#L251) |
| Sufficiency of `m` distinct payoff vectors | [`blackwellGE_of_forall_card_le_ncard_payoffRange`](../EveryPrior/Ranking/PayoffRange.lean#L152) |
| A single problem with distinct unique optima suffices if `Q` reveals the state | [`blackwellGE_revealing_of_rankGE`](../EveryPrior/EqualValues/Revealing.lean#L66) |
| Strict rankings, parts (i), (ii) and (iii) | [`exists_finite_reversal_binary_with_margin_payoffRange`](../EveryPrior/Ranking/PayoffRange.lean#L218), [`exists_rankGE_not_blackwellGE_with_margin_payoffRange`](../EveryPrior/Ranking/PayoffRange.lean#L268), [`exists_better_not_blackwellGE_with_margin_payoffRange`](../EveryPrior/Ranking/PayoffRange.lean#L326) |
| Strict preference exactly when the possible states have no common optimal action | [`value_lt_iff_of_loss_bound`](../EveryPrior/Ranking/Strict.lean#L60) |
| Corollary 2(i) | [`isLeast_card_identify`](../EveryPrior/Ranking/Count.lean#L198) |
| Corollary 2(ii) | [`isLeast_card_rank_binary`](../EveryPrior/Ranking/Count.lean#L399), [`isLeast_card_rank`](../EveryPrior/Ranking/Count.lean#L409) |
| One list for all `Q` with at most two signals | [`isLeast_card_blackwell_two_signals`](../EveryPrior/Ranking/Count.lean#L420) |
| Remark 4 (The Blackwell order), two states | [`blackwell_iff_of_card_eq_two`](../EveryPrior/Ranking/TwoStates.lean#L328), [`DecisionProblem.concaveOn_loss`](../EveryPrior/Experiment/Loss.lean#L298) |
| Uniform-prior reversal with exactly `m` action labels | [`exists_better_uniform_reversal`](../EveryPrior/Ranking/Basic.lean#L101), [`exists_better_uniform_reversal_with_margin`](../EveryPrior/Ranking/Strict.lean#L184) |
| The margin for the graded test, with an exact strictness criterion for treatment | [`Hospital.exists_better_than_gradedTest_with_margin`](../EveryPriorExamples/MainResults.lean#L262) |
| Remark 4, second paragraph | see Propositions S3 and S4 |
| Sums of rescaled losses, eq. (9), and their limits | [`RescaledSum`](../EveryPrior/Ranking/Cone.lean#L58), [`Approximable`](../EveryPrior/Ranking/Cone.lean#L65) |
| Proposition 1(i), signed weights | [`sameValue_imp_iff_approximable_standardBorel`](../EveryPrior/Ranking/Cone.lean#L501) |
| Proposition 1(ii), nonnegative weights and finite counterexamples | [`rankGE_imp_iff_approximable_standardBorel`](../EveryPrior/Ranking/Cone.lean#L608), [`exists_finite_reversal`](../EveryPrior/Ranking/Cone.lean#L539) |
| The hospital that can wait | [`Hospital.sameValue_treatOrWait`](../EveryPriorExamples/Waiting.lean#L301), [`Hospital.exists_reversal_treatOrWait`](../EveryPriorExamples/Waiting.lean#L315), [`Hospital.not_approximable_treatOrWait`](../EveryPriorExamples/Waiting.lean#L160), [`Hospital.value_exclusionReport_le`](../EveryPriorExamples/Waiting.lean#L424), [`Hospital.waiting_reversal`](../EveryPriorExamples/Waiting.lean#L436) |
| Remark 5 (Ordered signals and states) | see Proposition S5 |

## Supplemental appendix

| Paper | Lean |
| --- | --- |
| Proposition S1 | [`samePosteriorValue_imp_iff`](../EveryPrior/EqualValues/PosteriorPayoffs.lean#L464), [`blackwellEquiv_of_samePosteriorValue_iff`](../EveryPrior/EqualValues/PosteriorPayoffs.lean#L506), [`samePosteriorValue_maxScore_iff`](../EveryPrior/EqualValues/PosteriorPayoffs.lean#L371), [`SamePosteriorValue.posteriorValue_eq`](../EveryPrior/EqualValues/PosteriorPayoffs.lean#L387) |
| Example S1 (Ties in known states) | [`Ties.sameValue_pairProblem`](../EveryPriorExamples/Ties.lean#L244), [`Ties.not_blackwellEquiv`](../EveryPriorExamples/Ties.lean#L261), [`Ties.sameValue_guessUntilFound`](../EveryPriorExamples/Ties.lean#L334), [`Ties.jointSets_ruleOut`](../EveryPriorExamples/Ties.lean#L117) |
| Example S2 (The logarithmic score) | [`holderWith_logScore`](../EveryPrior/EqualValues/LogarithmicScore.lean#L216), [`mem_jointSets_logScore`](../EveryPrior/EqualValues/LogarithmicScore.lean#L269), [`logScore_determines`](../EveryPrior/EqualValues/LogarithmicScore.lean#L288), [`mutualInformation_determines`](../EveryPrior/EqualValues/LogarithmicScore.lean#L302) |
| Example S3 (Unbounded losses) | [`Unbounded.isGreatest_v`](../EveryPriorExamples/Ties.lean#L371), [`Unbounded.samePosteriorValue`](../EveryPriorExamples/Ties.lean#L504), [`Unbounded.not_blackwellEquiv`](../EveryPriorExamples/Ties.lean#L508) |
| Proposition S2 | [`blackwellEquiv_iff_forall_bayesValue_eq`](../EveryPrior/EqualValues/CompactStates.lean#L64), [`blackwellGE_iff_forall_finset`](../EveryPrior/Experiment/CompactStates.lean#L452) |
| Mean squared error after Proposition S2 | [`squaredError_determines`](../EveryPriorExamples/CompactStates.lean#L67) |
| Discontinuous signals at the end of Section S.2 | [`Discontinuous.value_eq`](../EveryPriorExamples/CompactStates.lean#L135), [`Discontinuous.not_blackwellGE`](../EveryPriorExamples/CompactStates.lean#L143) |
| Section S.3.1, a reversal for any omitted division | [`DecisionProblem.divides_compl_iff`](../EveryPrior/Ranking/OmittedDivision.lean#L309), [`exists_reversal_of_division`](../EveryPrior/Ranking/OmittedDivision.lean#L325), [`exists_reversal_of_omitted`](../EveryPrior/Ranking/OmittedDivision.lean#L399) |
| Proposition S3 | [`exists_rankGE_not_blackwellGE_ratioBounded_payoffRange`](../EveryPrior/Ranking/PayoffRange.lean#L343) |
| Why strictness fails in S3 for K ≥ 2 | [`exists_fullSupport_value_eq_of_ratioBounded`](../EveryPrior/Ranking/BoundedRatios.lean#L317) |
| Proposition S4 | [`exists_countablyInfinite_problem`](../EveryPrior/Ranking/OneProblem.lean#L677), [`exists_countable_problem`](../EveryPrior/Ranking/OneProblem.lean#L666), [`exists_countable_problem_of_ratioBounded`](../EveryPrior/Ranking/OneProblem.lean#L688) |
| Proposition S5 | [`rankGE_of_monotone`](../EveryPrior/Ranking/Monotone.lean#L620), [`isDichotomy_guess`](../EveryPrior/Ranking/Monotone.lean#L710) |
| Proposition S6 and eq. (S3) | [`choiceProb_eq_iff_sameValue`](../EveryPrior/Prior/Choices.lean#L522), [`choiceProb_eq_iff_value_eq`](../EveryPrior/Prior/Choices.lean#L529), [`value_sub_eq_integral_choiceProb`](../EveryPrior/Prior/Choices.lean#L414), [`hasDerivWithinAt_value_pathPrior`](../EveryPrior/Prior/Choices.lean#L454) |
| Number of binary decisions if only choices are observed | [`isLeast_card_choiceProb`](../EveryPrior/Prior/ChoiceCount.lean#L40) |
| Insufficiency of finitely many priors in Section S.4.2 | [`exists_finite_not_sameValue`](../EveryPrior/Prior/Approximation.lean#L368) |
| Proposition S7 | [`uniform_approximation_iff`](../EveryPrior/Prior/Approximation.lean#L129), [`exists_nonempty_priors_approx`](../EveryPrior/Prior/Approximation.lean#L210) |
| Remark S1 | [`exists_finite_priors_determine`](../EveryPrior/Prior/FinitelyMany.lean#L45) |

## Reproducing the checks

Install [elan](https://github.com/leanprover/elan). The [toolchain](../lean-toolchain) selects
Lean 4.36.0. The [manifest](../lake-manifest.json) pins
[MathEconLib](https://github.com/matheconlib/matheconlib/tree/9c7e56b7468dcde6736b49f83b382cf6d8b6bf5e)
and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
From the root of a Git checkout, run the checks in the [workflow](../.github/workflows/build.yml).

```sh
bash scripts/check-headers.sh
lake exe cache get
lake build
bash scripts/update-imports.sh --check
lake lint
lake env lean scripts/Audit.lean
```

The [default build](../lakefile.toml) compiles the library, examples and tests.
Lint and the [axiom audit](../scripts/Audit.lean) cover the library and examples.
The audit includes private and auxiliary declarations. It fails on any axiom
outside `propext`, `Classical.choice` and `Quot.sound`, including a proof using `sorry`.
