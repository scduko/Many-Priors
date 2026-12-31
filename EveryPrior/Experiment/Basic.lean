/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import MathEconLib.Probability.FinDist.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Experiments and decision problems

We use the model in Section 2 of *What a Decision Reveals About an Experiment*. A decision problem
is a payoff function `u(a, i)`. An experiment gives a signal law for each state. The state space
`Ω`, the action space `A` and the signal space `X` are parameters, and none of them carries more
structure than a definition uses. Regularity enters with the theorems that need it: usually `A` is a
nonempty compact metrizable space with its Borel `σ`-algebra, the payoff is continuous in the action
(`DecisionProblem.Continuous`), and `X` is a standard Borel space.

States form a finite type except in `EveryPrior.Experiment.CompactStates` and
`EveryPrior.EqualValues.CompactStates`. Priors and beliefs on a finite type of states are
`MathEconLib.Probability.FinDist Ω`, which is Mathlib's `stdSimplex ℝ Ω`.

## Main definitions

* `DecisionProblem Ω A`: a payoff `u(a, i)` for actions `a : A` and states `i : Ω`.
* `Experiment Ω X`: a distribution of a signal in `X` for each state.
* `rulePayoff d P δ i`: the expected payoff of the decision rule `δ : X → A` in state `i`.
* `value d P π`: the supremum of expected payoffs over measurable decision rules (eq. (1)). It is
  attained; see `exists_isMaxOn_rule` in `EveryPrior.Experiment.Value`.
* `FullSupport π`: the prior gives positive probability to every state.
* `DecisionProblem.maxScore`, `DecisionProblem.loss`: the functions `h_d` and `ℓ_d` of eq. (2).
* `BlackwellGE P Q` (`P ⪰ᴮ Q`), `BlackwellEquiv P Q` (`P ∼ᴮ Q`): garblings.
* `RankGE d P Q` (`P ⪰[d] Q`), `SameValue d P Q` (`P ∼[d] Q`): the comparisons at every prior.
* `Experiment.posterior`, `Experiment.signalDist`: the vector `b(x)` and its distribution `μ_P`
  under the uniform prior.
* `DecisionProblem.UniqueOptimal`, `DecisionProblem.SameCell`, `DecisionProblem.undecidedBeliefs`:
  unique optimal actions in known states, the partition `𝒞_d`, and the set `U_d`.
* `CompactDecisionProblem Ω`: a decision problem bundled with its action space, for statements about
  sets and lists of problems whose action spaces may differ.

## Implementation notes

The paper treats two actions with the same payoff in every state as one action. We do not quotient.
Instead `UniqueOptimal` asks that any two optimal actions in a known state have the same payoff
in *every* state, which is uniqueness under the paper's identification.

The suprema in `DecisionProblem.maxScore`, `DecisionProblem.bestPayoff` and `value` are suprema of
real numbers. They are maxima under the regularity conditions above. By Mathlib's convention they
are zero if the set is empty or unbounded.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section 2.
* David Blackwell (1951), *Comparison of Experiments*, Proceedings of the Second Berkeley Symposium
  on Mathematical Statistics and Probability, 93–102.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace MathEconLib.Probability

namespace MathEconLib.Probability.FinDist

variable {Ω : Type*} [Fintype Ω]

/-- The probability of a state is continuous in the distribution. -/
@[fun_prop] protected lemma continuous_apply (i : Ω) : Continuous fun b : FinDist Ω => b i :=
  (_root_.continuous_apply i).comp continuous_subtype_val

/-- The probability of a state is measurable in the distribution. -/
@[fun_prop] protected lemma measurable_apply (i : Ω) : Measurable fun b : FinDist Ω => b i :=
  (measurable_pi_apply i).comp measurable_subtype_coe

end MathEconLib.Probability.FinDist

namespace MathEconLib.Information

/-- A decision problem with states `Ω` and actions `A`. Compactness of `A` and continuity of the
payoff are hypotheses of the theorems that use them. -/
structure DecisionProblem (Ω A : Type*) where
  /-- The payoff `u(a, i)` from action `a` in state `i`. -/
  payoff : A → Ω → ℝ

/-- An experiment `P = (P_i)`: a distribution of a signal in `X` for each state. -/
structure Experiment (Ω X : Type*) [MeasurableSpace X] where
  /-- The distribution `P_i` of the signal in state `i`. -/
  law : Ω → Measure X
  [isProbabilityMeasure_law : ∀ i, IsProbabilityMeasure (law i)]

attribute [instance] Experiment.isProbabilityMeasure_law

variable {Ω A X Y : Type*}

namespace DecisionProblem

variable (d : DecisionProblem Ω A)

/-- In each state the payoff is continuous in the action. -/
protected class Continuous [TopologicalSpace A] : Prop where
  continuous_payoff : ∀ i, _root_.Continuous fun a => d.payoff a i

/-- The payoff is continuous in the action. -/
lemma continuous_payoff [TopologicalSpace A] [d.Continuous] (i : Ω) :
    Continuous fun a => d.payoff a i := DecisionProblem.Continuous.continuous_payoff i

instance [TopologicalSpace A] [DiscreteTopology A] : d.Continuous :=
  ⟨fun _ => continuous_of_discreteTopology⟩

/-- The payoff `u_i^* = max_a u(a, i)` if state `i` is known. -/
noncomputable def bestPayoff (i : Ω) : ℝ := ⨆ a, d.payoff a i

/-- The set `A_d^*(e_i)` of optimal actions if state `i` is known. -/
def optimalIn (i : Ω) : Set A := {a | ∀ a', d.payoff a' i ≤ d.payoff a i}

/-- Any two known-state maximisers agree in every state. Under compactness, nonemptiness
and continuity, `optimalIn_nonempty` supplies existence as well. -/
def UniqueOptimal : Prop :=
  ∀ i, ∀ a ∈ d.optimalIn i, ∀ a' ∈ d.optimalIn i, d.payoff a = d.payoff a'

/-- States `i` and `j` have an optimal action in common. Under `UniqueOptimal` this says that they
are in the same cell of the partition `𝒞_d`. -/
def SameCell (i j : Ω) : Prop := (d.optimalIn i ∩ d.optimalIn j).Nonempty

/-- States sharing an optimum with `i`. Under `UniqueOptimal` and attainment this is the
cell `C(i)` of the known-state partition. -/
def cell (i : Ω) : Set Ω := {j | d.SameCell i j}

section Fintype

variable [Fintype Ω]

/-- The weighted payoff `∑ i, y i * u(a, i)` of action `a` at state weights `y`. -/
def score (y : Ω → ℝ) (a : A) : ℝ := ∑ i, y i * d.payoff a i

/-- The support function `h_d(y) = max_a ∑ i, y i * u(a, i)`. -/
noncomputable def maxScore (y : Ω → ℝ) : ℝ := ⨆ a, d.score y a

/-- The smallest weighted loss `ℓ_d(y) = ∑ i, y i * u_i^* - h_d(y)` relative to knowing the
state. -/
noncomputable def loss (y : Ω → ℝ) : ℝ := ∑ i, y i * d.bestPayoff i - d.maxScore y

/-- The set `A_d^*(p)` of optimal actions at state weights `p`. -/
def optimal (p : Ω → ℝ) : Set A := {a | ∀ a', d.score p a' ≤ d.score p a}

/-- Beliefs giving positive weight to two states without a common optimum. With unique
known-state optima this is the set `U_d` of signals that leave the decision open. With ties,
pairwise agreement need not give one action optimal on the whole support. -/
def undecidedBeliefs : Set (FinDist Ω) := {b | ∃ i j, 0 < b i ∧ 0 < b j ∧ ¬ d.SameCell i j}

end Fintype

end DecisionProblem

section Comparisons

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- The expected payoff of the decision rule `δ` in state `i`. -/
noncomputable def rulePayoff (d : DecisionProblem Ω A) (P : Experiment Ω X) (δ : X → A) (i : Ω) :
    ℝ :=
  ∫ x, d.payoff (δ x) i ∂P.law i

/-- `P ⪰ᴮ Q`: the experiment `Q` is a garbling of `P`. -/
def BlackwellGE (P : Experiment Ω X) (Q : Experiment Ω Y) : Prop :=
  ∃ G : Kernel X Y, IsMarkovKernel G ∧ ∀ i, Q.law i = (P.law i).bind G

/-- `P ∼ᴮ Q`: the experiments are garblings of each other. -/
def BlackwellEquiv (P : Experiment Ω X) (Q : Experiment Ω Y) : Prop :=
  BlackwellGE P Q ∧ BlackwellGE Q P

variable [Fintype Ω] [MeasurableSpace A]

/-- The value of `P` in `d` at `π` (eq. (1)): the optimal expected payoff over measurable decision
rules. -/
noncomputable def value (d : DecisionProblem Ω A) (P : Experiment Ω X) (π : FinDist Ω) : ℝ :=
  ⨆ δ : {δ : X → A // Measurable δ}, ∑ i, π i * rulePayoff d P δ.1 i

/-- `π ∈ Δ°`: the prior has full support. -/
def FullSupport (π : FinDist Ω) : Prop := ∀ i, 0 < π i

/-- The uniform prior has full support. -/
lemma fullSupport_uniform [Nonempty Ω] : FullSupport (FinDist.uniform : FinDist Ω) := fun i => by
  rw [FinDist.uniform_apply]
  have : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  positivity

/-- `P ⪰[d] Q`: `P` is at least as valuable as `Q` in `d` at every (full-support) prior. -/
def RankGE (d : DecisionProblem Ω A) (P : Experiment Ω X) (Q : Experiment Ω Y) : Prop :=
  ∀ π, FullSupport π → value d Q π ≤ value d P π

/-- `P ∼[d] Q`: `P` and `Q` have the same value in `d` at every (full-support) prior. -/
def SameValue (d : DecisionProblem Ω A) (P : Experiment Ω X) (Q : Experiment Ω Y) : Prop :=
  ∀ π, FullSupport π → value d P π = value d Q π

end Comparisons

@[inherit_doc] scoped infix:50 " ⪰ᴮ " => BlackwellGE
@[inherit_doc] scoped infix:50 " ∼ᴮ " => BlackwellEquiv
@[inherit_doc] scoped notation:50 P " ⪰[" d "] " Q:51 => RankGE d P Q
@[inherit_doc] scoped notation:50 P " ∼[" d "] " Q:51 => SameValue d P Q

namespace Experiment

variable [Fintype Ω] [MeasurableSpace X] (P : Experiment Ω X)

/-- The dominating measure `ν_P = ∑ i, P_i`. -/
noncomputable def sumLaw : Measure X := ∑ i, P.law i

/-- The likelihood `b_i(x) = dP_i/dν_P(x)`. -/
noncomputable def likelihood (x : X) (i : Ω) : ℝ := ((P.law i).rnDeriv P.sumLaw x).toReal

open Classical in
/-- The posterior `b(x)` under the uniform prior, as an element of the simplex. On the null set on
which the densities do not add up to one it is defined to be uniform. -/
noncomputable def posterior [Nonempty Ω] (x : X) : FinDist Ω :=
  if hx : (∀ i, 0 ≤ P.likelihood x i) ∧ ∑ i, P.likelihood x i = 1 then ⟨P.likelihood x, hx⟩
  else FinDist.uniform

/-- The distribution `μ_P` of the posterior `b` under the uniform prior. -/
noncomputable def signalDist [Nonempty Ω] : Measure (FinDist Ω) :=
  (Fintype.card Ω : ENNReal)⁻¹ • P.sumLaw.map P.posterior

end Experiment

/-- A decision problem bundled with its action space, a nonempty compact metrizable space on which
the payoff is continuous. Theorems about one decision take a `DecisionProblem Ω A`. This record
serves theorems about sets or lists of decisions whose action spaces may differ. -/
structure CompactDecisionProblem.{u, v} (Ω : Type u) : Type (max u (v + 1)) where
  /-- The action space. -/
  Action : Type v
  [topologicalSpace : TopologicalSpace Action]
  [compactSpace : CompactSpace Action]
  [metrizableSpace : MetrizableSpace Action]
  [measurableSpace : MeasurableSpace Action]
  [borelSpace : BorelSpace Action]
  [nonempty : Nonempty Action]
  /-- The decision problem. -/
  problem : DecisionProblem Ω Action
  [continuous : problem.Continuous]

attribute [instance] CompactDecisionProblem.topologicalSpace CompactDecisionProblem.compactSpace
  CompactDecisionProblem.metrizableSpace CompactDecisionProblem.measurableSpace
  CompactDecisionProblem.borelSpace CompactDecisionProblem.nonempty
  CompactDecisionProblem.continuous

/-- Bundle a decision problem with its action space. -/
@[simps] def DecisionProblem.toCompact {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A] (d : DecisionProblem Ω A)
    [d.Continuous] : CompactDecisionProblem Ω where
  Action := A
  problem := d

end MathEconLib.Information
