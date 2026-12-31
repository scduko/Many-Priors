/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
import EveryPrior

/-!
# API stability pins

These examples check the types of the main declarations and unfold definitions where their
interpretation matters. Applying `@theoremName` checks that the expected mathematical statement
still elaborates. It can miss changes in binder names and implicitness. The client applications
below additionally check selected named arguments, field notation and implicit inference.

If a change breaks a pin, it changes a public statement. Agree on the change first, and update the
pin and the table in `README.md` with it.

For concrete examples see `EveryPriorExamples/MainResults.lean` and `EveryPriorTest/Boundary.lean`.
-/

open MeasureTheory ProbabilityTheory TopologicalSpace
open MathEconLib.Probability MathEconLib.Information
open scoped NNReal Topology

universe u v w uΩ uX uY uA uB uK

/-! ## Definitions -/

section Definitions

variable {Ω : Type u} {A : Type uA} {X : Type uX} {Y : Type uY}

-- A decision problem is a payoff function; an experiment is a family of probability measures.
example : Type uΩ → Type uA → Type (max uΩ uA) := @DecisionProblem

example : (A → Ω → ℝ) → DecisionProblem Ω A := @DecisionProblem.mk Ω A

example : Type uΩ → (X : Type uX) → [MeasurableSpace X] → Type (max uΩ uX) := @Experiment

example : ∀ [MeasurableSpace X] (law : Ω → Measure X) [∀ i, IsProbabilityMeasure (law i)],
    Experiment Ω X :=
  @Experiment.mk Ω X

example : Type uΩ → Type (max uΩ (uA + 1)) := CompactDecisionProblem.{uΩ, uA}

example [TopologicalSpace A] (d : DecisionProblem Ω A) :
    d.Continuous ↔ ∀ i, Continuous fun a => d.payoff a i :=
  ⟨fun h => h.1, fun h => ⟨h⟩⟩

example (d : DecisionProblem Ω A) (i : Ω) :
    d.optimalIn i = {a | ∀ a', d.payoff a' i ≤ d.payoff a i} := rfl

example (d : DecisionProblem Ω A) : d.UniqueOptimal ↔
    ∀ i, ∀ a ∈ d.optimalIn i, ∀ a' ∈ d.optimalIn i, d.payoff a = d.payoff a' := Iff.rfl

example (d : DecisionProblem Ω A) (i j : Ω) :
    d.SameCell i j ↔ (d.optimalIn i ∩ d.optimalIn j).Nonempty := Iff.rfl

example (d : DecisionProblem Ω A) (i : Ω) : d.cell i = {j | d.SameCell i j} := rfl

variable [Fintype Ω]

example (d : DecisionProblem Ω A) (y : Ω → ℝ) :
    d.maxScore y = ⨆ a, ∑ i, y i * d.payoff a i := rfl

example (d : DecisionProblem Ω A) (y : Ω → ℝ) :
    d.loss y = ∑ i, y i * (⨆ a, d.payoff a i) - d.maxScore y := rfl

example (d : DecisionProblem Ω A) :
    d.undecidedBeliefs = {b | ∃ i j, 0 < b i ∧ 0 < b j ∧ ¬ d.SameCell i j} := rfl

example (π : FinDist Ω) : FullSupport π ↔ ∀ i, 0 < π i := Iff.rfl

example [DecidableEq Ω] {d : DecisionProblem Ω A} {S : Finset Ω} {c : Ω → ℝ} :
    d.HasBinaryLoss S c ↔ ∀ y : Ω → ℝ, (∀ i, 0 ≤ y i) →
      d.loss y = min (∑ i ∈ S, c i * y i) (∑ i ∈ Sᶜ, c i * y i) := Iff.rfl

example (𝒟 : Set (CompactDecisionProblem.{u, v} Ω)) (C : Set ℝ) (ψ : (Ω → ℝ) → ℝ) :
    RescaledSum 𝒟 C ψ ↔ ∃ (K : Type) (_ : Fintype K) (c : K → ℝ)
      (d : K → CompactDecisionProblem.{u, v} Ω) (s : K → Ω → ℝ),
      (∀ k, c k ∈ C) ∧ (∀ k, d k ∈ 𝒟) ∧ (∀ k i, 0 < s k i) ∧
        ∀ y, ψ y = ∑ k, c k * (d k).problem.loss fun i => s k i * y i := Iff.rfl

example (𝒟 : Set (CompactDecisionProblem.{u, v} Ω)) (C : Set ℝ) (ℓ : (Ω → ℝ) → ℝ) :
    Approximable 𝒟 C ℓ ↔ ∀ ε > 0, ∃ ψ, RescaledSum 𝒟 C ψ ∧
      ∀ y : Ω → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → |ψ y - ℓ y| ≤ ε := Iff.rfl

variable [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]

example (P : Experiment Ω X) (Q : Experiment Ω Y) :
    P ⪰ᴮ Q ↔ ∃ G : Kernel X Y, IsMarkovKernel G ∧ ∀ i, Q.law i = (P.law i).bind G := Iff.rfl

example (P : Experiment Ω X) (Q : Experiment Ω Y) : P ∼ᴮ Q ↔ P ⪰ᴮ Q ∧ Q ⪰ᴮ P := Iff.rfl

example (d : DecisionProblem Ω A) (P : Experiment Ω X) (π : FinDist Ω) :
    value d P π = ⨆ δ : {δ : X → A // Measurable δ},
      ∑ i, π i * ∫ x, d.payoff (δ.1 x) i ∂P.law i := rfl

-- Rankings and equal values are at every prior with full support.
example (d : DecisionProblem Ω A) (P : Experiment Ω X) (Q : Experiment Ω Y) :
    P ⪰[d] Q ↔ ∀ π, FullSupport π → value d Q π ≤ value d P π := Iff.rfl

example (d : DecisionProblem Ω A) (P : Experiment Ω X) (Q : Experiment Ω Y) :
    P ∼[d] Q ↔ ∀ π, FullSupport π → value d P π = value d Q π := Iff.rfl

-- A change in the chosen version of the posterior on a null set is harmless.
example [Nonempty Ω] (P : Experiment Ω X) :
    ∀ᵐ x ∂(∑ i, P.law i), ∀ j, P.posterior x j =
      ((P.law j).rnDeriv (∑ i, P.law i) x).toReal :=
  P.posterior_eq_likelihood

example [Nonempty Ω] (P : Experiment Ω X) :
    P.signalDist = (Fintype.card Ω : ENNReal)⁻¹ • (∑ i, P.law i).map P.posterior := rfl

example [Nonempty Ω] (Q : Experiment Ω X) : Q.beliefs = {b | Q.signalDist {b} ≠ 0} := rfl

-- The endpoints of the interval in Theorem 1 differ only in the label for a settled decision.
example [Nonempty Ω] [TopologicalSpace A] [CompactSpace A] [Nonempty A] (d : DecisionProblem Ω A)
    [d.Continuous] (P : Experiment Ω X) : upperExperiment d P =
      P.relabel d.measurableSet_undecidedBeliefs fun i => {i} := rfl

example [Nonempty Ω] [TopologicalSpace A] [CompactSpace A] [Nonempty A] (d : DecisionProblem Ω A)
    [d.Continuous] (P : Experiment Ω X) : lowerExperiment d P =
      P.relabel d.measurableSet_undecidedBeliefs fun i => d.cell i := rfl

example [Nonempty Ω] (P : Experiment Ω X) {U : Set (FinDist Ω)} (hU : MeasurableSet U)
    (lab : Ω → Set Ω) (i : Ω) : (P.relabel hU lab).law i =
      ((P.signalDist.restrict U).withDensity fun b => ENNReal.ofReal (Fintype.card Ω * b i)).map
          Sum.inl
        + P.law i (P.posterior ⁻¹' Uᶜ) • Measure.dirac (Sum.inr (lab i)) := rfl

example [Nonempty Ω] [TopologicalSpace A] [CompactSpace A] [Nonempty A] (d : DecisionProblem Ω A)
    [d.Continuous] (P : Experiment Ω X) (i : Ω) :
    settleProb d P i = (P.law i (P.posterior ⁻¹' d.undecidedBeliefsᶜ)).toReal := rfl

example [Nonempty Ω] (P : Experiment Ω X) (i : Ω) :
    P.report.law i = (P.law i).map P.posterior := rfl

example [MeasurableSpace Ω] (i : Ω) : (Experiment.revealing Ω).law i = Measure.dirac i := rfl

example [Nonempty Ω] (μ : Measure (FinDist Ω)) [IsFiniteMeasure μ]
    (hμ : ∀ i, ∫ b, b i ∂μ = 1 / Fintype.card Ω) (i : Ω) :
    (Experiment.ofSignalDist μ hμ).law i =
      μ.withDensity fun b => ENNReal.ofReal (Fintype.card Ω * b i) := rfl

example (P : Experiment Ω X) (lam : Measure X) (g : X → Ω → ℝ) : P.HasDensity lam g ↔
    (∀ i, Measurable fun x => g x i) ∧ (∀ x i, 0 ≤ g x i) ∧
      ∀ i, P.law i = lam.withDensity fun x => ENNReal.ofReal (g x i) :=
  ⟨fun h => ⟨h.measurable, h.nonneg, h.law_eq⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

example {K : Type v} [Fintype K] {B : K → Type uB} (d : ∀ k, DecisionProblem Ω (B k))
    (a : ∀ k, B k) (i : Ω) :
    (DecisionProblem.sum d).payoff a i = ∑ k, (d k).payoff (a k) i := rfl

example (d : DecisionProblem Ω A) (a₁ a₂ : A) (k : Bool) :
    (d.pair a₁ a₂).payoff k = d.payoff (bif k then a₁ else a₂) := rfl

-- The definitions in Appendix A and in Proposition S1.
example [DecidableEq Ω] (f : (Ω → ℝ) → ℝ) (S : Finset Ω) (y : Ω → ℝ) :
    interaction f S y =
      ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * f (Set.indicator ↑T y) := rfl

example (f : (Ω → ℝ) → ℝ) :
    HomogeneousOn f ↔ ∀ t : ℝ, 0 ≤ t → ∀ y ∈ Set.Ici 0, f (t • y) = t * f y := Iff.rfl

example [DecidableEq Ω] (F : (Ω → ℝ) → ℝ) (S : Finset Ω) (β : ℝ) : IsJointKernel F S β ↔
    ContinuousOn F (Set.Ici 0) ∧ HomogeneousOn F ∧
      (∀ y ∈ Set.Ici 0, ∀ i ∈ S, y i = 0 → F y = 0) ∧
      (∀ y ∈ Set.Ici 0, F (Set.indicator ↑S y) = F y) ∧
      ∃ C, 0 ≤ C ∧ ∀ y ∈ Set.Ici 0, ∀ i ∈ S, ∀ j ∈ S, 0 < y j → (∀ l ∈ S, y l ≤ y i) →
        (∀ l ∈ S, y j ≤ y l) → |F y| ≤ C * (y i ^ (1 - β) * y j ^ β) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

example [DecidableEq Ω] (S : Finset Ω) (k : Ω) (μ : Measure (FinDist Ω)) :
    ratioLaw S k μ = ((μ.restrict {b | ∀ i ∈ S, 0 < b i}).withDensity
      fun b => ENNReal.ofReal (b k)).map
        fun b (i : {i // i ∈ S.erase k}) => Real.log (b i / b k) := rfl

example [DecidableEq Ω] (S : Finset Ω) (k : Ω) (μ : Measure (FinDist Ω)) :
    likelihoodRatioLaw S k μ = ((μ.restrict {b | ∀ i ∈ S, 0 < b i}).withDensity
      fun b => ENNReal.ofReal (b k)).map
        fun b (i : {i // i ∈ S.erase k}) => b i / b k := rfl

example [Nonempty Ω] (v : FinDist Ω → ℝ) (P : Experiment Ω X) (π : FinDist Ω) :
    posteriorValue v P π =
      Fintype.card Ω * ∫ b, homExt v (fun i => π i * b i) ∂P.signalDist := rfl

example [Nonempty Ω] (v : FinDist Ω → ℝ) (P : Experiment Ω X) (Q : Experiment Ω Y) :
    SamePosteriorValue v P Q ↔
      ∀ π, FullSupport π → posteriorValue v P π = posteriorValue v Q π := Iff.rfl

example [Nonempty Ω] (v : FinDist Ω → ℝ) (y : Ω → ℝ) :
    homExt v y = (∑ i, y i) * v (normalize y) := rfl

example [Nonempty Ω] {y : Ω → ℝ} (hy : y ∈ Set.Ici 0) (h : 0 < ∑ i, y i) (i : Ω) :
    normalize y i = y i / ∑ j, y j :=
  normalize_apply hy h i

example [Nonempty Ω] [DecidableEq Ω] (v : FinDist Ω → ℝ) :
    jointSets v = {S | 2 ≤ S.card ∧ ∃ y ∈ Set.Ici 0, interaction (homExt v) S y ≠ 0} := rfl

example (v : FinDist Ω → ℝ) : IsRegularPayoff v ↔ ∃ β : ℝ≥0,
    1 - 1 / (Fintype.card Ω : ℝ) < β ∧ β ≤ 1 ∧ ∃ C : ℝ≥0, HolderWith C β v := Iff.rfl

example (b : FinDist Ω) : logScore b = ∑ i, b i * Real.log (b i) := rfl

example [Nonempty Ω] (P : Experiment Ω X) (π : FinDist Ω) :
    mutualInformation P π = posteriorValue logScore P π - logScore π := rfl

-- The definitions in Section S.3.
example (P : Experiment Ω X) (R : ℝ) : P.RatioBounded R ↔
    ∀ᵐ x ∂∑ i, P.law i, ∀ i j, P.likelihood x i ≤ R * P.likelihood x j := Iff.rfl

example [LinearOrder Ω] (P : Experiment Ω X) : P.MonotoneLikelihood ↔
    ∃ φ : X → ℝ, Measurable φ ∧ ∃ S : Set X, (∀ᵐ x ∂∑ i, P.law i, x ∈ S) ∧
      ∀ x ∈ S, ∀ x' ∈ S, φ x ≤ φ x' → ∀ i j, i < j →
        P.likelihood x' i * P.likelihood x j ≤ P.likelihood x i * P.likelihood x' j := Iff.rfl

example [LinearOrder Ω] [LT A] (g : DecisionProblem Ω A) : g.IsMonotone ↔
    ∀ a a', a < a' → ∀ i j, i < j → g.payoff a i ≤ g.payoff a' i →
      g.payoff a j ≤ g.payoff a' j := Iff.rfl

example [DecidableEq Ω] (d : DecisionProblem Ω A) (i j : Ω) : d.IsDichotomy i j ↔
    ∃ c > 0, ∃ c' > 0, ∀ y y' : ℝ, 0 ≤ y → 0 ≤ y' →
      d.loss (Pi.single i y + Pi.single j y') = min (c * y) (c' * y') := Iff.rfl

example [DecidableEq Ω] (g : DecisionProblem Ω A) (S : Finset Ω) : g.Divides S ↔
    ∃ a₁ a₂ : A, (∀ a, a = a₁ ∨ a = a₂) ∧ (∀ i ∈ S, g.payoff a₂ i < g.payoff a₁ i) ∧
      ∀ i ∉ S, g.payoff a₁ i < g.payoff a₂ i := Iff.rfl

-- The definitions in Section S.4.
example (d : DecisionProblem Ω A) (a₀ a₁ : A) (i : Ω) :
    payoffGain d a₀ a₁ i = d.payoff a₁ i - d.payoff a₀ i := rfl

example [Nonempty Ω] (d : DecisionProblem Ω A) (a₀ a₁ : A) (P : Experiment Ω X) (p : FinDist Ω) :
    choiceProb d a₀ a₁ P p = ∑ i, p i * (P.law i).real
      {x | d.score (fun i => p i * P.posterior x i) a₀
        < d.score (fun i => p i * P.posterior x i) a₁} := rfl

example (η : Ω → ℝ) (π : FinDist Ω) (t : ℝ) (i : Ω) : pathPrior η π t i =
    π i * Real.exp (t / η i) / ∑ j, π j * Real.exp (t / η j) := rfl

end Definitions

-- The definitions in Section S.2, for states that need not be finite.
section CompactStates

variable {Ω : Type u} {A : Type uA} {X : Type uX} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [TopologicalSpace A] [MeasurableSpace A] [MeasurableSpace X]

example (d : DecisionProblem Ω A) (P : Experiment Ω X) (m : Measure Ω) :
    bayesValue d P m = ⨆ δ : {δ : X → A // Measurable δ},
      ∫ ω, ∫ x, d.payoff (δ.1 x) ω ∂P.law ω ∂m := rfl

example (d : DecisionProblem Ω A) :
    d.JointlyContinuous ↔ Continuous fun z : A × Ω => d.payoff z.1 z.2 :=
  ⟨fun h => h.1, fun h => ⟨h⟩⟩

example (P : Experiment Ω X) : P.TVContinuous ↔ ∀ ω,
    Filter.Tendsto (fun ω' => tvDist (P.law ω') (P.law ω)) (𝓝 ω) (𝓝 0) :=
  ⟨fun h => h.1, fun h => ⟨h⟩⟩

end CompactStates

/-! ## Client applications -/

section Applications

variable {Ω : Type u} {A : Type uA} {X : Type uX} {Y : Type uY}
  [Fintype Ω] [Nonempty Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A] {d : DecisionProblem Ω A} [d.Continuous]
  {P : Experiment Ω X} {Q : Experiment Ω Y}

example : Continuous (value d P) := continuous_value (P := P) (d := d)

example (h : P ∼[d] Q) (π : FinDist Ω) : value d P π = value d Q π :=
  h.value_eq (π := π)

example (h : P ∼[d] Q) (π : FinDist Ω) :
    posteriorValue (fun b => d.maxScore b) P π = posteriorValue (fun b => d.maxScore b) Q π :=
  ((samePosteriorValue_maxScore_iff d P Q).2 h).posteriorValue_eq
    (isRegularPayoff_maxScore d).continuous π

example [StandardBorelSpace X] [StandardBorelSpace Y] (hd : d.UniqueOptimal) (h : P ∼[d] Q) :
    upperExperiment d P ⪰ᴮ Q ∧ Q ⪰ᴮ lowerExperiment d P :=
  ((sameValue_tfae (d := d) hd (P := P) (Q := Q)).out 1 3).1 h

end Applications

/-! ## The model (Section 2) -/

example : ∀ {Ω : Type uΩ} {X : Type uX} {A : Type uA} [Fintype Ω] [MeasurableSpace X]
    [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] (d : DecisionProblem Ω A) [d.Continuous] (P : Experiment Ω X) (π : FinDist Ω),
    ∃ δ : X → A, Measurable δ ∧ value d P π = ∑ i, π i * rulePayoff d P δ i :=
  @exists_isMaxOn_rule

example : ∀ {Ω : Type uΩ} {X : Type uX} {A : Type uA} [Fintype Ω] [MeasurableSpace X]
    [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] (d : DecisionProblem Ω A) [d.Continuous] {P : Experiment Ω X} {lam : Measure X}
    {g : X → Ω → ℝ} (_ : P.HasDensity lam g) (π : FinDist Ω),
    value d P π = ∫ x, d.maxScore (fun i => π i * g x i) ∂lam :=
  @value_eq_integral

example : ∀ {Ω : Type uΩ} {A : Type uA} {X : Type uX} [MeasurableSpace X] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype Ω] [TopologicalSpace A] [CompactSpace A]
    [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A] {d : DecisionProblem Ω A}
    [d.Continuous] {C : ℝ} (_ : ∀ a i, d.payoff a i ≤ C) (P : Experiment Ω X) (π : FinDist Ω),
    bayesRisk (fun i a => ENNReal.ofReal (C - d.payoff a i)) P.toKernel π.toMeasure
      = ENNReal.ofReal (C - value d P π) :=
  @bayesRisk_toKernel

example : ∀ {Ω : Type uΩ} {X : Type uX} {A : Type uA} [Fintype Ω] [MeasurableSpace X]
    [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] (d : DecisionProblem Ω A) [d.Continuous] [Nonempty Ω] (P : Experiment Ω X)
    (π : FinDist Ω),
    value d P π = Fintype.card Ω * ∫ b, d.maxScore (fun i => π i * b i) ∂P.signalDist :=
  @value_eq_signalDist

example : ∀ {Ω : Type uΩ} {X : Type uX} {A : Type uA} [Fintype Ω] [MeasurableSpace X]
    [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] (d : DecisionProblem Ω A) [d.Continuous] [Nonempty Ω] (P : Experiment Ω X)
    (π : FinDist Ω),
    value d P π = ∑ i, π i * d.bestPayoff i
      - Fintype.card Ω * ∫ b, d.loss (fun i => π i * b i) ∂P.signalDist :=
  @value_eq_sub_loss_signalDist

example : ∀ {Ω : Type uΩ} {X : Type uX} [Fintype Ω] [MeasurableSpace X] [Nonempty Ω]
    (P : Experiment Ω X) (i : Ω),
    ∫ b, b i ∂P.signalDist = 1 / Fintype.card Ω :=
  @integral_signalDist

example : ∀ {Ω : Type uΩ} [Fintype Ω] [Nonempty Ω] (μ : Measure (FinDist Ω)) [IsFiniteMeasure μ]
    (hμ : ∀ i, ∫ b, b i ∂μ = 1 / Fintype.card Ω),
    (Experiment.ofSignalDist μ hμ).signalDist = μ :=
  @Experiment.signalDist_ofSignalDist

example : ∀ {Ω : Type uΩ} {X : Type uX} [MeasurableSpace X] [Fintype Ω] [Nonempty Ω]
    (P : Experiment Ω X) [StandardBorelSpace X],
    P ∼ᴮ P.report :=
  @Experiment.blackwellEquiv_report

example : ∀ {Ω : Type u} {X : Type uX} {Y : Type uY} [Fintype Ω] [Nonempty Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {P : Experiment Ω X}
    {Q : Experiment Ω Y},
    P.signalDist = Q.signalDist ↔ P ∼ᴮ Q :=
  @signalDist_eq_iff_blackwellEquiv

example : ∀ {Ω : Type uΩ} {X : Type uX} {Y : Type uY} {A : Type uA} [MeasurableSpace X]
    [MeasurableSpace Y] {P : Experiment Ω X} {Q : Experiment Ω Y} [Fintype Ω] [TopologicalSpace A]
    [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    (_ : P ⪰ᴮ Q) (d : DecisionProblem Ω A) [d.Continuous] (π : FinDist Ω),
    value d Q π ≤ value d P π :=
  @BlackwellGE.value_le

example : ∀ {Ω : Type u} [Fintype Ω] {A : Type uA} {X : Type uX} {Y : Type uY} [TopologicalSpace A]
    [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Ω] {P : Experiment Ω X} {Q : Experiment Ω Y}
    {d : DecisionProblem Ω A} [d.Continuous] (_ : P ⪰[d] Q) (π : FinDist Ω),
    value d Q π ≤ value d P π :=
  @RankGE.value_le

example : ∀ {Ω : Type uΩ} {X : Type uX} {Y : Type uY} {A : Type uA} [Fintype Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] [Nonempty Ω] {d : DecisionProblem Ω A}
    [d.Continuous] {P : Experiment Ω X} {Q : Experiment Ω Y} (_ : P ∼[d] Q) (π : FinDist Ω),
    value d P π = value d Q π :=
  @SameValue.value_eq

example : ∀ {Ω : Type u} {X : Type uX} {Y : Type uY} [Fintype Ω] [Nonempty Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y] {P : Experiment Ω X}
    {Q : Experiment Ω Y},
    P ⪰ᴮ Q ↔ ∀ d : CompactDecisionProblem.{u, u} Ω, P ⪰[d.problem] Q :=
  @blackwellGE_iff

example : ∀ {Ω : Type u} {X : Type uX} {Y : Type uY} [Fintype Ω] [Nonempty Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y] {P : Experiment Ω X}
    {Q : Experiment Ω Y} {π₀ : FinDist Ω} (_ : FullSupport π₀),
    P ⪰ᴮ Q ↔ ∀ d : CompactDecisionProblem.{u, u} Ω,
      value d.problem Q π₀ ≤ value d.problem P π₀ :=
  @blackwellGE_iff_forall_value_le

/-! ## Theorem 1 (Section 3) -/

example : ∀ {Ω : Type uΩ} {A : Type uA} [Fintype Ω] [TopologicalSpace A] [CompactSpace A]
    [Nonempty A] {d : DecisionProblem Ω A} [d.Continuous] (_ : d.UniqueOptimal) {b : FinDist Ω},
    b ∉ d.undecidedBeliefs ↔
      ∃ a, ∀ π : FinDist Ω, FullSupport π → a ∈ d.optimal fun i => π i * b i :=
  @DecisionProblem.UniqueOptimal.notMem_undecidedBeliefs_iff

example : ∀ {Ω : Type uΩ} {X : Type uX} {A : Type uA} [Fintype Ω] [Nonempty Ω] [MeasurableSpace X]
    {d : DecisionProblem Ω A} {P : Experiment Ω X} (i : Ω),
    settleProb d P i = 1 - Fintype.card Ω * ∫ b in d.undecidedBeliefs, b i ∂P.signalDist :=
  @settleProb_eq

example : ∀ {Ω : Type uΩ} {X : Type uX} {Y : Type uY} {A : Type uA} [Fintype Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [TopologicalSpace A]
    [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    [Nonempty Ω] {d : DecisionProblem Ω A} [d.Continuous] (_ : d.UniqueOptimal)
    (P : Experiment Ω X) (Q : Experiment Ω Y),
    [P ∼[d] Q,
      P.signalDist.restrict d.undecidedBeliefs = Q.signalDist.restrict d.undecidedBeliefs,
      upperExperiment d P ⪰ᴮ Q ∧ Q ⪰ᴮ lowerExperiment d P].TFAE :=
  @sameValue_tfae

example : ∀ {Ω : Type u} {X : Type uX} {A : Type uA} [Fintype Ω] [Nonempty Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {d : DecisionProblem Ω A} [d.Continuous] (_ : d.UniqueOptimal) (P : Experiment Ω X),
    (∀ (Y Z : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
      [StandardBorelSpace Z] (Q : Experiment Ω Y) (R : Experiment Ω Z),
      upperExperiment d P ⪰ᴮ Q → Q ⪰ᴮ lowerExperiment d P →
      upperExperiment d P ⪰ᴮ R → R ⪰ᴮ lowerExperiment d P → Q ∼ᴮ R) ↔
      ∀ i j, d.SameCell i j → 0 < settleProb d P i → 0 < settleProb d P j → i = j :=
  @forall_between_blackwellEquiv_iff

example : ∀ {Ω : Type u} {X : Type uX} {Y : Type uY} {A : Type uA} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] {d : DecisionProblem Ω A} [d.Continuous] {P : Experiment Ω X} {Q : Experiment Ω Y},
    d.UniqueOptimal → (∀ i j, d.SameCell i j → i = j) → P ∼[d] Q → P ∼ᴮ Q :=
  @SameValue.blackwellEquiv

example : ∀ {Ω : Type uΩ} {X : Type uX} {Y : Type uY} {A : Type uA} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] {d : DecisionProblem Ω A} [d.Continuous] {P : Experiment Ω X} {Q : Experiment Ω Y}
    (_ : d.UniqueOptimal) {i₀ j₀ : Ω},
    ¬ d.SameCell i₀ j₀ → (∀ i j, P.law i ≪ P.law j) → P ∼[d] Q → P ∼ᴮ Q :=
  @SameValue.blackwellEquiv_of_absolutelyContinuous

/-! ## Bounds on value, Corollary 1, Example 1 and Remark 1 (Section 3.1) -/

example : ∀ {Ω : Type u} {X : Type uX} {A : Type uA} {B : Type uB} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace X] [StandardBorelSpace X] [TopologicalSpace A] [CompactSpace A]
    [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A] [TopologicalSpace B]
    [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty B]
    {d : DecisionProblem Ω A} [d.Continuous] (_ : d.UniqueOptimal) (g : DecisionProblem Ω B)
    [g.Continuous] (P : Experiment Ω X) (ρ : FinDist Ω),
    {v | ∃ (Y : Type u) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Experiment Ω Y),
        Q ∼[d] P ∧ v = value g Q ρ}
      = Set.Icc (value g (lowerExperiment d P) ρ) (value g (upperExperiment d P) ρ) :=
  @setOf_value_eq_Icc

open Classical in
example : ∀ {Ω : Type uΩ} {X : Type uX} {A : Type uA} {B : Type uB} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace X] [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B]
    [MeasurableSpace B] [BorelSpace B] [Nonempty B] {d : DecisionProblem Ω A} {P : Experiment Ω X}
    [TopologicalSpace A] [CompactSpace A] [Nonempty A] [d.Continuous] (_ : d.UniqueOptimal)
    (g : DecisionProblem Ω B) [g.Continuous] (ρ : FinDist Ω),
    value g (upperExperiment d P) ρ - value g (lowerExperiment d P) ρ
      = ∑ C ∈ d.cells, g.loss fun i => if i ∈ C then ρ i * settleProb d P i else 0 :=
  @value_upperExperiment_sub_value_lowerExperiment

example : ∀ {Ω : Type uΩ} {X : Type uX} {A : Type uA} {B : Type uB} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace X] [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B]
    [MeasurableSpace B] [BorelSpace B] [Nonempty B] {d : DecisionProblem Ω A} {P : Experiment Ω X}
    [TopologicalSpace A] [CompactSpace A] [Nonempty A] [d.Continuous] (_ : d.UniqueOptimal)
    (g : DecisionProblem Ω B) [g.Continuous] (ρ : FinDist Ω),
    value g (upperExperiment d P) ρ = value g (lowerExperiment d P) ρ ↔
      ∀ i, ∃ a, ∀ j ∈ d.cell i, 0 < ρ j * settleProb d P j → a ∈ g.optimalIn j :=
  @value_upperExperiment_eq_value_lowerExperiment_iff

example : ∀ {Ω : Type u} {A : Type uA} {B : Type uB} [Fintype Ω] [Nonempty Ω] [TopologicalSpace A]
    [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B]
    [Nonempty B] {d : DecisionProblem Ω A} [d.Continuous] (_ : d.UniqueOptimal)
    (g : DecisionProblem Ω B) [g.Continuous],
    (∀ (X Y : Type u) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y), P ∼[d] Q → P ∼[g] Q) ↔
      ∀ i, ∃ a, ∀ j ∈ d.cell i, a ∈ g.optimalIn j :=
  @sameValue_transfer_iff

example : ∀ {Ω : Type u} {A : Type uA} {B : Type uB} [Fintype Ω] [Nonempty Ω] [TopologicalSpace A]
    [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B]
    [Nonempty B] {d : DecisionProblem Ω A} [d.Continuous] {g : DecisionProblem Ω B} [g.Continuous]
    (_ : d.UniqueOptimal) (_ : g.UniqueOptimal),
    (∀ (X Y : Type u) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y), P ∼[d] Q → P ∼[g] Q) ↔
      ∀ i j, d.SameCell i j → g.SameCell i j :=
  @sameValue_transfer_iff_refines

example : ∀ {Ω : Type u} {X : Type uX} {A : Type uA} [Fintype Ω] [Nonempty Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {d : DecisionProblem Ω A} [d.Continuous]
    (_ : d.UniqueOptimal) {cost : ∀ {Y : Type u} [MeasurableSpace Y], Experiment Ω Y → ℝ}
    (_ : ∀ (Y Z : Type u) [MeasurableSpace Y] [MeasurableSpace Z] (Q : Experiment Ω Y)
      (R : Experiment Ω Z), Q ⪰ᴮ R → cost R ≤ cost Q)
    (P : Experiment Ω X),
    IsLeast {c | ∃ (Y : Type u) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
      (Q : Experiment Ω Y), Q ∼[d] P ∧ c = cost Q} (cost (lowerExperiment d P)) :=
  @isLeast_cost_lowerExperiment

example : ∀ {Ω : Type u} {X : Type uX} {Y : Type uY} [Fintype Ω] [Nonempty Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {K : Type uK} [Fintype K]
    {A : K → Type uA} [(k : K) → TopologicalSpace (A k)] [∀ (k : K), CompactSpace (A k)]
    [∀ (k : K), MetrizableSpace (A k)] [(k : K) → MeasurableSpace (A k)]
    [∀ (k : K), BorelSpace (A k)] [∀ (k : K), Nonempty (A k)]
    {ds : (k : K) → DecisionProblem Ω (A k)} [∀ (k : K), (ds k).Continuous]
    (_ : ∀ k, (ds k).UniqueOptimal) (P : Experiment Ω X) (Q : Experiment Ω Y),
    P ∼[DecisionProblem.sum ds] Q ↔ ∀ k, P ∼[ds k] Q :=
  @sameValue_sum_iff

example : ∀ {Ω : Type u} [Fintype Ω] [Nonempty Ω] {k r : ℕ} (_ : 0 < r),
    (∃ D : Fin k → DecisionProblem Ω (Fin r), (∀ j, (D j).UniqueOptimal) ∧
      ∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
        [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
        (∀ j, P ∼[D j] Q) → P ∼ᴮ Q) ↔ Fintype.card Ω ≤ r ^ k :=
  @exists_identify_iff

/-! ## Theorem 2 (Section 4.1) -/

example : ∀ {Ω : Type u} {B : Type uB} [Fintype Ω] [TopologicalSpace B] [CompactSpace B]
    [Nonempty B] [DecidableEq Ω] {g : DecisionProblem Ω B} [g.Continuous] (_ : ENat.card B ≤ 2)
    (_ : g.UniqueOptimal) {S : Finset Ω},
    S.Nonempty → Sᶜ.Nonempty → (∀ i j, g.SameCell i j ↔ (i ∈ S ↔ j ∈ S)) →
    ∃ c : Ω → ℝ, (∀ i, 0 < c i) ∧ g.HasBinaryLoss S c :=
  @DecisionProblem.exists_hasBinaryLoss

example : ∀ {Ω : Type u} {A : Type uA} [Fintype Ω] [TopologicalSpace A] [CompactSpace A]
    [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A] [DecidableEq Ω]
    {d : DecisionProblem Ω A} [d.Continuous] {S : Finset Ω} {c : Ω → ℝ},
    d.HasBinaryLoss S c → S.Nonempty → Sᶜ.Nonempty → (∀ i, 0 < c i) →
    ∃ a₁ a₂ : A, ∀ {X : Type*} [MeasurableSpace X] (P : Experiment Ω X) (π : FinDist Ω),
      value (d.pair a₁ a₂) P π = value d P π :=
  @DecisionProblem.HasBinaryLoss.exists_pair

example : ∀ {Ω : Type u} {B : Type uB} [Fintype Ω] [DecidableEq Ω] [TopologicalSpace B]
    [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty B]
    {𝒟 : Set (CompactDecisionProblem Ω)} (_ : 𝒟.Finite) {g : DecisionProblem Ω B} [g.Continuous]
    (_ : ENat.card B ≤ 2) (_ : g.UniqueOptimal) {S : Finset Ω} (_ : S.Nonempty) (_ : Sᶜ.Nonempty)
    (_ : ∀ i j, g.SameCell i j ↔ (i ∈ S ↔ j ∈ S)),
    (∀ (X Y : Type w) [MeasurableSpace X] [MeasurableSpace Y] (P : Experiment Ω X)
      (Q : Experiment Ω Y), (∀ d ∈ 𝒟, P ⪰[d.problem] Q) → P ⪰[g] Q) ↔
      ∃ d ∈ 𝒟, ∃ c : Ω → ℝ, (∀ i, 0 < c i) ∧ d.problem.HasBinaryLoss S c :=
  @rankGE_imp_binary_iff

example : ∀ {Ω : Type u} {B : Type uB} [Fintype Ω] [DecidableEq Ω] [TopologicalSpace B]
    [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty B]
    {𝒟 : Set (CompactDecisionProblem Ω)} (_ : 𝒟.Finite) {g : DecisionProblem Ω B} [g.Continuous]
    (_ : ENat.card B ≤ 2) (_ : g.UniqueOptimal) {S : Finset Ω},
    S.Nonempty → Sᶜ.Nonempty → (∀ i j, g.SameCell i j ↔ (i ∈ S ↔ j ∈ S)) →
    (¬ ∃ d ∈ 𝒟, ∃ c : Ω → ℝ, (∀ i, 0 < c i) ∧ d.problem.HasBinaryLoss S c) →
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)),
      (∀ d ∈ 𝒟, P ⪰[d.problem] Q) ∧ ¬ P ⪰[g] Q :=
  @exists_finite_reversal_binary

example : ∀ {Ω : Type u} [Fintype Ω] (_ : 3 ≤ Fintype.card Ω)
    {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (_ : 𝒟.Finite) (K : ℕ),
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)),
      (∀ d ∈ 𝒟, P ⪰[d.problem] Q) ∧
      (∀ g : CompactDecisionProblem.{u, v} Ω, ENat.card g.Action ≤ K → P ⪰[g.problem] Q) ∧
      ¬ P ⪰ᴮ Q :=
  @exists_rankGE_not_blackwellGE

example : ∀ {Ω : Type u} {X : Type uX} {Y : Type uY} [Fintype Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Ω] {P : Experiment Ω X} {Q : Experiment Ω Y}
    [StandardBorelSpace X] [Finite Y] [MeasurableSingletonClass Y],
    Q.beliefs.ncard ≤ 2 →
    (∀ d : CompactDecisionProblem.{u, u} Ω, ENat.card d.Action ≤ 2 → P ⪰[d.problem] Q) → P ⪰ᴮ Q :=
  @blackwellGE_of_binary

example : ∀ {Ω : Type u} {Y : Type uY} [Fintype Ω] [MeasurableSpace Y] [Nonempty Ω]
    (_ : 3 ≤ Fintype.card Ω) {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (_ : 𝒟.Finite)
    (Q : Experiment Ω Y) [Finite Y] [MeasurableSingletonClass Y],
    (∀ x i, Q.law i {x} ≠ 0) → 3 ≤ Q.beliefs.ncard →
    ∃ (n : ℕ) (P : Experiment Ω (Fin n)), (∀ d ∈ 𝒟, P ⪰[d.problem] Q) ∧
      (∀ g : CompactDecisionProblem.{u, v} Ω, ENat.card g.Action < Q.beliefs.ncard →
        P ⪰[g.problem] Q) ∧ ¬ P ⪰ᴮ Q :=
  @exists_better_not_blackwellGE

example : ∀ {Ω : Type u} {X : Type uX} {Y : Type uY} [Fintype Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Ω] {P : Experiment Ω X} {Q : Experiment Ω Y}
    [StandardBorelSpace X] [Finite Y] [MeasurableSingletonClass Y],
    (∀ d : CompactDecisionProblem.{u, u} Ω, ENat.card d.Action ≤ Q.beliefs.ncard →
      P ⪰[d.problem] Q) →
    P ⪰ᴮ Q :=
  @blackwellGE_of_forall_card_le_ncard

example : ∀ {Ω : Type uΩ} {X : Type uX} {A : Type uA} [Fintype Ω] [MeasurableSpace X]
    [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Nonempty Ω]
    [StandardBorelSpace X] {d : DecisionProblem Ω A} [d.Continuous] {P : Experiment Ω X},
    d.UniqueOptimal → (∀ i j, d.SameCell i j → i = j) → P ⪰[d] Experiment.revealing Ω →
    P ⪰ᴮ Experiment.revealing Ω :=
  @blackwellGE_revealing_of_rankGE

/-! ## Strict rankings (after Theorem 2) -/

example : ∀ {Ω : Type u} {B : Type uB} [Fintype Ω] [TopologicalSpace B] [CompactSpace B]
    [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [DecidableEq Ω]
    {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (_ : 𝒟.Finite) {g : DecisionProblem Ω B}
    [g.Continuous] (_ : ENat.card B ≤ 2) (_ : g.UniqueOptimal) {S : Finset Ω},
    S.Nonempty → Sᶜ.Nonempty → (∀ i j, g.SameCell i j ↔ (i ∈ S ↔ j ∈ S)) →
    (¬ ∃ d ∈ 𝒟, ∃ c : Ω → ℝ, (∀ i, 0 < c i) ∧ d.problem.HasBinaryLoss S c) →
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)), n ≤ 2 ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ d ∈ 𝒟, ∀ π : FinDist Ω,
          ε * d.problem.loss π ≤ value d.problem P π - value d.problem Q π) ∧
        ¬ P ⪰[g] Q :=
  @exists_finite_reversal_binary_with_margin

example : ∀ {Ω : Type u} [Fintype Ω] (_ : 3 ≤ Fintype.card Ω)
    {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (_ : 𝒟.Finite) (K : ℕ),
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)) (ε : ℝ), 0 < ε ∧
      (∀ d ∈ 𝒟, ∀ π : FinDist Ω,
        ε * d.problem.loss π ≤ value d.problem P π - value d.problem Q π) ∧
      (∀ g : CompactDecisionProblem.{u, v} Ω, ENat.card g.Action ≤ K →
        ∀ π : FinDist Ω, ε * g.problem.loss π ≤ value g.problem P π - value g.problem Q π) ∧
      ¬ P ⪰ᴮ Q :=
  @exists_rankGE_not_blackwellGE_with_margin

example : ∀ {Ω : Type u} {Y : Type uY} [Fintype Ω] [MeasurableSpace Y] (_ : 3 ≤ Fintype.card Ω)
    [Nonempty Ω] {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (_ : 𝒟.Finite) (Q : Experiment Ω Y)
    [Finite Y] [MeasurableSingletonClass Y],
    (∀ x i, Q.law i {x} ≠ 0) → 3 ≤ Q.beliefs.ncard →
    ∃ (n : ℕ) (P : Experiment Ω (Fin n)) (ε : ℝ), 0 < ε ∧
      (∀ d ∈ 𝒟, ∀ π : FinDist Ω,
        ε * d.problem.loss π ≤ value d.problem P π - value d.problem Q π) ∧
      (∀ g : CompactDecisionProblem.{u, v} Ω, ENat.card g.Action < Q.beliefs.ncard →
        ∀ π : FinDist Ω, ε * g.problem.loss π ≤ value g.problem P π - value g.problem Q π) ∧
      ¬ P ⪰ᴮ Q :=
  @exists_better_not_blackwellGE_with_margin

example : ∀ {Ω : Type u} {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] [Nonempty Ω] {P : Experiment Ω X}
    {Q : Experiment Ω Y} {d : DecisionProblem Ω A} [d.Continuous] {π : FinDist Ω} {ε : ℝ}
    (_ : 0 < ε) (_ : ε * d.loss π ≤ value d P π - value d Q π),
    value d Q π < value d P π ↔ ¬ ∃ a, ∀ i, 0 < π i → a ∈ d.optimalIn i :=
  @value_lt_iff_of_loss_bound

/-! ## Corollary 2 and Remark 4 -/

example : ∀ {Ω : Type u} [Fintype Ω] [Nonempty Ω],
    IsLeast {k : ℕ | ∃ D : Fin k → DecisionProblem Ω Bool,
      ∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
        [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
        (∀ j, P ∼[D j] Q) → P ∼ᴮ Q}
      (Nat.clog 2 (Fintype.card Ω)) :=
  @isLeast_card_identify

example : ∀ {Ω : Type u} [Fintype Ω] [Nonempty Ω],
    IsLeast {k : ℕ | ∃ D : Fin k → DecisionProblem Ω Bool,
      ∀ (X Y : Type w) [MeasurableSpace X] [MeasurableSpace Y] (P : Experiment Ω X)
        (Q : Experiment Ω Y), (∀ j, P ⪰[D j] Q) → ∀ g : DecisionProblem Ω Bool, P ⪰[g] Q}
      (2 ^ (Fintype.card Ω - 1) - 1) :=
  @isLeast_card_rank_binary

example : ∀ {Ω : Type u} [Fintype Ω] [Nonempty Ω],
    IsLeast {k : ℕ | ∃ D : Fin k → CompactDecisionProblem.{u, 0} Ω,
      ∀ (X Y : Type w) [MeasurableSpace X] [MeasurableSpace Y] (P : Experiment Ω X)
        (Q : Experiment Ω Y), (∀ j, P ⪰[(D j).problem] Q) →
        ∀ g : DecisionProblem Ω Bool, P ⪰[g] Q}
      (2 ^ (Fintype.card Ω - 1) - 1) :=
  @isLeast_card_rank

example : ∀ {Ω : Type u} [Fintype Ω] [Nonempty Ω],
    IsLeast {k : ℕ | ∃ D : Fin k → CompactDecisionProblem.{u, 0} Ω,
        ∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
          [MeasurableSingletonClass Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
          ENat.card Y ≤ 2 → (∀ j, P ⪰[(D j).problem] Q) → P ⪰ᴮ Q}
      (2 ^ (Fintype.card Ω - 1) - 1) :=
  @isLeast_card_blackwell_two_signals

example : ∀ {Ω : Type u} [Fintype Ω] [DecidableEq Ω] (_ : Fintype.card Ω = 2) (i₀ : Ω)
    {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (_ : 𝒟.Finite),
    (∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
      (∀ d ∈ 𝒟, P ⪰[d.problem] Q) → P ⪰ᴮ Q) ↔
      ∃ d ∈ 𝒟, ∃ c : Ω → ℝ, (∀ i, 0 < c i) ∧ d.problem.HasBinaryLoss {i₀} c :=
  @blackwell_iff_of_card_eq_two

example : ∀ {Ω : Type uΩ} {A : Type uA} [Fintype Ω] [TopologicalSpace A] (d : DecisionProblem Ω A)
    [d.Continuous] [CompactSpace A] [Nonempty A],
    ConcaveOn ℝ Set.univ d.loss :=
  @DecisionProblem.concaveOn_loss

/-! ## Proposition 1 (Section 4.2) -/

example : ∀ {Ω : Type u} [Fintype Ω] [Nonempty Ω] {B : Type uB} [TopologicalSpace B]
    [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty B]
    (𝒟 : Set (CompactDecisionProblem Ω)) (g : DecisionProblem Ω B) [g.Continuous],
    (∀ (X Y : Type u) [MeasurableSpace X] [MeasurableSpace Y] (P : Experiment Ω X)
      (Q : Experiment Ω Y), (∀ d ∈ 𝒟, P ∼[d.problem] Q) → P ∼[g] Q) ↔
    Approximable 𝒟 Set.univ g.loss :=
  @sameValue_imp_iff_approximable

example : ∀ {Ω : Type u} [Fintype Ω] [Nonempty Ω] {B : Type uB} [TopologicalSpace B]
    [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty B]
    (𝒟 : Set (CompactDecisionProblem Ω)) (g : DecisionProblem Ω B) [g.Continuous],
    (∀ (X Y : Type w) [MeasurableSpace X] [MeasurableSpace Y] (P : Experiment Ω X)
      (Q : Experiment Ω Y), (∀ d ∈ 𝒟, P ⪰[d.problem] Q) → P ⪰[g] Q) ↔
      Approximable 𝒟 (Set.Ici 0) g.loss :=
  @rankGE_imp_iff_approximable

example : ∀ {Ω : Type u} [Fintype Ω] [Nonempty Ω] {B : Type uB} [TopologicalSpace B]
    [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty B]
    {𝒟 : Set (CompactDecisionProblem Ω)} {g : DecisionProblem Ω B} [g.Continuous],
    ¬ Approximable 𝒟 (Set.Ici 0) g.loss →
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)),
      (∀ d ∈ 𝒟, P ⪰[d.problem] Q) ∧ ¬ P ⪰[g] Q :=
  @exists_finite_reversal

/-! ## Lemmas 1 and 2 (Appendix A) -/

example : ∀ {Ω : Type uΩ} [DecidableEq Ω] {A : Type uA} [Fintype Ω] [TopologicalSpace A]
    [CompactSpace A] [MetrizableSpace A] [Nonempty A] {d : DecisionProblem Ω A} [d.Continuous]
    (_ : d.UniqueOptimal) {S : Finset Ω} (_ : 2 ≤ S.card),
    (∃ y : Ω → ℝ, (∀ i, 0 ≤ y i) ∧ interaction d.loss S y ≠ 0) ↔
      ∃ i ∈ S, ∃ j ∈ S, ¬ d.SameCell i j :=
  @DecisionProblem.exists_interaction_loss_ne_zero_iff

example {Ω : Type uΩ} [Fintype Ω] [DecidableEq Ω] {f : (Ω → ℝ) → ℝ} (hf : HomogeneousOn f)
    {C : ℝ≥0} (hC : LipschitzOnWith C f (Set.Ici 0)) {S : Finset Ω} (hS : 2 ≤ S.card)
    (h0 : ∃ y, (∀ i, 0 ≤ y i) ∧ interaction f S y ≠ 0)
    {μ ν : Measure (FinDist Ω)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ y : Ω → ℝ, (∀ i, 0 ≤ y i) →
      ∫ b, f (fun i => y i * b i) ∂μ = ∫ b, f (fun i => y i * b i) ∂ν) :
    (∀ α : Ω → ℝ, (∀ i ∈ S, 0 < α i) → ∑ i ∈ S, α i = 1 →
      ∫ b, ∏ i ∈ S, b i ^ α i ∂μ = ∫ b, ∏ i ∈ S, b i ^ α i ∂ν) ∧
    ∀ k ∈ S, likelihoodRatioLaw S k μ = likelihoodRatioLaw S k ν :=
  recover_likelihoods hf hC (S := S) hS h0 h

example : ∀ {Ω : Type uΩ} [DecidableEq Ω] {S : Finset Ω} {k : Ω} {F : (Ω → ℝ) → ℝ} {β : ℝ}
    [Fintype Ω] (_ : IsJointKernel F S β) (_ : β ≤ 1) (_ : 1 - 1 / (S.card : ℝ) < β) (_ : k ∈ S)
    (_ : ∃ y, (∀ i, 0 ≤ y i) ∧ F y ≠ 0) {μ ν : Measure (FinDist Ω)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν],
    (∀ y : Ω → ℝ, (∀ i, 0 ≤ y i) →
      ∫ b, F (fun i => y i * b i) ∂μ = ∫ b, F (fun i => y i * b i) ∂ν) →
    ratioLaw S k μ = ratioLaw S k ν :=
  @recover_ratioLaw

example : ∀ {Ω : Type uΩ} {S : Finset Ω} {F : (Ω → ℝ) → ℝ} {β : ℝ} [Fintype Ω]
    (_ : IsJointKernel F S β) (_ : β ≤ 1) (_ : 1 - 1 / (S.card : ℝ) < β)
    (_ : ∃ y, (∀ i, 0 ≤ y i) ∧ F y ≠ 0) {μ ν : Measure (FinDist Ω)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν],
    (∀ y : Ω → ℝ, (∀ i, 0 ≤ y i) →
      ∫ b, F (fun i => y i * b i) ∂μ = ∫ b, F (fun i => y i * b i) ∂ν) →
    ∀ {α : Ω → ℝ}, (∀ i ∈ S, 0 < α i) → ∑ i ∈ S, α i = 1 →
      ∫ b, ∏ i ∈ S, b i ^ α i ∂μ = ∫ b, ∏ i ∈ S, b i ^ α i ∂ν :=
  @integral_prod_rpow_eq

/-! ## Proposition S1 and Example S2 (Section S.1) -/

example : ∀ {Ω : Type uΩ} {X : Type uX} {A : Type uA} [Fintype Ω] [MeasurableSpace X]
    [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] [Nonempty Ω] (d : DecisionProblem Ω A) [d.Continuous] (P : Experiment Ω X)
    (π : FinDist Ω),
    posteriorValue (fun b => d.maxScore b) P π = value d P π :=
  @posteriorValue_maxScore

example : ∀ {Ω : Type u} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {𝒱 : Set (FinDist Ω → ℝ)}
    (_ : ∀ v ∈ 𝒱, IsRegularPayoff v) {w : FinDist Ω → ℝ} (_ : IsRegularPayoff w),
    (∀ (X Y : Type u) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
        (∀ v ∈ 𝒱, SamePosteriorValue v P Q) → SamePosteriorValue w P Q) ↔
      jointSets w ⊆ ⋃ v ∈ 𝒱, jointSets v :=
  @samePosteriorValue_imp_iff

example : ∀ {Ω : Type u} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {𝒱 : Set (FinDist Ω → ℝ)}
    (_ : ∀ v ∈ 𝒱, IsRegularPayoff v),
    (∀ (X Y : Type u) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
        (∀ v ∈ 𝒱, SamePosteriorValue v P Q) → P ∼ᴮ Q) ↔
      ∀ S : Finset Ω, 2 ≤ S.card → S ∈ ⋃ v ∈ 𝒱, jointSets v :=
  @blackwellEquiv_of_samePosteriorValue_iff

example : ∀ {Ω : Type u} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {v w : FinDist Ω → ℝ} (c : Ω → ℝ)
    (s : ℝ),
    s ≠ 0 → (∀ b, v b = s * w b + ∑ i, b i * c i) → jointSets v = jointSets w :=
  @jointSets_eq_of_add_eq

example : ∀ {Ω : Type uΩ} [Fintype Ω] {β : ℝ≥0},
    0 < β → β < 1 →
    HolderWith (Real.toNNReal (Fintype.card Ω * (1 - (β : ℝ))⁻¹)) β
      (logScore : FinDist Ω → ℝ) :=
  @holderWith_logScore

example : ∀ {Ω : Type uΩ} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] {S : Finset Ω},
    2 ≤ S.card → S ∈ jointSets (logScore : FinDist Ω → ℝ) :=
  @mem_jointSets_logScore

example : ∀ {Ω : Type uΩ} {X : Type uX} {Y : Type uY} [Fintype Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Ω]
    {P : Experiment Ω X} {Q : Experiment Ω Y},
    SamePosteriorValue logScore P Q → P ∼ᴮ Q :=
  @logScore_determines

example : ∀ {Ω : Type uΩ} {X : Type uX} {Y : Type uY} [Fintype Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Ω] {c : ℝ}
    (_ : 0 < c) {P : Experiment Ω X} {Q : Experiment Ω Y},
    (∀ π, FullSupport π → c * mutualInformation P π = c * mutualInformation Q π) → P ∼ᴮ Q :=
  @mutualInformation_determines

/-! ## Proposition S2 (Section S.2) -/

example : ∀ {Ω : Type uΩ} {X : Type uX} [TopologicalSpace Ω] [MeasurableSpace X]
    {P : Experiment Ω X},
    P.TVContinuous ↔ ∀ ω, ∀ ε > 0, ∀ᶠ ω' in 𝓝 ω, ∀ E, MeasurableSet E →
      |(P.law ω').real E - (P.law ω).real E| ≤ ε :=
  @Experiment.tvContinuous_iff

example : ∀ {Ω : Type uΩ} {A : Type uA} {X : Type uX} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [MeasurableSpace A] [MeasurableSpace X] (d : DecisionProblem Ω A)
    (P : Experiment Ω X) (π : FinDist Ω),
    value d P π = bayesValue d P π.toMeasure :=
  @value_eq_bayesValue

example : ∀ {Ω : Type uΩ} {A : Type uA} {X : Type uX} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [BorelSpace A] [Nonempty A] [MeasurableSpace X] (d : DecisionProblem Ω A) [d.JointlyContinuous]
    (P : Experiment Ω X) [P.TVContinuous],
    Continuous fun m : ProbabilityMeasure Ω => bayesValue d P m :=
  @continuous_bayesValue

example : ∀ {Ω : Type uΩ} {A : Type uA} {X : Type uX} {Y : Type uY} [TopologicalSpace Ω]
    [CompactSpace Ω] [MetrizableSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [TopologicalSpace A]
    [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {d : DecisionProblem Ω A} [d.JointlyContinuous] {P : Experiment Ω X} [P.TVContinuous]
    {Q : Experiment Ω Y} [Q.TVContinuous] [Nonempty Ω] (_ : d.UniqueOptimal)
    (_ : ∀ ω ω', d.SameCell ω ω' → ω = ω') {D : Set (ProbabilityMeasure Ω)} (_ : Dense D),
    P ∼ᴮ Q ↔ ∀ m ∈ D, bayesValue d P m = bayesValue d Q m :=
  @blackwellEquiv_iff_forall_bayesValue_eq

/-! ## Propositions S3, S4 and S5, and any omitted division (Section S.3) -/

example : ∀ {Ω : Type uΩ} [Fintype Ω] [DecidableEq Ω] {S : Finset Ω},
    S.Nonempty → Sᶜ.Nonempty →
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)),
      (∀ g : CompactDecisionProblem.{_, v} Ω, ENat.card g.Action ≤ 2 → ¬ g.problem.Divides S →
        ¬ g.problem.Divides Sᶜ → P ⪰[g.problem] Q) ∧
      ∀ g : CompactDecisionProblem.{_, v} Ω, g.problem.Divides S ∨ g.problem.Divides Sᶜ →
        ∃ π, FullSupport π ∧ value g.problem P π < value g.problem Q π :=
  @exists_reversal_of_omitted

example : ∀ {Ω : Type u} [Fintype Ω] [Nonempty Ω] (_ : 3 ≤ Fintype.card Ω) (K : ℕ) {R : ℝ},
    1 < R →
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)), P.RatioBounded R ∧
      Q.RatioBounded R ∧
      (∀ d : CompactDecisionProblem.{u, v} Ω, ENat.card d.Action ≤ K → P ⪰[d.problem] Q) ∧
      ¬ P ⪰ᴮ Q :=
  @exists_rankGE_not_blackwellGE_ratioBounded

example : ∀ {Ω : Type u} [Fintype Ω] [Nonempty Ω] (o : Ω),
    ∃ d : CompactDecisionProblem.{u, u} Ω,
    Countable d.Action ∧
    ∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
      (∃ κ > 0, ∀ᵐ x ∂P.sumLaw, κ ≤ P.likelihood x o) → (P ⪰[d.problem] Q ↔ P ⪰ᴮ Q) :=
  @exists_countable_problem

example : ∀ {Ω : Type u} [Fintype Ω] [Nonempty Ω],
    ∃ d : CompactDecisionProblem.{u, u} Ω,
    Countable d.Action ∧
    ∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
      (∃ R, P.RatioBounded R) → (P ⪰[d.problem] Q ↔ P ⪰ᴮ Q) :=
  @exists_countable_problem_of_ratioBounded

example : ∀ {Ω : Type uΩ} {A : Type uA} {B : Type uB} {X : Type uX} {Y : Type uY} [Fintype Ω]
    [LinearOrder Ω] [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace A] [CompactSpace A]
    [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A] [TopologicalSpace B]
    [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty B]
    [LinearOrder B] [OrderClosedTopology B] {P : Experiment Ω X} {Q : Experiment Ω Y}
    (_ : P.MonotoneLikelihood) (_ : Q.MonotoneLikelihood) {d : DecisionProblem Ω A} [d.Continuous]
    (_ : ∀ i j, i ⋖ j → d.IsDichotomy i j) (_ : P ⪰[d] Q) {g : DecisionProblem Ω B} [g.Continuous],
    g.IsMonotone → P ⪰[g] Q :=
  @rankGE_of_monotone

example : ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {r : Ω → ℝ} (_ : ∀ i, 0 < r i) {i j : Ω},
    i ≠ j → (⟨fun a i => if a = i then r i else 0⟩ : DecisionProblem Ω Ω).IsDichotomy i j :=
  @isDichotomy_guess

/-! ## Propositions S6 and S7, and Remark S1 (Section S.4) -/

example : ∀ {Ω : Type uΩ} {A : Type uA} {X : Type uX} [Fintype Ω] [MeasurableSpace X] [Nonempty Ω]
    [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] (d : DecisionProblem Ω A) [d.Continuous] {a₀ a₁ : A} (P : Experiment Ω X)
    (_ : ∀ a, a = a₀ ∨ a = a₁) (_ : ∀ i, payoffGain d a₀ a₁ i ≠ 0) (π : FinDist Ω),
    value d P π - ∑ i, π i * d.payoff a₀ i
      = ∫ t in Set.Iic 0, (∑ i, π i * Real.exp (t / payoffGain d a₀ a₁ i)) *
          choiceProb d a₀ a₁ P (pathPrior (payoffGain d a₀ a₁) π t) :=
  @value_sub_eq_integral_choiceProb

example : ∀ {Ω : Type uΩ} {A : Type uA} {X : Type uX} [Fintype Ω] [MeasurableSpace X] [Nonempty Ω]
    [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] (d : DecisionProblem Ω A) [d.Continuous] {a₀ a₁ : A} (P : Experiment Ω X)
    (_ : ∀ a, a = a₀ ∨ a = a₁) (_ : ∀ i, payoffGain d a₀ a₁ i ≠ 0) (π : FinDist Ω),
    HasDerivWithinAt (fun t => (∑ i, π i * Real.exp (t / payoffGain d a₀ a₁ i)) *
        (value d P (pathPrior (payoffGain d a₀ a₁) π t)
          - ∑ i, pathPrior (payoffGain d a₀ a₁) π t i * d.payoff a₀ i))
      (choiceProb d a₀ a₁ P π) (Set.Iio 0) 0 :=
  @hasDerivWithinAt_value_pathPrior

example : ∀ {Ω : Type uΩ} {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Ω] [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] (d : DecisionProblem Ω A) [d.Continuous]
    {a₀ a₁ : A} {P : Experiment Ω X} {Q : Experiment Ω Y} (_ : ∀ a, a = a₀ ∨ a = a₁)
    (_ : ∀ i, payoffGain d a₀ a₁ i ≠ 0),
    (∀ π, FullSupport π → choiceProb d a₀ a₁ P π = choiceProb d a₀ a₁ Q π) ↔ P ∼[d] Q :=
  @choiceProb_eq_iff_sameValue

example : ∀ {Ω : Type uΩ} {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Ω] [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] (d : DecisionProblem Ω A) [d.Continuous]
    {a₀ a₁ : A} {P : Experiment Ω X} {Q : Experiment Ω Y} (_ : ∀ a, a = a₀ ∨ a = a₁)
    (_ : ∀ i, payoffGain d a₀ a₁ i ≠ 0),
    (∀ π, choiceProb d a₀ a₁ P π = choiceProb d a₀ a₁ Q π) ↔ ∀ π, value d P π = value d Q π :=
  @choiceProb_eq_iff_value_eq

example : ∀ {Ω : Type u} [Fintype Ω] [Nonempty Ω],
    IsLeast {k : ℕ | ∃ D : Fin k → DecisionProblem Ω Bool,
      (∀ j i, payoffGain (D j) false true i ≠ 0) ∧
        ∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
          [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
          (∀ j π, FullSupport π →
            choiceProb (D j) false true P π = choiceProb (D j) false true Q π) → P ∼ᴮ Q}
      (Nat.clog 2 (Fintype.card Ω)) :=
  @isLeast_card_choiceProb

example : ∀ {Ω : Type u} {A : Type uA} [Fintype Ω] [TopologicalSpace A] [CompactSpace A]
    [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A] [Nonempty Ω]
    {d : DecisionProblem Ω A} [d.Continuous] (_ : d.UniqueOptimal) {i₀ j₀ : Ω}
    (_ : ¬ d.SameCell i₀ j₀) (F : Finset (FinDist Ω)),
    ∃ (n : ℕ) (P Q : Experiment Ω (Fin n)), (∀ π ∈ F, value d P π = value d Q π) ∧
      ¬ P ∼[d] Q :=
  @exists_finite_not_sameValue

example : ∀ {Ω : Type u} {A : Type uA} {B : Type uB} [Fintype Ω] [TopologicalSpace A]
    [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B]
    [Nonempty B] [Nonempty Ω] {d : DecisionProblem Ω A} [d.Continuous] (_ : d.UniqueOptimal)
    (g : DecisionProblem Ω B) [g.Continuous],
    (∀ i, ∃ a, ∀ j ∈ d.cell i, a ∈ g.optimalIn j) ↔
      ∀ ε : ℝ, 0 < ε → ∃ (F : Finset (FinDist Ω)) (δ : ℝ), (∀ π ∈ F, FullSupport π) ∧ 0 < δ ∧
        ∀ (X Y : Type u) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
          [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
            (∀ π ∈ F, |value d P π - value d Q π| ≤ δ) →
          ⨆ ρ, |value g P ρ - value g Q ρ| < ε :=
  @uniform_approximation_iff

example : ∀ {Ω : Type uΩ} {A : Type uA} {X : Type uX} [Fintype Ω] [MeasurableSpace X]
    [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] (d : DecisionProblem Ω A) [d.Continuous] [Finite A] (P : Experiment Ω X)
    [Finite X],
    ∃ F : Finset (FinDist Ω), ∀ (Y : Type w) [MeasurableSpace Y] (Q : Experiment Ω Y),
      (∀ π ∈ F, value d Q π = value d P π) →
      ∀ π, value d Q π = value d P π :=
  @exists_finite_priors_determine
