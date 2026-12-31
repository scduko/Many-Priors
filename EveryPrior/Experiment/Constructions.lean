/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Garbling
public import EveryPrior.ForMathlib.SumStandardBorel
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Constructions of decision problems and experiments

## Main definitions

* `DecisionProblem.guess`: the problem of guessing the state.
* `DecisionProblem.label f`: the problem of guessing the label `f i` of the state.
* `DecisionProblem.ofLoss`: the problem in which each action has a given cost in each state.
* `DecisionProblem.sum`: choose an action in each problem on a finite list and receive the sum.
* `Experiment.ofDensity`: the experiment with given densities.
* `Experiment.revealing`: the experiment that reveals the state.
* `Experiment.ofMatrix`: the finite experiment with a given matrix of likelihoods.
* `Experiment.ofPoints`: the finite experiment whose posterior has given values and probabilities.
* `Experiment.ofSignalDist`: the experiment whose posterior has a given distribution with mean
  `(1/n, …, 1/n)`.
* `Experiment.mix`: a lottery over two experiments whose outcome is announced.

## Main statements

* `Experiment.signalDist_ofSignalDist`: every distribution on beliefs with mean `(1/n, …, 1/n)` is
  `μ_P` for some experiment `P`.
* `DecisionProblem.value_sum`: value is additive over a list of problems.
* `Experiment.value_revealing`, `Experiment.value_ofMatrix`, `Experiment.value_ofPoints`,
  `Experiment.value_mix`: the values of these experiments.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Sections 2 and 3.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace Matrix MathEconLib.Probability
open scoped ENNReal unitInterval

namespace MathEconLib.Information

variable {Ω X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-! ### Decision problems -/

namespace DecisionProblem

section Guess

variable [DecidableEq Ω]

/-- Guess the state, with a payoff of one if the guess is right. -/
def guess (Ω : Type*) [DecidableEq Ω] : DecisionProblem Ω Ω where
  payoff a i := if a = i then 1 else 0

/-- In state `i` it is optimal to guess `i`. -/
@[simp] lemma optimalIn_guess (i : Ω) : (guess Ω).optimalIn i = {i} := by
  ext a
  simp only [optimalIn, guess, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    have := h i
    rw [ite_eq_left rfl, ite_eq_right hne] at this
    linarith
  · rintro rfl a'
    rw [ite_eq_left (c := a = a) rfl]
    split_ifs
    exacts [le_rfl, zero_le_one]

/-- A correct guess pays one. -/
@[simp] lemma bestPayoff_guess (i : Ω) : (guess Ω).bestPayoff i = 1 := by
  have : Nonempty Ω := ⟨i⟩
  have h : (guess Ω).payoff i i = 1 := ite_eq_left rfl
  refine IsLUB.ciSup_eq ⟨?_, fun c hc => h.symm.trans_le (hc ⟨i, rfl⟩)⟩
  rintro _ ⟨a, rfl⟩
  change (if a = i then (1 : ℝ) else 0) ≤ 1
  split_ifs <;> norm_num

/-- There is a unique optimal guess in each known state. -/
lemma uniqueOptimal_guess : (guess Ω).UniqueOptimal := fun i a ha a' ha' => by
  rw [optimalIn_guess] at ha ha'
  rw [Set.mem_singleton_iff.1 ha, Set.mem_singleton_iff.1 ha']

/-- No two states have the same optimal guess. -/
@[simp] lemma sameCell_guess {i j : Ω} : (guess Ω).SameCell i j ↔ i = j := by
  rw [SameCell, optimalIn_guess, optimalIn_guess]
  exact Set.singleton_inter_nonempty

end Guess

/-! ### Naming a label -/

section Label

variable [DecidableEq A]

/-- The problem of naming the label `f i` of the state `i`. -/
def label (f : Ω → A) : DecisionProblem Ω A where
  payoff a i := (guess A).payoff a (f i)

/-- In state `i` it is optimal to guess `f i`. -/
@[simp] lemma optimalIn_label (f : Ω → A) (i : Ω) : (label f).optimalIn i = {f i} :=
  optimalIn_guess (f i)

/-- There is a unique optimal guess in each known state. -/
lemma uniqueOptimal_label (f : Ω → A) : (label f).UniqueOptimal := fun i a ha a' ha' => by
  rw [optimalIn_label] at ha ha'
  rw [Set.mem_singleton_iff.1 ha, Set.mem_singleton_iff.1 ha']

/-- Two states have the same optimal guess if and only if they have the same label. -/
@[simp] lemma sameCell_label (f : Ω → A) {i j : Ω} : (label f).SameCell i j ↔ f i = f j := by
  rw [SameCell, optimalIn_label, optimalIn_label]
  exact Set.singleton_inter_nonempty

end Label

/-! ### Problems with given losses -/

section OfLoss

/-- The problem in which action `a` costs `r a i` in state `i`. If costs are nonnegative and some
action is free in each state, then the loss is `min_a ∑ i, r a i * y i`. -/
def ofLoss (r : A → Ω → ℝ) : DecisionProblem Ω A where
  payoff a i := -r a i

variable [Finite A] [Nonempty A] {r : A → Ω → ℝ}

/-- If some action has no loss in state `i`, then the best payoff there is zero. -/
lemma bestPayoff_ofLoss (h0 : ∀ a i, 0 ≤ r a i) (hz : ∀ i, ∃ a, r a i = 0) (i : Ω) :
    (ofLoss r).bestPayoff i = 0 := by
  refine le_antisymm (ciSup_le fun a => neg_nonpos.2 (h0 a i)) ?_
  obtain ⟨a, ha⟩ := hz i
  exact (neg_eq_zero.2 ha).ge.trans
    (le_ciSup (f := fun a => (ofLoss r).payoff a i) (Set.finite_range _).bddAbove a)

/-- The payoff that an action gives up is its loss. -/
lemma regret_ofLoss (h0 : ∀ a i, 0 ≤ r a i) (hz : ∀ i, ∃ a, r a i = 0) (a : A) (i : Ω) :
    (ofLoss r).regret a i = r a i := by
  rw [regret, bestPayoff_ofLoss h0 hz]
  exact (zero_sub _).trans (neg_neg _)

section Fintype

variable [Fintype Ω]

/-- The loss function is at most the expected loss from any action. -/
lemma loss_ofLoss_le (h0 : ∀ a i, 0 ≤ r a i) (hz : ∀ i, ∃ a, r a i = 0) (y : Ω → ℝ) (a : A) :
    (ofLoss r).loss y ≤ r a ⬝ᵥ y := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  refine ((ofLoss r).loss_le y a).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [regret_ofLoss h0 hz, mul_comm]

/-- Some action attains the loss function. -/
lemma exists_loss_ofLoss_eq (h0 : ∀ a i, 0 ≤ r a i) (hz : ∀ i, ∃ a, r a i = 0) (y : Ω → ℝ) :
    ∃ a, (ofLoss r).loss y = r a ⬝ᵥ y := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨a, ha⟩ := (ofLoss r).exists_loss_eq y
  refine ⟨a, ha.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [regret_ofLoss h0 hz, mul_comm]

end Fintype

variable [Finite Ω]

/-- An action is optimal in state `i` if and only if it has no loss there. -/
lemma mem_optimalIn_ofLoss (h0 : ∀ a i, 0 ≤ r a i) (hz : ∀ i, ∃ a, r a i = 0) (a : A) (i : Ω) :
    a ∈ (ofLoss r).optimalIn i ↔ r a i = 0 := by
  have := Fintype.ofFinite Ω
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  rw [← regret_eq_zero_iff, regret_ofLoss h0 hz]

/-- Optimal actions are unique if only one action has no loss in each state. -/
lemma uniqueOptimal_ofLoss (h0 : ∀ a i, 0 ≤ r a i) (hz : ∀ i, ∃ a, r a i = 0)
    (hu : ∀ i a a', r a i = 0 → r a' i = 0 → a = a') : (ofLoss r).UniqueOptimal :=
  fun i a ha a' ha' => by
    rw [hu i a a' ((mem_optimalIn_ofLoss h0 hz a i).1 ha) ((mem_optimalIn_ofLoss h0 hz a' i).1 ha')]

/-- Two states have an optimal action in common if some action has no loss in either. -/
lemma sameCell_ofLoss (h0 : ∀ a i, 0 ≤ r a i) (hz : ∀ i, ∃ a, r a i = 0) (i j : Ω) :
    (ofLoss r).SameCell i j ↔ ∃ a, r a i = 0 ∧ r a j = 0 :=
  exists_congr fun a => and_congr (mem_optimalIn_ofLoss h0 hz a i) (mem_optimalIn_ofLoss h0 hz a j)

end OfLoss

section Sum

variable {K : Type*} [Fintype K] {A : K → Type*} (d : ∀ k, DecisionProblem Ω (A k))

/-- Choose an action in each problem on a finite list and receive the sum of the payoffs. -/
def sum : DecisionProblem Ω (∀ k, A k) where
  payoff a i := ∑ k, (d k).payoff (a k) i

instance [∀ k, TopologicalSpace (A k)] [∀ k, (d k).Continuous] : (sum d).Continuous :=
  ⟨fun i => continuous_finsetSum _ fun k _ =>
    ((d k).continuous_payoff i).comp (continuous_apply k)⟩

variable [Fintype Ω]

private lemma score_sum (y : Ω → ℝ) (a : ∀ k, A k) :
    (sum d).score y a = ∑ k, (d k).score y (a k) := by
  simp only [score, sum, Finset.mul_sum]
  exact Finset.sum_comm

variable [∀ k, TopologicalSpace (A k)] [∀ k, CompactSpace (A k)] [∀ k, Nonempty (A k)]
  [∀ k, (d k).Continuous]

/-- The function `h` of the combined problem is the sum of the functions `h`. -/
lemma maxScore_sum (y : Ω → ℝ) : (sum d).maxScore y = ∑ k, (d k).maxScore y := by
  refine le_antisymm ((sum d).maxScore_le fun a => ?_) ?_
  · rw [score_sum]
    exact Finset.sum_le_sum fun k _ => (d k).score_le_maxScore y (a k)
  · choose a ha using fun k => (d k).exists_score_eq_maxScore y
    calc ∑ k, (d k).maxScore y = (sum d).score y a := by simp only [score_sum, ha]
      _ ≤ _ := (sum d).score_le_maxScore y a

omit [Fintype Ω] in
private lemma bestPayoff_sum [Finite Ω] (i : Ω) : (sum d).bestPayoff i = ∑ k, (d k).bestPayoff i :=
    by
  have := Fintype.ofFinite Ω
  refine le_antisymm (ciSup_le fun a => Finset.sum_le_sum fun k _ =>
    (d k).payoff_le_bestPayoff _ i) ?_
  choose a ha using fun k => (d k).exists_payoff_eq_bestPayoff i
  calc ∑ k, (d k).bestPayoff i = (sum d).payoff a i := by simp only [← ha]; rfl
    _ ≤ _ := (sum d).payoff_le_bestPayoff a i

omit [Fintype Ω] in
/-- The optimal actions in a known state are the vectors of optimal actions. -/
lemma mem_optimalIn_sum [Finite Ω] {i : Ω} {a : ∀ k, A k} :
    a ∈ (sum d).optimalIn i ↔ ∀ k, a k ∈ (d k).optimalIn i := by
  have := Fintype.ofFinite Ω
  simp only [mem_optimalIn_iff, bestPayoff_sum]
  change ∑ k, (d k).payoff (a k) i = _ ↔ _
  rw [Finset.sum_eq_sum_iff_of_le fun k _ => (d k).payoff_le_bestPayoff (a k) i]
  simp

omit [Fintype Ω] in
/-- If optimal actions are unique in each problem, then they are in the combined problem. -/
lemma uniqueOptimal_sum [Finite Ω] (hd : ∀ k, (d k).UniqueOptimal) : (sum d).UniqueOptimal := by
  have := Fintype.ofFinite Ω
  intro i a ha a' ha'
  rw [mem_optimalIn_sum] at ha ha'
  ext j
  exact Finset.sum_congr rfl fun k _ => congrFun (hd k i _ (ha k) _ (ha' k)) j

omit [Fintype Ω] in
/-- Two states have a common optimal action in the combined problem if they do in each problem. -/
lemma sameCell_sum [Finite Ω] {i j : Ω} : (sum d).SameCell i j ↔ ∀ k, (d k).SameCell i j := by
  have := Fintype.ofFinite Ω
  constructor
  · rintro ⟨a, hi, hj⟩ k
    exact ⟨a k, (mem_optimalIn_sum d).1 hi k, (mem_optimalIn_sum d).1 hj k⟩
  · intro h
    choose a ha using h
    exact ⟨a, (mem_optimalIn_sum d).2 fun k => (ha k).1, (mem_optimalIn_sum d).2 fun k => (ha k).2⟩

/-- Value in the combined problem is the sum of the values. -/
lemma value_sum [∀ k, MetrizableSpace (A k)] [∀ k, MeasurableSpace (A k)]
    [∀ k, BorelSpace (A k)] (P : Experiment Ω X) (π : FinDist Ω) :
    value (sum d) P π = ∑ k, value (d k) P π := by
  simp only [value_eq_integral _ P.hasDensity_likelihood, maxScore_sum]
  exact integral_finsetSum _ fun k _ => integrable_maxScore (d k) P.hasDensity_likelihood π

end Sum

end DecisionProblem

/-! ### Experiments -/

namespace Experiment

/-- The experiment with densities `g · i` with respect to `lam`. -/
noncomputable def ofDensity (lam : Measure X) (g : X → Ω → ℝ)
    (h1 : ∀ i, ∫⁻ x, ENNReal.ofReal (g x i) ∂lam = 1) : Experiment Ω X where
  law i := lam.withDensity fun x => ENNReal.ofReal (g x i)
  isProbabilityMeasure_law i := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1 i]⟩

/-- The experiment `ofDensity` has the given densities. -/
lemma hasDensity_ofDensity {lam : Measure X} {g : X → Ω → ℝ}
    (hg : ∀ i, Measurable fun x => g x i) (h0 : ∀ x i, 0 ≤ g x i)
    (h1 : ∀ i, ∫⁻ x, ENNReal.ofReal (g x i) ∂lam = 1) :
    (ofDensity lam g h1).HasDensity lam g where
  measurable := hg
  nonneg := h0
  law_eq _ := rfl

section Revealing

/-- Send the state itself as the signal. This gives full information for discrete states.
With a coarser σ-algebra distinct states can induce the same law. -/
noncomputable def revealing (Ω : Type*) [MeasurableSpace Ω] : Experiment Ω Ω where
  law i := Measure.dirac i

variable [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

private lemma hasDensity_revealing [Finite Ω] [DecidableEq Ω] :
    (revealing Ω).HasDensity Measure.count fun x i => if x = i then 1 else 0 where
  measurable _ := measurable_of_countable _
  nonneg _ _ := by positivity
  law_eq i := by
    ext s hs
    rw [withDensity_apply _ hs, revealing, Measure.dirac_apply' _ hs, ← lintegral_indicator hs,
      lintegral_count, tsum_eq_single i fun x hx => by by_cases h : x ∈ s <;> simp [h, hx]]
    by_cases h : i ∈ s <;> simp [h]

variable [Fintype Ω]

/-- An experiment that reveals the state gives the payoff under full information. -/
lemma value_revealing [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
    [BorelSpace A] [Nonempty A] (d : DecisionProblem Ω A) [d.Continuous] (π : FinDist Ω) :
    value d (revealing Ω) π = ∑ i, π i * d.bestPayoff i := by
  classical
  rw [value_eq_sub_loss d hasDensity_revealing, sub_eq_self]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  obtain ⟨a, ha⟩ := d.optimalIn_nonempty x
  refine d.loss_eq_zero_of_common (a := a)
    (fun i => mul_nonneg (π.2.1 i) (by positivity)) fun i hi => ?_
  by_cases h : x = i
  · exact h ▸ ha
  · simp [h] at hi

/-- The posterior after the signal `i` is the vertex `e_i`. -/
lemma posterior_revealing [Nonempty Ω] [DecidableEq Ω] (i : Ω) :
    (revealing Ω).posterior i = FinDist.pure i := by
  have h : ∀ᵐ x ∂Measure.dirac i, ∀ j, (revealing Ω).posterior x j
      = (if x = j then 1 else 0) / ∑ k, if x = k then (1 : ℝ) else 0 := by
    filter_upwards [(revealing Ω).law_absolutelyContinuous_sumLaw i
      hasDensity_revealing.likelihood_eq,
      (revealing Ω).law_absolutelyContinuous_sumLaw i (revealing Ω).posterior_eq_likelihood]
      with x h1 h2 j
    rw [h2, h1]
  rw [ae_dirac_iff .of_discrete] at h
  refine Subtype.ext (funext fun j => (h j).trans ?_)
  refine Eq.trans ?_ (FinDist.pure_apply i j).symm
  simp

end Revealing

section Matrix

variable {G : Type*} [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G] {q : G → Ω → ℝ}

/-- The finite experiment in which signal `x` has probability `q x i` in state `i`. -/
noncomputable def ofMatrix (q : G → Ω → ℝ) (h0 : ∀ x i, 0 ≤ q x i) (h1 : ∀ i, ∑ x, q x i = 1) :
    Experiment Ω G :=
  ofDensity Measure.count q fun i => by
    rw [lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ => h0 x i, h1,
      ENNReal.ofReal_one]

/-- The densities of a finite experiment are its likelihoods. -/
lemma hasDensity_ofMatrix (h0 : ∀ x i, 0 ≤ q x i) (h1 : ∀ i, ∑ x, q x i = 1) :
    (ofMatrix q h0 h1).HasDensity Measure.count q :=
  hasDensity_ofDensity (fun _ => measurable_of_countable _) h0 _

variable [Fintype Ω] [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A]

/-- The value of a finite experiment. -/
theorem value_ofMatrix (h0 : ∀ x i, 0 ≤ q x i) (h1 : ∀ i, ∑ x, q x i = 1)
    (d : DecisionProblem Ω A) [d.Continuous] (π : FinDist Ω) :
    value d (ofMatrix q h0 h1) π = ∑ x, d.maxScore fun i => π i * q x i := by
  rw [value_eq_integral d (hasDensity_ofMatrix h0 h1), integral_fintype .of_finite]
  simp [measureReal_def]

/-- The value of a finite experiment in terms of the loss. -/
theorem value_ofMatrix_eq_sub (h0 : ∀ x i, 0 ≤ q x i) (h1 : ∀ i, ∑ x, q x i = 1)
    (d : DecisionProblem Ω A) [d.Continuous] (π : FinDist Ω) :
    value d (ofMatrix q h0 h1) π
      = ∑ i, π i * d.bestPayoff i - ∑ x, d.loss fun i => π i * q x i := by
  rw [value_ofMatrix, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  have : ∀ x, d.maxScore (fun i => π i * q x i) + d.loss (fun i => π i * q x i)
      = ∑ i, π i * q x i * d.bestPayoff i := fun x => by rw [DecisionProblem.loss]; ring
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]

end Matrix

section SignalDist

variable [Fintype Ω] [Nonempty Ω]

private lemma lintegral_belief_eq_one {μ : Measure (FinDist Ω)} [IsFiniteMeasure μ]
    (hμ : ∀ i, ∫ b, b i ∂μ = 1 / Fintype.card Ω) (i : Ω) :
    ∫⁻ b, ENNReal.ofReal (Fintype.card Ω * b i) ∂μ = 1 := by
  have hint : Integrable (fun b : FinDist Ω => (Fintype.card Ω : ℝ) * b i) μ :=
    ((FinDist.continuous_apply i).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun b => mul_nonneg (Nat.cast_nonneg _) (b.2.1 i)),
    integral_const_mul, hμ i]
  have : (Fintype.card Ω : ℝ) ≠ 0 := by simp
  field_simp; simp

/-- The experiment that reports a belief drawn so that its distribution under the uniform prior is
`μ`. -/
noncomputable def ofSignalDist (μ : Measure (FinDist Ω)) [IsFiniteMeasure μ]
    (hμ : ∀ i, ∫ b, b i ∂μ = 1 / Fintype.card Ω) : Experiment Ω (FinDist Ω) :=
  ofDensity μ (fun b i => Fintype.card Ω * b i) (by exact lintegral_belief_eq_one hμ)

private lemma hasDensity_ofSignalDist (μ : Measure (FinDist Ω)) [IsFiniteMeasure μ]
    (hμ : ∀ i, ∫ b, b i ∂μ = 1 / Fintype.card Ω) :
    (ofSignalDist μ hμ).HasDensity μ fun (b : FinDist Ω) i => Fintype.card Ω * b i :=
  hasDensity_ofDensity
    (fun i => (FinDist.measurable_apply i).const_mul _)
    (fun b i => mul_nonneg (Nat.cast_nonneg _) (b.2.1 i)) _

/-- The posterior of `ofSignalDist μ` has distribution `μ`. -/
theorem signalDist_ofSignalDist (μ : Measure (FinDist Ω)) [IsFiniteMeasure μ]
    (hμ : ∀ i, ∫ b, b i ∂μ = 1 / Fintype.card Ω) : (ofSignalDist μ hμ).signalDist = μ := by
  set P := ofSignalDist μ hμ
  have hg := hasDensity_ofSignalDist μ hμ
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by simp
  have hsum : ∀ b : FinDist Ω, ∑ i, (Fintype.card Ω : ℝ) * b i = Fintype.card Ω := fun b => by
    rw [← Finset.mul_sum, show ∑ i, b i = 1 from b.2.2, mul_one]
  have hnu : P.sumLaw = (Fintype.card Ω : ℝ≥0∞) • μ := by
    refine hg.sumLaw_eq.trans ?_
    refine Eq.trans ?_ (withDensity_const _)
    congr 1
    ext b
    exact (congrArg ENNReal.ofReal (hsum b)).trans (ENNReal.ofReal_natCast _)
  have hpost : P.posterior =ᵐ[P.sumLaw] fun b : FinDist Ω => b := by
    filter_upwards [hg.likelihood_eq, P.posterior_eq_likelihood] with b h1 h2
    refine Subtype.ext (funext fun i => ?_)
    refine (h2 i).trans ((h1 i).trans ?_)
    rw [hsum b]
    exact mul_div_cancel_left₀ _ hn
  rw [signalDist, Measure.map_congr hpost, hnu]
  change _ • Measure.map id ((Fintype.card Ω : ℝ≥0∞) • μ) = μ
  rw [Measure.map_id, smul_smul, ENNReal.inv_mul_cancel (by simp) (by simp), one_smul]

end SignalDist

section OfPoints

variable {G : Type*} [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G] [Fintype Ω]
  [Nonempty Ω] {p : G → ℝ} {x : G → FinDist Ω}

/-- The finite experiment whose posterior is `x g` with probability `p g` under the uniform
prior. -/
noncomputable def ofPoints (p : G → ℝ) (hp : ∀ g, 0 ≤ p g) (x : G → FinDist Ω)
    (hmean : ∀ i, ∑ g, p g * x g i = 1 / Fintype.card Ω) : Experiment Ω G :=
  .ofMatrix (fun g i => (Fintype.card Ω * p g) * x g i)
    (fun g i => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp g)) ((x g).2.1 i)) fun i => by
      have : (Fintype.card Ω : ℝ) ≠ 0 := by simp
      simp only [mul_assoc]
      rw [← Finset.mul_sum, hmean]
      field_simp

/-- The value of the finite experiment with given posteriors and probabilities. -/
lemma value_ofPoints [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
    [BorelSpace A] [Nonempty A] (hp : ∀ g, 0 ≤ p g)
    (hmean : ∀ i, ∑ g, p g * x g i = 1 / Fintype.card Ω) (d : DecisionProblem Ω A) [d.Continuous]
    (π : FinDist Ω) : value d (.ofPoints p hp x hmean) π
      = ∑ i, π i * d.bestPayoff i - Fintype.card Ω * ∑ g, p g * d.loss fun i => π i * x g i := by
  rw [Experiment.ofPoints, Experiment.value_ofMatrix_eq_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_assoc, ← d.loss_smul (mul_nonneg (Nat.cast_nonneg _) (hp g))]
  congr 1; ext i
  simp only [Pi.smul_apply, smul_eq_mul]; ring

end OfPoints

/-- The experiment that is `P` with probability `t` and `Q` otherwise, where the signal says which
of the two was performed. -/
noncomputable def mix (t : I) (P : Experiment Ω X) (Q : Experiment Ω Y) :
    Experiment Ω (X ⊕ Y) where
  law i := ENNReal.ofReal t • (P.law i).map Sum.inl + ENNReal.ofReal (1 - t) • (Q.law i).map Sum.inr
  isProbabilityMeasure_law i := ⟨by
    simp only [_root_.add_apply, _root_.smul_apply, Measure.map_apply measurable_inl .univ,
      Measure.map_apply measurable_inr .univ, Set.preimage_univ, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add t.2.1 (sub_nonneg.2 t.2.2)]
    simp⟩

variable [Fintype Ω] (t : I) (P : Experiment Ω X) (Q : Experiment Ω Y)

/-- The dominating measure for a lottery over experiments. -/
private noncomputable def mixBase : Measure (X ⊕ Y) :=
  ENNReal.ofReal t • P.sumLaw.map Sum.inl + ENNReal.ofReal (1 - t) • Q.sumLaw.map Sum.inr

private lemma hasDensity_mix :
    (mix t P Q).HasDensity (mixBase t P Q) (Sum.elim P.likelihood Q.likelihood) := by
  have hm : ∀ i, Measurable fun x => Sum.elim P.likelihood Q.likelihood x i := fun i =>
    measurable_fun_sum (P.hasDensity_likelihood.measurable i) (Q.hasDensity_likelihood.measurable i)
  refine ⟨hm, fun x i => ?_, fun i => ?_⟩
  · rcases x with x | x
    · exact P.hasDensity_likelihood.nonneg x i
    · exact Q.hasDensity_likelihood.nonneg x i
  · refine Measure.ext fun (E : Set (X ⊕ Y)) (hE : MeasurableSet E) => ?_
    change (ENNReal.ofReal t • (P.law i).map Sum.inl
        + ENNReal.ofReal (1 - t) • (Q.law i).map Sum.inr : Measure (X ⊕ Y)) E
      = ((mixBase t P Q).withDensity fun x =>
        ENNReal.ofReal (Sum.elim P.likelihood Q.likelihood x i)) E
    rw [withDensity_apply _ hE, mixBase, Measure.restrict_add, lintegral_add_measure,
      Measure.restrict_smul, Measure.restrict_smul, lintegral_smul_measure, lintegral_smul_measure,
      setLIntegral_map hE (hm i).ennreal_ofReal measurable_inl,
      setLIntegral_map hE (hm i).ennreal_ofReal measurable_inr]
    simp only [_root_.add_apply, _root_.smul_apply, Measure.map_apply measurable_inl hE,
      Measure.map_apply measurable_inr hE, Sum.elim_inl, Sum.elim_inr]
    rw [P.hasDensity_likelihood.law_eq i, Q.hasDensity_likelihood.law_eq i,
      withDensity_apply _ (measurable_inl hE), withDensity_apply _ (measurable_inr hE)]

/-- The value of an announced lottery is the average of the values. -/
theorem value_mix [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
    [BorelSpace A] [Nonempty A] (d : DecisionProblem Ω A) [d.Continuous] (π : FinDist Ω) :
    value d (mix t P Q) π = t * value d P π + (1 - t) * value d Q π := by
  have hP := integrable_maxScore d P.hasDensity_likelihood π
  have hQ := integrable_maxScore d Q.hasDensity_likelihood π
  have hm : Measurable fun x : X ⊕ Y =>
      d.maxScore fun i => π i * Sum.elim P.likelihood Q.likelihood x i :=
    d.continuous_maxScore.measurable.comp (measurable_pi_iff.2 fun i =>
      ((hasDensity_mix t P Q).measurable i).const_mul _)
  rw [value_eq_integral d (hasDensity_mix t P Q), value_eq_integral d P.hasDensity_likelihood,
    value_eq_integral d Q.hasDensity_likelihood]
  change ∫ x, (fun x : X ⊕ Y => d.maxScore fun i => π i * Sum.elim P.likelihood Q.likelihood x i) x
    ∂(mixBase t P Q) = _
  rw [mixBase, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_map measurable_inl.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_inr.aemeasurable hm.aestronglyMeasurable]
  · simp [ENNReal.toReal_ofReal t.2.1, ENNReal.toReal_ofReal (sub_nonneg.2 t.2.2)]
  · refine Integrable.smul_measure ?_ (by simp)
    exact (integrable_map_measure hm.aestronglyMeasurable measurable_inl.aemeasurable).2 hP
  · refine Integrable.smul_measure ?_ (by simp)
    exact (integrable_map_measure hm.aestronglyMeasurable measurable_inr.aemeasurable).2 hQ

end Experiment

end MathEconLib.Information
