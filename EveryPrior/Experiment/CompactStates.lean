/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Garbling
public import EveryPrior.ForMathlib.CommonKernel
public import EveryPrior.ForMathlib.Kernel
public import EveryPrior.ForMathlib.TotalVariation
public import MathEconLib.Probability.FinDist.Measure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Experiments on a compact state space

The state space `Ω` and the action space are compact metrizable spaces, payoffs are jointly
continuous, and the distribution of the signal varies continuously in total variation with the
state. A prior is a probability measure on `Ω`, and `ProbabilityMeasure Ω` has the topology of weak
convergence.

## Main definitions

* `DecisionProblem.JointlyContinuous`: the payoff is continuous in the action and the state.
* `Experiment.TVContinuous`: the distribution of the signal is continuous in the state in total
  variation, which is Mathlib's `tvDist`.
* `bayesValue d P m`: the value at a prior `m : Measure Ω`.
* `DecisionProblem.restrict`, `Experiment.restrict`, `finitePrior`: a family of states `t i`, and
  priors on it.

## Main statements

* `continuous_bayesValue`: value is weakly continuous in the prior.
* `blackwellGE_iff_forall_finset`: with separable states and total variation continuity, a single
  garbling exists if and only if there is one on each finite restriction.
* `BlackwellGE.bayesValue_le`: a garbling is never more valuable.
* `value_eq_bayesValue`, `value_restrict`: for finitely many states, `bayesValue` is `value`.
* `Experiment.tvContinuous_iff`: `P` is continuous in total variation if and only if
  `sup_E |P_ω'(E) - P_ω(E)| → 0` as `ω' → ω`.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section S.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace MathEconLib.Probability
open scoped BoundedContinuousFunction unitInterval

namespace MathEconLib.Information

variable {Ω A X Y ι : Type*}

/-! ### Definitions -/

/-- The payoff is jointly continuous in the action and the state. -/
protected class DecisionProblem.JointlyContinuous [TopologicalSpace Ω] [TopologicalSpace A]
    (d : DecisionProblem Ω A) : Prop where
  continuous_uncurry : Continuous fun z : A × Ω => d.payoff z.1 z.2

/-- The distribution of the signal varies continuously with the state in total variation. -/
protected class Experiment.TVContinuous [TopologicalSpace Ω] [MeasurableSpace X]
    (P : Experiment Ω X) : Prop where
  tendsto_tvDist : ∀ ω, Tendsto (fun ω' => tvDist (P.law ω') (P.law ω)) (𝓝 ω) (𝓝 0)

/-- The value of `P` in `d` at a prior `m` on an arbitrary measurable space of states: the supremum
of expected payoffs over measurable decision rules. -/
noncomputable def bayesValue [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace X]
    (d : DecisionProblem Ω A) (P : Experiment Ω X) (m : Measure Ω) : ℝ :=
  ⨆ δ : {δ : X → A // Measurable δ}, ∫ ω, rulePayoff d P δ.1 ω ∂m

/-- The decision problem with the states `t i`. -/
def DecisionProblem.restrict (d : DecisionProblem Ω A) (t : ι → Ω) : DecisionProblem ι A where
  payoff a i := d.payoff a (t i)

/-- The experiment with the states `t i`. -/
def Experiment.restrict [MeasurableSpace X] (P : Experiment Ω X) (t : ι → Ω) : Experiment ι X where
  law i := P.law (t i)

/-- Continuity in total variation in terms of the probabilities of events:
`sup_E |P_ω'(E) - P_ω(E)| → 0` as `ω' → ω`. -/
lemma Experiment.tvContinuous_iff [TopologicalSpace Ω] [MeasurableSpace X] {P : Experiment Ω X} :
    P.TVContinuous ↔ ∀ ω, ∀ ε > 0, ∀ᶠ ω' in 𝓝 ω, ∀ E, MeasurableSet E →
      |(P.law ω').real E - (P.law ω).real E| ≤ ε := by
  constructor
  · intro h ω ε hε
    filter_upwards [(h.tendsto_tvDist ω).eventually_lt_const (u := 2 * ε) (by positivity)]
      with ω' h' E hE
    linarith [abs_real_sub_real_le_tvDist_div_two (μ := P.law ω') (ν := P.law ω) hE]
  · refine fun h => ⟨fun ω => ?_⟩
    refine (nhds_basis_Icc_pos (0 : ℝ)).tendsto_right_iff.2 fun ε hε => ?_
    filter_upwards [h ω (ε / 2) (half_pos hε)] with ω' h'
    exact ⟨by linarith [tvDist_nonneg (μ := P.law ω') (ν := P.law ω)],
      by linarith [tvDist_le_two_mul h']⟩

section Topological

variable [TopologicalSpace Ω] [TopologicalSpace A]

instance (d : DecisionProblem Ω A) [h : d.JointlyContinuous] : d.Continuous :=
  ⟨fun _ => h.continuous_uncurry.comp (Continuous.prodMk_left _)⟩

instance (d : DecisionProblem Ω A) [d.Continuous] (t : ι → Ω) : (d.restrict t).Continuous :=
  ⟨fun i => d.continuous_payoff (t i)⟩

private lemma DecisionProblem.exists_payoff_bound_of_compactSpace [CompactSpace Ω] [CompactSpace A]
    (d : DecisionProblem Ω A) [h : d.JointlyContinuous] :
    ∃ C, 0 ≤ C ∧ ∀ a ω, |d.payoff a ω| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous_uncurry.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun a ω => (hC (a, ω) (Set.mem_univ _)).trans (le_max_left _ _)⟩

/-- Payoffs are equicontinuous in the state. -/
private lemma DecisionProblem.eventually_abs_payoff_sub_le [CompactSpace A]
    (d : DecisionProblem Ω A) [h : d.JointlyContinuous] (ω : Ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ω' in 𝓝 ω, ∀ a, |d.payoff a ω' - d.payoff a ω| ≤ ε := by
  have h1 : ∀ a ∈ (Set.univ : Set A), ∀ᶠ z : Ω × A in 𝓝 (ω, a),
      |d.payoff z.2 z.1 - d.payoff z.2 ω| < ε := fun a _ => by
    have hc : Continuous fun z : Ω × A => |d.payoff z.2 z.1 - d.payoff z.2 ω| :=
      ((h.continuous_uncurry.comp (continuous_snd.prodMk continuous_fst)).sub
        ((d.continuous_payoff ω).comp continuous_snd)).abs
    exact (hc.tendsto (ω, a)).eventually_lt_const (by simpa using hε)
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun ω' a => |d.payoff a ω' - d.payoff a ω| < ε) h1] with ω' h' a
  exact (h' a (Set.mem_univ a)).le

end Topological

/-! ### Value is continuous in the prior -/

section CompactSpace

variable [TopologicalSpace Ω] [CompactSpace Ω] [MetrizableSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A] [MeasurableSpace X] [MeasurableSpace Y]
  (d : DecisionProblem Ω A) [d.JointlyContinuous] (P : Experiment Ω X) [P.TVContinuous]

omit [TopologicalSpace Ω] [CompactSpace Ω] [MetrizableSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
  [Nonempty A] [d.JointlyContinuous] [P.TVContinuous] in
private lemma abs_rulePayoff_le {C : ℝ} (hC : ∀ a ω, |d.payoff a ω| ≤ C) (δ : X → A) (ω : Ω) :
    |rulePayoff d P δ ω| ≤ C := abs_integral_le_of_forall_abs_le fun _ => hC _ _

omit [MetrizableSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [MetrizableSpace A] [Nonempty A] in
/-- The payoffs of all decision rules are equicontinuous in the state. -/
private lemma eventually_abs_rulePayoff_sub_le (ω : Ω) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ω' in 𝓝 ω,
    ∀ δ : X → A, Measurable δ → |rulePayoff d P δ ω' - rulePayoff d P δ ω| ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := d.exists_payoff_bound_of_compactSpace
  have h1 := d.eventually_abs_payoff_sub_le ω (half_pos hε)
  have h2 := (Experiment.TVContinuous.tendsto_tvDist (P := P) ω).eventually_lt_const
    (u := ε / (2 * (C + 1))) (by positivity)
  filter_upwards [h1, h2] with ω' h3 h4 δ hδ
  have hint : ∀ ω₁ ω₂, Integrable (fun x => d.payoff (δ x) ω₁) (P.law ω₂) := fun ω₁ ω₂ =>
    Integrable.of_bound (d.measurable_payoff_comp hδ ω₁).aestronglyMeasurable C
      (Eventually.of_forall fun x => hC _ _)
  have h5 : |∫ x, d.payoff (δ x) ω' ∂P.law ω' - ∫ x, d.payoff (δ x) ω ∂P.law ω'| ≤ ε / 2 := by
    rw [← integral_sub (hint _ _) (hint _ _)]
    exact abs_integral_le_of_forall_abs_le fun x => h3 (δ x)
  have h6 := abs_integral_sub_integral_le_mul_tvDist (μ := P.law ω') (ν := P.law ω) hC0
    (d.measurable_payoff_comp hδ ω) fun x => hC _ _
  have h7 : C * tvDist (P.law ω') (P.law ω) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left h4.le hC0).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h8 := abs_add_le (∫ x, d.payoff (δ x) ω' ∂P.law ω' - ∫ x, d.payoff (δ x) ω ∂P.law ω')
    (∫ x, d.payoff (δ x) ω ∂P.law ω' - ∫ x, d.payoff (δ x) ω ∂P.law ω)
  rw [sub_add_sub_cancel] at h8
  exact h8.trans (by linarith)

omit [MetrizableSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [MetrizableSpace A] [Nonempty A] in
private lemma continuous_rulePayoff {δ : X → A} (hδ : Measurable δ) : Continuous
    (rulePayoff d P δ) := by
  refine continuous_iff_continuousAt.2 fun ω => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_abs_rulePayoff_sub_le d P ω (half_pos hε)] with ω' h
  rw [Real.dist_eq]
  exact (h δ hδ).trans_lt (half_lt_self hε)

/-- The payoffs of the decision rules, as continuous functions of the state. -/
private noncomputable def rulePayoffSet : Set (Ω →ᵇ ℝ) :=
  {f | ∃ δ : X → A, Measurable δ ∧ ∀ ω, f ω = rulePayoff d P δ ω}

omit [MetrizableSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [MetrizableSpace A] [Nonempty A] in
private lemma isCompact_closure_rulePayoffSet : IsCompact (closure (rulePayoffSet d P)) := by
  obtain ⟨C, hC0, hC⟩ := d.exists_payoff_bound_of_compactSpace
  refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-C) C) isCompact_Icc _ ?_ ?_
  · rintro f ω ⟨δ, -, h⟩
    rw [h ω]; exact abs_le.1 (abs_rulePayoff_le d P hC δ ω)
  · intro ω
    refine Metric.equicontinuousAt_iff_right.2 fun ε hε => ?_
    filter_upwards [eventually_abs_rulePayoff_sub_le d P ω (half_pos hε)] with ω' h
    rintro ⟨f, δ, hδ, hf⟩
    simp only [hf, dist_comm (rulePayoff d P δ ω), Real.dist_eq]
    exact (h δ hδ).trans_lt (half_lt_self hε)

omit [CompactSpace Ω] [MetrizableSpace Ω] in
/-- The expected value of a function is jointly continuous in the function and the distribution. -/
private lemma continuous_integral_prod : Continuous fun z : ProbabilityMeasure Ω × (Ω →ᵇ ℝ) =>
    ∫ ω, z.2 ω ∂(z.1 : Measure Ω) := by
  refine continuous_iff_continuousAt.2 fun ⟨m, f⟩ => Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 : ∀ᶠ m' : ProbabilityMeasure Ω in 𝓝 m,
      dist (∫ ω, f ω ∂(m' : Measure Ω)) (∫ ω, f ω ∂(m : Measure Ω)) < ε / 2 :=
    Metric.tendsto_nhds.1 (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id f)
      _ (half_pos hε)
  have h2 : ∀ᶠ f' in 𝓝 f, dist f' f < ε / 2 := Metric.ball_mem_nhds f (half_pos hε)
  rw [nhds_prod_eq]
  filter_upwards [h1.prod_mk h2] with ⟨m', f'⟩ ⟨h3, h4⟩
  have h5 : dist (∫ ω, f' ω ∂(m' : Measure Ω)) (∫ ω, f ω ∂(m' : Measure Ω)) ≤ dist f' f := by
    rw [Real.dist_eq, ← integral_sub (f'.integrable _) (f.integrable _)]
    exact abs_integral_le_of_forall_abs_le fun ω => (Real.dist_eq _ _).symm.trans_le
      (f'.dist_coe_le_dist ω)
  exact (dist_triangle _ _ _).trans_lt (by linarith)

omit [MetrizableSpace Ω] [MetrizableSpace A] in
private lemma bayesValue_eq_sSup (m : ProbabilityMeasure Ω) :
    bayesValue d P m
      = sSup ((fun f : Ω →ᵇ ℝ => ∫ ω, f ω ∂(m : Measure Ω)) '' closure (rulePayoffSet d P)) := by
  have hc : Continuous fun f : Ω →ᵇ ℝ => ∫ ω, f ω ∂(m : Measure Ω) :=
    continuous_integral_prod.comp (continuous_const.prodMk continuous_id)
  have hne : (rulePayoffSet d P).Nonempty :=
    ⟨BoundedContinuousFunction.mkOfCompact ⟨_, continuous_rulePayoff d P
      (measurable_const (a := Classical.arbitrary A))⟩, _, measurable_const, fun _ => rfl⟩
  have h1 : bayesValue d P m
      = sSup ((fun f : Ω →ᵇ ℝ => ∫ ω, f ω ∂(m : Measure Ω)) '' rulePayoffSet d P) := by
    rw [bayesValue, iSup]
    congr 1
    ext r
    constructor
    · rintro ⟨⟨δ, hδ⟩, rfl⟩
      exact ⟨BoundedContinuousFunction.mkOfCompact ⟨_, continuous_rulePayoff d P hδ⟩,
        ⟨δ, hδ, fun _ => rfl⟩, rfl⟩
    · rintro ⟨f, ⟨δ, hδ, hf⟩, rfl⟩
      exact ⟨⟨δ, hδ⟩, by simp only [hf]⟩
  have hb : BddAbove
      ((fun f : Ω →ᵇ ℝ => ∫ ω, f ω ∂(m : Measure Ω)) '' closure (rulePayoffSet d P)) :=
    ((isCompact_closure_rulePayoffSet d P).image hc).bddAbove
  rw [h1]
  refine le_antisymm (csSup_le_csSup hb (hne.image _) (Set.image_mono subset_closure)) ?_
  refine csSup_le (hne.closure.image _) ?_
  rintro r ⟨f, hf, rfl⟩
  have h2 := image_closure_subset_closure_image hc ⟨f, hf, rfl⟩
  exact closure_minimal (fun r hr => le_csSup (hb.mono (Set.image_mono subset_closure)) hr)
    isClosed_Iic h2

omit [MetrizableSpace Ω] [MetrizableSpace A] in
/-- Value is weakly continuous in the prior. -/
theorem continuous_bayesValue :
    Continuous fun m : ProbabilityMeasure Ω => bayesValue d P m := by
  have h1 := (isCompact_closure_rulePayoffSet d P).continuous_sSup
    (f := fun (m : ProbabilityMeasure Ω) (f : Ω →ᵇ ℝ) => ∫ ω, f ω ∂(m : Measure Ω))
    continuous_integral_prod
  exact h1.congr fun m => (bayesValue_eq_sSup d P m).symm

/-! ### Garblings do not raise value -/

variable {d P}

omit [MetrizableSpace Ω] [BorelSpace Ω] [MetrizableSpace A] [BorelSpace A] [Nonempty A]
  [P.TVContinuous] in
private lemma le_bayesValue {δ : X → A} (hδ : Measurable δ) (m : ProbabilityMeasure Ω) :
    ∫ ω, rulePayoff d P δ ω ∂(m : Measure Ω) ≤ bayesValue d P m := by
  obtain ⟨C, hC0, hC⟩ := d.exists_payoff_bound_of_compactSpace
  refine le_ciSup (f := fun δ : {δ : X → A // Measurable δ} =>
    ∫ ω, rulePayoff d P δ.1 ω ∂(m : Measure Ω)) ⟨C, ?_⟩ ⟨δ, hδ⟩
  rintro _ ⟨δ, rfl⟩
  exact le_of_abs_le (abs_integral_le_of_forall_abs_le fun ω => abs_rulePayoff_le d P hC δ.1 ω)

variable {Q : Experiment Ω Y}

omit [MetrizableSpace A] in
/-- A garbling is never more valuable. -/
theorem BlackwellGE.bayesValue_le [StandardBorelSpace Y] (h : P ⪰ᴮ Q) (d : DecisionProblem Ω A)
    [d.JointlyContinuous] (m : ProbabilityMeasure Ω) : bayesValue d Q m ≤ bayesValue d P m := by
  obtain ⟨G, hG, hQ⟩ := h
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure (m : Measure Ω)
  have : Nonempty Y := nonempty_of_isProbabilityMeasure (Q.law (Classical.arbitrary Ω))
  have : Nonempty {δ : Y → A // Measurable δ} :=
    ⟨⟨fun _ => Classical.arbitrary _, measurable_const⟩⟩
  obtain ⟨C, hC0, hC⟩ := d.exists_payoff_bound_of_compactSpace
  -- implement the garbling with a uniform draw
  obtain ⟨f, hf, hfG⟩ := Kernel.exists_measurable_map_eq_unitInterval G
  refine ciSup_le fun ⟨δ, hδ⟩ => ?_
  have hδu : ∀ u : I, Measurable fun x => δ (f x u) := fun u =>
    hδ.comp (hf.comp measurable_prodMk_right)
  have hφ : ∀ ω, Measurable fun z : X × I => d.payoff (δ (f z.1 z.2)) ω := fun ω =>
    (d.measurable_payoff_comp hδ ω).comp hf
  have hrisk : ∀ ω, rulePayoff d Q δ ω
      = ∫ u : I, rulePayoff d P (fun x => δ (f x u)) ω := fun ω => by
    have h1 : ∀ x, ∫ z, d.payoff (δ z) ω ∂G x = ∫ u : I, d.payoff (δ (f x u)) ω := fun x => by
      rw [← hfG x]
      exact integral_map (hf.comp measurable_prodMk_left).aemeasurable
        (d.measurable_payoff_comp hδ ω).aestronglyMeasurable
    rw [rulePayoff, hQ ω, integral_bind_of_bounded _ G (d.measurable_payoff_comp hδ ω)
      fun z => hC _ _]
    simp only [h1]
    exact integral_integral_swap (Integrable.of_bound (hφ ω).aestronglyMeasurable C
      (Eventually.of_forall fun z => hC _ _))
  have hjoint : Measurable (Function.uncurry fun (ω : Ω) (u : I) =>
      rulePayoff d P (fun x => δ (f x u)) ω) :=
    measurable_uncurry_of_continuous_of_measurable (fun u => continuous_rulePayoff d P (hδu u))
      fun ω => (hφ ω).stronglyMeasurable.integral_prod_left'.measurable
  simp only [hrisk]
  rw [integral_integral_swap (Integrable.of_bound hjoint.aestronglyMeasurable C
    (Eventually.of_forall fun z => abs_rulePayoff_le d P hC _ _))]
  have hint : Integrable (fun u : I =>
      ∫ ω, rulePayoff d P (fun x => δ (f x u)) ω ∂(m : Measure Ω)) :=
    Integrable.of_bound hjoint.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable C
      (Eventually.of_forall fun u => abs_integral_le_of_forall_abs_le fun ω =>
        abs_rulePayoff_le d P hC _ ω)
  refine (integral_mono hint (integrable_const (bayesValue d P m)) fun u =>
    le_bayesValue (hδu u) m).trans_eq ?_
  simp

end CompactSpace

/-! ### Finitely many states -/

section Restrict

variable [Fintype ι] [MeasurableSpace Ω]

/-- The pushforward of `π` along `t`. When states repeat, their weights add. -/
noncomputable def finitePrior (t : ι → Ω) (π : FinDist ι) : ProbabilityMeasure Ω :=
  ⟨∑ i, ENNReal.ofReal (π i) • Measure.dirac (t i), ⟨by
    have h1 : ∑ i, π i = 1 := π.2.2
    have h0 : ∀ i, 0 ≤ π i := π.2.1
    simp only [_root_.sum_apply, _root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i, h1, ENNReal.ofReal_one]⟩⟩

/-- The mass of a state is the sum of the weights of the indices that map to it. -/
lemma finitePrior_apply_singleton [MeasurableSingletonClass Ω] [DecidableEq Ω]
    (t : ι → Ω) (π : FinDist ι) (ω : Ω) :
    (finitePrior t π : Measure Ω) {ω} = ∑ i, if t i = ω then ENNReal.ofReal (π i) else 0 := by
  change (∑ i, ENNReal.ofReal (π i) • Measure.dirac (t i) : Measure Ω) {ω} = _
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases h : t i = ω <;> simp [Set.indicator, h]

private lemma integral_finitePrior [MeasurableSingletonClass Ω] (t : ι → Ω) (π : FinDist ι)
    (f : Ω → ℝ) : ∫ ω, f ω ∂(finitePrior t π : Measure Ω) = ∑ i, π i * f (t i) := by
  change ∫ ω, f ω ∂∑ i, ENNReal.ofReal (π i) • Measure.dirac (t i) = _
  rw [integral_finsetSum_measure fun i _ => (integrable_dirac (by simp)).smul_measure (by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : 0 ≤ π i := π.2.1 i
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal h0, smul_eq_mul]

/-- The value on a finite family of states is the value at the corresponding prior on `Ω`. -/
lemma value_restrict [MeasurableSingletonClass Ω] [MeasurableSpace A] [MeasurableSpace X]
    (d : DecisionProblem Ω A) (P : Experiment Ω X) (t : ι → Ω) (π : FinDist ι) :
    value (d.restrict t) (P.restrict t) π = bayesValue d P (finitePrior t π) := by
  refine congrArg iSup (funext fun δ => ?_)
  rw [integral_finitePrior]
  rfl

/-- For finitely many states, `value` is `bayesValue` at the corresponding probability measure. -/
lemma value_eq_bayesValue [Fintype Ω] [MeasurableSingletonClass Ω] [MeasurableSpace A]
    [MeasurableSpace X] (d : DecisionProblem Ω A) (P : Experiment Ω X) (π : FinDist Ω) :
    value d P π = bayesValue d P π.toMeasure := by
  refine congrArg iSup (funext fun δ => ?_)
  rw [← FinDist.expect_eq_integral]
  rfl

end Restrict

/-! ### One garbling for all states -/

section Garbling

variable [TopologicalSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {P : Experiment Ω X} [P.TVContinuous] {Q : Experiment Ω Y} [Q.TVContinuous]

/-- If the garbling identity holds for a dense set of states, then it holds for all states. -/
private lemma blackwellGE_of_dense {G : Kernel X Y} [IsMarkovKernel G] {D : Set Ω}
    (hD : Dense D) (h : ∀ ω ∈ D, Q.law ω = (P.law ω).bind G) : P ⪰ᴮ Q := by
  refine ⟨G, inferInstance, fun ω => ?_⟩
  refine Measure.ext fun E hE => (measureReal_eq_measureReal_iff).1 ?_
  have h1 : ∀ ω, ((P.law ω).bind G).real E = ∫ x, (G x).real E ∂P.law ω := fun ω => by
    rw [measureReal_def, Measure.bind_apply hE (Kernel.aemeasurable _)]
    exact (integral_toReal (G.measurable_coe hE).aemeasurable
      (Eventually.of_forall fun x => measure_lt_top _ _)).symm
  have h2 : Continuous fun ω => (Q.law ω).real E := by
    refine continuous_iff_continuousAt.2 fun ω => tendsto_iff_dist_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun ω' => ?_)
      (by simpa using (Experiment.TVContinuous.tendsto_tvDist (P := Q) ω).div_const 2)
    rw [Real.dist_eq]
    exact abs_real_sub_real_le_tvDist_div_two (μ := Q.law ω') (ν := Q.law ω) hE
  have h3 : Continuous fun ω => ∫ x, (G x).real E ∂P.law ω := by
    refine continuous_iff_continuousAt.2 fun ω => tendsto_iff_dist_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun ω' => ?_)
      (by simpa using (Experiment.TVContinuous.tendsto_tvDist (P := P) ω).div_const 2)
    rw [Real.dist_eq]
    refine (abs_integral_sub_integral_le_of_nonneg (μ := P.law ω') (ν := P.law ω) zero_le_one
      (G.measurable_coe hE).ennreal_toReal
      (fun x => measureReal_nonneg) fun x => measureReal_le_one).trans_eq (one_mul _)
  rw [h1]
  exact congrFun (h2.ext_on hD h3 fun ω hω => by simp only; rw [h ω hω, h1]) ω

variable [SeparableSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [StandardBorelSpace Y]

/-- If `Q` is a garbling of `P` for every finite set of states, then it is a garbling of `P`. -/
theorem blackwellGE_of_forall_finset (h : ∀ S : Finset Ω, S.Nonempty →
    P.restrict (Subtype.val : S → Ω) ⪰ᴮ Q.restrict (Subtype.val : S → Ω)) : P ⪰ᴮ Q := by
  classical
  let ω₀ : Ω := Classical.arbitrary Ω
  have : Nonempty X := nonempty_of_isProbabilityMeasure (P.law ω₀)
  have : Nonempty Y := nonempty_of_isProbabilityMeasure (Q.law ω₀)
  -- replace the signals by elements of the Cantor space
  obtain ⟨e, he, hei⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  obtain ⟨e', he', hei'⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  have hemb := he.measurableEmbedding hei
  have hemb' := he'.measurableEmbedding hei'
  let s := TopologicalSpace.denseSeq Ω
  have : ∀ j, IsProbabilityMeasure ((P.law (s j)).map e) := fun j =>
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have : ∀ j, IsProbabilityMeasure ((Q.law (s j)).map e') := fun j =>
    (Measure.isProbabilityMeasure_map_iff he'.aemeasurable).2 inferInstance
  obtain ⟨Γ, hΓ, hΓq⟩ := Kernel.exists_common_kernel (fun j => (P.law (s j)).map e)
    (fun j => (Q.law (s j)).map e') fun k => by
      let S : Finset Ω := (Finset.range (k + 1)).image s
      obtain ⟨G, hG, hGq⟩ : ∃ G : Kernel X Y, IsMarkovKernel G ∧
          ∀ i : S, Q.law i = (P.law i).bind G := h S ⟨s 0, Finset.mem_image.2 ⟨0, by simp, rfl⟩⟩
      refine ⟨(G.map e').comap hemb.invFun hemb.measurable_invFun, ?_, fun j hj => ?_⟩
      · have := Kernel.IsMarkovKernel.map G he'
        infer_instance
      · rw [bind_comap_map _ he hemb.measurable_invFun hemb.leftInverse_invFun,
          ← Measure.map_comp _ G he']
        have hj' : s j ∈ S := Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩
        exact congrArg (Measure.map e') (hGq ⟨s j, hj'⟩).symm
  have := Kernel.IsMarkovKernel.map Γ hemb'.measurable_invFun
  refine blackwellGE_of_dense (G := (Γ.map hemb'.invFun).comap e he)
    (TopologicalSpace.denseRange_denseSeq Ω) ?_
  rintro _ ⟨j, rfl⟩
  have h1 : (P.law (s j)).bind ((Γ.map hemb'.invFun).comap e he)
      = ((P.law (s j)).map e).bind (Γ.map hemb'.invFun) := by
    ext E hE
    rw [Measure.bind_apply hE (Kernel.aemeasurable _),
      Measure.bind_apply hE (Kernel.aemeasurable _),
      lintegral_map ((Γ.map hemb'.invFun).measurable_coe hE) he]
    simp only [Kernel.comap_apply]
  change Q.law (s j) = (P.law (s j)).bind _
  rw [h1, ← Measure.map_comp _ Γ hemb'.measurable_invFun, hΓq j,
    Measure.map_map hemb'.measurable_invFun he', hemb'.leftInverse_invFun.comp_eq_id,
    Measure.map_id]

/-- For experiments continuous in total variation on a separable space, the Blackwell comparison
holds exactly when it holds on every nonempty finite set of states. -/
theorem blackwellGE_iff_forall_finset :
    P ⪰ᴮ Q ↔ ∀ S : Finset Ω, S.Nonempty →
      P.restrict (Subtype.val : S → Ω) ⪰ᴮ Q.restrict (Subtype.val : S → Ω) := by
  refine ⟨?_, blackwellGE_of_forall_finset⟩
  rintro ⟨G, hG, h⟩ S _
  exact ⟨G, hG, fun i => h i⟩

end Garbling

end MathEconLib.Information
