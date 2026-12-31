/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.EqualValues.Strata
public import EveryPrior.EqualValues.Endpoints
public import EveryPrior.Experiment.Comparison

/-!
# Equal values at every prior

Suppose each known state has a unique optimal payoff vector in `d`. Two experiments have the
same value in `d` at every prior if and only if their posterior laws agree when restricted to the
beliefs that leave the decision open. Equivalently, `Q` lies between the two endpoints of `P`
defined in `EveryPrior.EqualValues.Endpoints`.

## Main statements

* `recover_likelihoods`: **Lemma 2**, the mixed moments and likelihood-ratio laws.
* `sameValue_tfae`: the equivalence of (i), (ii) and (iii) in **Theorem 1**. The last part of the
  theorem, on when all experiments in the interval are equivalent, is
  `forall_between_blackwellEquiv_iff` in `EveryPrior.EqualValues.Transfer`.
* `SameValue.restrict_eq`, `between_of_restrict_eq`, `value_eq_of_mem_interval`: the three
  implications (i) ⇒ (ii) ⇒ (iii) ⇒ (i).
* `SameValue.value_eq` in `EveryPrior.Experiment.Comparison` extends equality to the boundary.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Theorem 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace Filter Topology MathEconLib.Probability
open scoped ENNReal NNReal

namespace MathEconLib.Information

variable {Ω X Y A B : Type*} [Fintype Ω] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A]
  [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B]
  [BorelSpace B] [Nonempty B]

section Interaction

variable [DecidableEq Ω]

/-- If the integrals of `f(y ⊙ b)` agree for every `y ≥ 0`, then so do those of `f_S(y ⊙ b)`. -/
lemma integral_interaction_congr {f : (Ω → ℝ) → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    {μ ν : Measure (FinDist Ω)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ y : Ω → ℝ, (∀ i, 0 ≤ y i) →
      ∫ b, f (fun i => y i * b i) ∂μ = ∫ b, f (fun i => y i * b i) ∂ν)
    (S : Finset Ω) (y : Ω → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∫ b, interaction f S (fun i => y i * b i) ∂μ
      = ∫ b, interaction f S (fun i => y i * b i) ∂ν := by
  have h1 : ∀ (T : Finset Ω) (b : FinDist Ω),
      Set.indicator ↑T (fun i => y i * b i) = fun i => Set.indicator ↑T y i * b i := fun T b => by
    ext i; simp only [Set.indicator]; split_ifs <;> simp
  have key : ∀ (κ : Measure (FinDist Ω)) [IsFiniteMeasure κ],
      ∫ b, interaction f S (fun i => y i * b i) ∂κ
        = ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * ∫ b, f (fun i => Set.indicator ↑T y i
          * b i) ∂κ := by
    intro κ _
    simp only [interaction, h1]
    rw [integral_finsetSum _ fun T _ =>
      (integrable_comp_mul_belief hf (Set.indicator_nonneg fun i _ => hy i) κ).const_mul _]
    exact Finset.sum_congr rfl fun T _ => integral_const_mul _ _
  rw [key μ, key ν]
  exact Finset.sum_congr rfl fun T _ => by rw [h _ (Set.indicator_nonneg fun i _ => hy i)]

omit [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] in
/-- The joint part of the loss satisfies the assumptions of Lemma 2, with `β = 1`. -/
private lemma isJointKernel_loss (d : DecisionProblem Ω A) [d.Continuous] (S : Finset Ω) :
    IsJointKernel (interaction d.loss S) S 1 where
  continuousOn := continuousOn_interaction d.continuous_loss.continuousOn S
  homogeneousOn := HomogeneousOn.interaction (fun _ ht y _ => d.loss_smul ht y) S
  eq_zero _ _ _ hi h := interaction_eq_zero_of_apply_eq_zero _ hi h
  indicator y _ := interaction_indicator _ S y
  growth := by
    obtain ⟨C, hC0, hC⟩ := d.exists_loss_lipschitz
    refine ⟨2 ^ Fintype.card Ω * C, by positivity, fun y hy i _ j hj _ _ _ => ?_⟩
    have := abs_interaction_le hC0 hC hj y
    rwa [sub_self, Real.rpow_zero, Real.rpow_one, one_mul, ← abs_of_nonneg (hy j)]

/-- The joint part of a homogeneous Lipschitz function satisfies the kernel assumptions.
Only the restriction to nonnegative weights enters the bound. -/
private lemma isJointKernel_interaction {f : (Ω → ℝ) → ℝ} (hf : HomogeneousOn f)
    {C : ℝ≥0} (hC : LipschitzOnWith C f (Set.Ici 0)) (S : Finset Ω) :
    IsJointKernel (interaction f S) S 1 where
  continuousOn := continuousOn_interaction hC.continuousOn S
  homogeneousOn := hf.interaction S
  eq_zero _ _ _ hi h := interaction_eq_zero_of_apply_eq_zero _ hi h
  indicator y _ := interaction_indicator _ S y
  growth := by
    refine ⟨2 ^ Fintype.card Ω * (C : ℝ), by positivity, fun y hy _ _ j hj _ _ _ => ?_⟩
    rw [sub_self, Real.rpow_zero, Real.rpow_one, one_mul, mul_assoc]
    refine (abs_interaction_le_of_forall f hj y (B := C * y j) ?_).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ _))
        (mul_nonneg (by positivity) (hy j)))
    intro T hT
    have hjT : j ∉ T := fun h => Finset.notMem_erase j S (hT h)
    have hmem : ∀ R : Finset Ω, Set.indicator ↑R y ∈ Set.Ici 0 :=
      fun R => Set.indicator_nonneg fun i _ => hy i
    rw [← Real.dist_eq]
    refine le_trans (b := (C : ℝ) * dist (Set.indicator ↑(insert j T) y) (Set.indicator ↑T y))
      ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · apply hC.dist_le_mul <;> exact hmem _
    refine (dist_pi_le_iff (hy j)).2 fun l => ?_
    by_cases he : l = j
    · subst l
      simp [Set.indicator, hjT, abs_of_nonneg (hy j)]
    · have hj0 : 0 ≤ y j := hy j
      simp [Set.indicator, he, hj0]

/-- The ordinary likelihood-ratio law in Lemma 2, weighted by the reference state. -/
noncomputable def likelihoodRatioLaw (S : Finset Ω) (k : Ω) (μ : Measure (FinDist Ω)) :
    Measure (OtherStates S k → ℝ) :=
  ((μ.restrict (positiveOn S)).withDensity fun b => ENNReal.ofReal (b k)).map
    (fun b => fun i : OtherStates S k => b i / b k)

/-- Exponentiation converts the log ratios into ordinary ratios on the positive stratum. -/
lemma likelihoodRatioLaw_eq_map {S : Finset Ω} {k : Ω} (hk : k ∈ S) (μ : Measure (FinDist Ω)) :
    likelihoodRatioLaw S k μ = (ratioLaw S k μ).map
      (fun r : OtherStates S k → ℝ => fun i => Real.exp (r i)) := by
  have hm : Measurable (fun r : OtherStates S k → ℝ => fun i => Real.exp (r i)) := by fun_prop
  rw [ratioLaw, Measure.map_map hm measurable_logRatio, likelihoodRatioLaw]
  have hae : ∀ᵐ b ∂μ.restrict (positiveOn S), b ∈ positiveOn S :=
    ae_restrict_mem (measurableSet_positiveOn S)
  refine Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le ?_)
  refine hae.mono fun b hb => funext fun i => ?_
  exact (Real.exp_log (div_pos (hb i (Finset.mem_of_mem_erase i.2)) (hb k hk))).symm

/-- **Lemma 2.** A nonzero interaction identifies both the mixed moments and the
reference-weighted laws of the ordinary likelihood ratios. -/
theorem recover_likelihoods {f : (Ω → ℝ) → ℝ} (hf : HomogeneousOn f)
    {C : ℝ≥0} (hC : LipschitzOnWith C f (Set.Ici 0)) {S : Finset Ω} (hS : 2 ≤ S.card)
    (h0 : ∃ y, (∀ i, 0 ≤ y i) ∧ interaction f S y ≠ 0)
    {μ ν : Measure (FinDist Ω)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ y : Ω → ℝ, (∀ i, 0 ≤ y i) →
      ∫ b, f (fun i => y i * b i) ∂μ = ∫ b, f (fun i => y i * b i) ∂ν) :
    (∀ α : Ω → ℝ, (∀ i ∈ S, 0 < α i) → ∑ i ∈ S, α i = 1 →
      ∫ b, ∏ i ∈ S, b i ^ α i ∂μ = ∫ b, ∏ i ∈ S, b i ^ α i ∂ν) ∧
    ∀ k ∈ S, likelihoodRatioLaw S k μ = likelihoodRatioLaw S k ν := by
  have hs : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have ht : 1 - 1 / (S.card : ℝ) < 1 := sub_lt_self _ (one_div_pos.2 hs)
  have hF := isJointKernel_interaction hf hC S
  have heq := integral_interaction_congr hC.continuousOn h S
  refine ⟨fun _ hα h1 => integral_prod_rpow_eq hF le_rfl ht h0 heq hα h1, fun k hk => ?_⟩
  rw [likelihoodRatioLaw_eq_map hk, likelihoodRatioLaw_eq_map hk,
    recover_ratioLaw hF le_rfl ht hk h0 heq]

end Interaction

variable [Nonempty Ω] {d : DecisionProblem Ω A} [d.Continuous] {g : DecisionProblem Ω B}
  [g.Continuous] {P : Experiment Ω X} {Q : Experiment Ω Y}

omit [StandardBorelSpace X] [StandardBorelSpace Y] in
/-- **Theorem 1, (i) ⇒ (ii).** Under `UniqueOptimal`, equal values at every prior determine the
restriction of the posterior law to beliefs that leave the decision open. -/
theorem SameValue.restrict_eq (hd : d.UniqueOptimal) (h : P ∼[d] Q) :
    P.signalDist.restrict d.undecidedBeliefs = Q.signalDist.restrict d.undecidedBeliefs := by
  classical
  have hU : d.undecidedBeliefs
      = {b | beliefSupport b ∈ {S : Finset Ω | ∃ i ∈ S, ∃ j ∈ S, ¬ d.SameCell i j}} := by
    ext b; simp [DecisionProblem.undecidedBeliefs, mem_beliefSupport]
  rw [hU]
  refine restrict_eq_of_jointKernel ?_ ?_ ?_
  · rintro S ⟨i, hi, j, hj, hij⟩ T hST
    exact ⟨i, hST hi, j, hST hj, hij⟩
  · rintro S ⟨i, hi, -⟩
    exact ⟨i, hi⟩
  · rintro S ⟨i, hi, j, hj, hij⟩
    have hcard : 2 ≤ S.card :=
      Finset.one_lt_card.2 ⟨i, hi, j, hj, fun h => hij (h ▸ d.sameCell_self i)⟩
    refine ⟨interaction d.loss S, 1, isJointKernel_loss d S, le_rfl, ?_,
      (DecisionProblem.exists_interaction_loss_ne_zero_iff hd hcard).2 ⟨i, hi, j, hj, hij⟩, ?_⟩
    · have : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
      have := one_div_pos.2 this
      linarith
    · exact integral_interaction_congr d.continuous_loss.continuousOn h.integral_loss_eq S

omit [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [StandardBorelSpace X] in
/-- **Theorem 1, (ii) ⇒ (iii).** -/
theorem between_of_restrict_eq (hd : d.UniqueOptimal)
    (h : P.signalDist.restrict d.undecidedBeliefs = Q.signalDist.restrict d.undecidedBeliefs) :
    upperExperiment d P ⪰ᴮ Q ∧ Q ⪰ᴮ lowerExperiment d P :=
  ⟨(Experiment.relabel_ge_of_restrict_eq d.measurableSet_undecidedBeliefs _ h).trans
      upperExperiment_ge,
    (ge_lowerExperiment hd).trans
      (Experiment.relabel_ge_of_restrict_eq d.measurableSet_undecidedBeliefs _ h.symm)⟩

omit [StandardBorelSpace Y] [StandardBorelSpace X] in
/-- The value of an experiment in the interval, in `d` itself. -/
lemma value_eq_of_between (hd : d.UniqueOptimal) (h₁ : upperExperiment d P ⪰ᴮ Q)
    (h₂ : Q ⪰ᴮ lowerExperiment d P) (π : FinDist Ω) :
    value d Q π = value d (lowerExperiment d P) π :=
  le_antisymm ((h₁.value_le d π).trans_eq (value_upperExperiment_eq_value_lowerExperiment hd π))
    (h₂.value_le d π)

omit [StandardBorelSpace Y] in
/-- **Theorem 1, (iii) ⇒ (i).** The values even agree at the priors without full support. -/
theorem value_eq_of_mem_interval (hd : d.UniqueOptimal) (h₁ : upperExperiment d P ⪰ᴮ Q)
    (h₂ : Q ⪰ᴮ lowerExperiment d P) (π : FinDist Ω) : value d P π = value d Q π := by
  rw [value_eq_of_between hd h₁ h₂,
    value_eq_of_between hd upperExperiment_ge (ge_lowerExperiment hd)]

/-- **Theorem 1 (Equal values).** Suppose each known state has a unique optimal payoff vector
in `d`. Equality of values at all priors is equivalent to equality of the posterior laws restricted
to `U_d`. Both are equivalent to `Q` lying between `P_d^-` and `P_d^+` in the Blackwell order. -/
theorem sameValue_tfae (hd : d.UniqueOptimal) (P : Experiment Ω X) (Q : Experiment Ω Y) :
    [P ∼[d] Q,
      P.signalDist.restrict d.undecidedBeliefs = Q.signalDist.restrict d.undecidedBeliefs,
      upperExperiment d P ⪰ᴮ Q ∧ Q ⪰ᴮ lowerExperiment d P].TFAE := by
  tfae_have 1 → 2 := fun h => h.restrict_eq hd
  tfae_have 2 → 3 := between_of_restrict_eq hd
  tfae_have 3 → 1 := fun h π _ => value_eq_of_mem_interval hd h.1 h.2 π
  tfae_finish

end MathEconLib.Information
