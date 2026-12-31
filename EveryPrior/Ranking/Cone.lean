/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Comparison
public import EveryPrior.Experiment.Constructions
public import EveryPrior.ForMathlib.Minimax
public import EveryPrior.ForMathlib.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# When comparisons in some problems imply comparisons in others

## Main definitions

* `RescaledSum 𝒟 C ψ`: `ψ` is a finite sum of rescaled losses `c ℓ_d(s ⊙ y)`, as in eq. (9), with
  `d ∈ 𝒟`, `s > 0` and weights `c ∈ C`.
* `Approximable 𝒟 C ℓ`: such sums approximate `ℓ` uniformly on `[0, 1]^n`.

## Main statements

* `sameValue_imp_iff_approximable`: **Proposition 1(i)**, on equal values.
* `rankGE_imp_iff_approximable`: **Proposition 1(ii)**, on rankings.
* `exists_finite_reversal`: the last part of Proposition 1(ii), on finite experiments.
* `sameValue_of_approximable`, `rankGE_of_approximable_nonneg`: the sufficient conditions, for any
  signal spaces.
* The variants ending in `_standardBorel` test only the paper’s standard Borel experiments.

## Implementation notes

The paper uses the Riesz representation theorem for signed weights and separates on a finite grid
for nonnegative weights. The proof here uses minimax on pairs of probability measures.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section 4.2 and Proposition 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace MathEconLib.Probability
open scoped ENNReal unitInterval

namespace MathEconLib.Information

universe u w

variable {Ω : Type u} [Fintype Ω]

/-! ### Sums of rescaled losses -/

/-- `ψ` is a finite sum of rescaled losses `c ℓ_d(s ⊙ ·)` of problems in `𝒟`, with weights in
`C`. -/
def RescaledSum (𝒟 : Set (CompactDecisionProblem Ω)) (C : Set ℝ) (ψ : (Ω → ℝ) → ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (c : K → ℝ) (d : K → CompactDecisionProblem Ω) (s : K → Ω → ℝ),
    (∀ k, c k ∈ C) ∧ (∀ k, d k ∈ 𝒟) ∧ (∀ k i, 0 < s k i) ∧
      ∀ y, ψ y = ∑ k, c k * (d k).problem.loss fun i => s k i * y i

/-- Finite sums of rescaled losses of problems in `𝒟`, with weights in `C`, approximate `ℓ`
uniformly on `[0, 1]^n`. -/
def Approximable (𝒟 : Set (CompactDecisionProblem Ω)) (C : Set ℝ) (ℓ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ ε > 0, ∃ ψ, RescaledSum 𝒟 C ψ ∧ ∀ y : Ω → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → |ψ y - ℓ y| ≤ ε

variable {𝒟 : Set (CompactDecisionProblem Ω)} {C : Set ℝ} {ψ φ : (Ω → ℝ) → ℝ}

namespace RescaledSum

/-- The empty sum. -/
lemma zero : RescaledSum 𝒟 C 0 :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, by simp, by simp, by simp, by simp⟩

/-- A sum with one term. -/
lemma single {d : CompactDecisionProblem Ω} (hd : d ∈ 𝒟) {c : ℝ} (hc : c ∈ C) {s : Ω → ℝ}
    (hs : ∀ i, 0 < s i) : RescaledSum 𝒟 C fun y => c * d.problem.loss fun i => s i * y i :=
  ⟨Unit, inferInstance, fun _ => c, fun _ => d, fun _ => s, by simp [hc], by simp [hd],
    by simp [hs], by simp⟩

/-- Sums can be added. -/
lemma add (h₁ : RescaledSum 𝒟 C ψ) (h₂ : RescaledSum 𝒟 C φ) : RescaledSum 𝒟 C (ψ + φ) := by
  obtain ⟨K, _, c, d, s, hc, hd, hs, h⟩ := h₁
  obtain ⟨K', _, c', d', s', hc', hd', hs', h'⟩ := h₂
  refine ⟨K ⊕ K', inferInstance, Sum.elim c c', Sum.elim d d', Sum.elim s s', ?_, ?_, ?_, ?_⟩
  · simpa using ⟨hc, hc'⟩
  · simpa using ⟨hd, hd'⟩
  · simpa using ⟨hs, hs'⟩
  · intro y; simp [h, h']

/-- Sums can be multiplied by a nonnegative number if the set of weights allows it. -/
lemma smul (hC : ∀ c ∈ C, ∀ t : ℝ, 0 ≤ t → t * c ∈ C) (h : RescaledSum 𝒟 C ψ) {t : ℝ}
    (ht : 0 ≤ t) : RescaledSum 𝒟 C (t • ψ) := by
  obtain ⟨K, _, c, d, s, hc, hd, hs, h⟩ := h
  refine ⟨K, inferInstance, fun k => t * c k, d, s, fun k => hC _ (hc k) t ht, hd, hs, fun y => ?_⟩
  simp [h, Finset.mul_sum, mul_assoc]

private lemma continuous (h : RescaledSum 𝒟 C ψ) : Continuous ψ := by
  obtain ⟨K, _, c, d, s, -, -, -, h⟩ := h
  rw [show ψ = _ from funext h]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul
    ((d k).problem.continuous_loss.comp (continuous_pi fun i =>
      continuous_const.mul (continuous_apply i)))

/-- Sums of rescaled losses are zero at zero weights. -/
lemma apply_zero (h : RescaledSum 𝒟 C ψ) : ψ 0 = 0 := by
  obtain ⟨K, _, c, d, s, -, -, -, h⟩ := h
  rw [h]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : (fun i => s k i * (0 : Ω → ℝ) i) = 0 := by ext; simp
  rw [this, DecisionProblem.loss_zero, mul_zero]

/-- Sums of rescaled losses are positively homogeneous. -/
lemma apply_smul (h : RescaledSum 𝒟 C ψ) {t : ℝ} (ht : 0 ≤ t) (y : Ω → ℝ) :
    ψ (t • y) = t * ψ y := by
  obtain ⟨K, _, c, d, s, -, -, -, h⟩ := h
  rw [h, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (fun i => s k i * (t • y) i) = t • fun i => s k i * y i := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [this, (d k).problem.loss_smul ht]; ring

/-- Sums with nonnegative weights are nondecreasing. -/
private lemma mono (h : RescaledSum 𝒟 (Set.Ici 0) ψ) {y y' : Ω → ℝ} (hle : ∀ i, y i ≤ y' i) :
    ψ y ≤ ψ y' := by
  obtain ⟨K, _, c, d, s, hc, -, hs, h⟩ := h
  rw [h, h]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    ((d k).problem.loss_mono fun i => mul_le_mul_of_nonneg_left (hle i) (hs k i).le) (hc k)

/-- Sums with nonnegative weights are superadditive. -/
lemma add_le (h : RescaledSum 𝒟 (Set.Ici 0) ψ) (y y' : Ω → ℝ) : ψ y + ψ y' ≤ ψ (y + y') := by
  obtain ⟨K, _, c, d, s, hc, -, -, h⟩ := h
  rw [h, h, h, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (((d k).problem.loss_add_le _ _).trans_eq ?_) (hc k)
  congr 1; ext i; simp only [Pi.add_apply]; ring

end RescaledSum

/-! ### Sufficiency -/

section Sufficiency

variable {A B X Y : Type*} [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B]
  [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Ω] {P : Experiment Ω X} {Q : Experiment Ω Y}

/-- Comparisons carry over to problems whose losses are approximated by sums of rescaled losses. -/
private lemma rankGE_of_approximable {g : DecisionProblem Ω B} [g.Continuous]
    (hg : Approximable 𝒟 C g.loss) (h : ∀ c ∈ C, ∀ d ∈ 𝒟, ∀ y : Ω → ℝ, (∀ i, 0 < y i) →
      c * ∫ b, d.problem.loss (fun i => y i * b i) ∂P.signalDist
        ≤ c * ∫ b, d.problem.loss (fun i => y i * b i) ∂Q.signalDist) : P ⪰[g] Q := by
  intro π hπ
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [value_eq_sub_loss_signalDist, value_eq_sub_loss_signalDist]
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hn.le) _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨ψ, hψ, hclose⟩ := hg (ε / 2) (by positivity)
  have hint : ∀ (μ : Measure (FinDist Ω)) [IsFiniteMeasure μ] {f : (Ω → ℝ) → ℝ}, Continuous f →
      Integrable (fun b : FinDist Ω => f fun i => π i * b i) μ := fun μ _ f hf =>
    integrable_comp_mul_belief hf.continuousOn (fun i => (hπ i).le) _
  have hcube : ∀ b : FinDist Ω, ∀ i, 0 ≤ π i * b i ∧ π i * b i ≤ 1 := fun b i =>
    ⟨mul_nonneg (hπ i).le (b.2.1 i),
      (mul_le_of_le_one_left (b.2.1 i) (π.pmf_le_one i)).trans (b.pmf_le_one i)⟩
  have h1 : ∫ b, g.loss (fun i => π i * b i) ∂P.signalDist
      ≤ ∫ b, ψ (fun i => π i * b i) ∂P.signalDist + ε / 2 := by
    calc _ ≤ ∫ b, (ψ (fun i => π i * b i) + ε / 2) ∂P.signalDist :=
          integral_mono (hint P.signalDist g.continuous_loss) ((hint P.signalDist hψ.continuous).add
            (integrable_const _)) fun b => by
              have := (abs_le.1 (hclose _ (hcube b))).1
              simp only; linarith
      _ = _ := by rw [integral_add (hint P.signalDist hψ.continuous) (integrable_const _)]; simp
  have h2 : ∫ b, ψ (fun i => π i * b i) ∂Q.signalDist
      ≤ ∫ b, g.loss (fun i => π i * b i) ∂Q.signalDist + ε / 2 := by
    calc _ ≤ ∫ b, (g.loss (fun i => π i * b i) + ε / 2) ∂Q.signalDist :=
          integral_mono (hint Q.signalDist hψ.continuous) ((hint Q.signalDist g.continuous_loss).add
            (integrable_const _)) fun b => by
              have := (abs_le.1 (hclose _ (hcube b))).2
              simp only; linarith
      _ = _ := by rw [integral_add (hint Q.signalDist g.continuous_loss) (integrable_const _)]; simp
  have h3 : ∫ b, ψ (fun i => π i * b i) ∂P.signalDist
      ≤ ∫ b, ψ (fun i => π i * b i) ∂Q.signalDist := by
    obtain ⟨K, _, c, d, s, hc, hd, hs, hsum⟩ := hψ
    have hterm : ∀ (μ : Measure (FinDist Ω)) [IsFiniteMeasure μ], ∫ b, ψ (fun i => π i * b i) ∂μ
        = ∑ k, c k * ∫ b, (d k).problem.loss (fun i => (s k i * π i) * b i) ∂μ := fun μ _ => by
      simp only [hsum, ← mul_assoc]
      rw [integral_finsetSum _ fun k _ => (integrable_comp_mul_belief
        (d k).problem.continuous_loss.continuousOn
          (fun i => (mul_pos (hs k i) (hπ i)).le) _).const_mul _]
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    rw [hterm, hterm]
    exact Finset.sum_le_sum fun k _ => h _ (hc k) _ (hd k) _ fun i => mul_pos (hs k i) (hπ i)
  linarith

/-- **Proposition 1(i), sufficiency.** If sums of rescaled losses with weights of any sign
approximate the loss in `g`, then equal values in every problem in `𝒟` imply equal values in `g`. -/
theorem sameValue_of_approximable {g : DecisionProblem Ω B} [g.Continuous]
    (hg : Approximable 𝒟 Set.univ g.loss) (h : ∀ d ∈ 𝒟, P ∼[d.problem] Q) : P ∼[g] Q := by
  have key : ∀ c ∈ Set.univ, ∀ d ∈ 𝒟, ∀ y : Ω → ℝ, (∀ i, 0 < y i) →
      c * ∫ b, d.problem.loss (fun i => y i * b i) ∂P.signalDist
        = c * ∫ b, d.problem.loss (fun i => y i * b i) ∂Q.signalDist := fun c _ d hd y hy =>
    congrArg (c * ·) ((h d hd).integral_loss_eq y fun i => (hy i).le)
  exact fun π hπ => le_antisymm
    (rankGE_of_approximable hg (fun c hc d hd y hy => (key c hc d hd y hy).ge) π hπ)
    (rankGE_of_approximable hg (fun c hc d hd y hy => (key c hc d hd y hy).le) π hπ)

/-- **Proposition 1(ii), sufficiency.** If sums of rescaled losses with nonnegative weights
approximate the loss in `g`, then the ranking in every problem in `𝒟` implies the ranking in
`g`. -/
theorem rankGE_of_approximable_nonneg {g : DecisionProblem Ω B} [g.Continuous]
    (hg : Approximable 𝒟 (Set.Ici 0) g.loss) (h : ∀ d ∈ 𝒟, P ⪰[d.problem] Q) : P ⪰[g] Q :=
  rankGE_of_approximable hg fun _ hc d hd _ hy =>
    mul_le_mul_of_nonneg_left ((h d hd).integral_loss_le hy) hc

end Sufficiency

/-! ### Experiments built from measures on the cube -/

namespace Experiment

variable {K : Type*} [MeasurableSpace K]

/-- The dominating measure of `ofWeights`. -/
private noncomputable def weightBase (μ : Measure K) : Measure (K ⊕ Set Ω) :=
  μ.map Sum.inl + (Measure.count (α := Set Ω)).map Sum.inr

open Classical in
/-- The densities of `ofWeights`. -/
private noncomputable def weightDensity (μ : Measure K) (y : K → Ω → ℝ) : K ⊕ Set Ω → Ω → ℝ :=
  Sum.elim y fun c i => if ({i} : Set Ω) = c then 1 - ∫ x, y x i ∂μ else 0

variable {μ : Measure K} [IsProbabilityMeasure μ] {y : K → Ω → ℝ}

omit [Fintype Ω] in
private lemma integrable_weight (hy : ∀ i, Measurable fun x => y x i)
    (h01 : ∀ x i, 0 ≤ y x i ∧ y x i ≤ 1) (i : Ω) : Integrable (fun x => y x i) μ :=
  (integrable_const (1 : ℝ)).mono' (hy i).aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h01 x i).1]; exact (h01 x i).2)

omit [Fintype Ω] in
private lemma integral_weight_le_one (hy : ∀ i, Measurable fun x => y x i)
    (h01 : ∀ x i, 0 ≤ y x i ∧ y x i ≤ 1) (i : Ω) : ∫ x, y x i ∂μ ≤ 1 := by
  calc ∫ x, y x i ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono (integrable_weight hy h01 i) (integrable_const _) fun x => (h01 x i).2
    _ = 1 := by simp

omit [IsProbabilityMeasure μ] [Fintype Ω] in
private lemma measurable_weightDensity [Finite Ω] (hy : ∀ i, Measurable fun x => y x i) (i : Ω) :
    Measurable fun x => weightDensity μ y x i := by
  have := Fintype.ofFinite Ω
  exact measurable_fun_sum (hy i) (measurable_of_countable _)

omit [Fintype Ω] in
private lemma weightDensity_nonneg (hy : ∀ i, Measurable fun x => y x i)
    (h01 : ∀ x i, 0 ≤ y x i ∧ y x i ≤ 1) (x : K ⊕ Set Ω) (i : Ω) : 0 ≤ weightDensity μ y x i := by
  rcases x with x | c
  · exact (h01 x i).1
  · simp only [weightDensity, Sum.elim_inr]
    split_ifs
    exacts [sub_nonneg.2 (integral_weight_le_one hy h01 i), le_rfl]

omit [Fintype Ω] in
private lemma lintegral_weightDensity [Finite Ω] (hy : ∀ i, Measurable fun x => y x i)
    (h01 : ∀ x i, 0 ≤ y x i ∧ y x i ≤ 1) (i : Ω) :
    ∫⁻ x, ENNReal.ofReal (weightDensity μ y x i) ∂weightBase μ = 1 := by
  have := Fintype.ofFinite Ω
  classical
  have hm := (measurable_weightDensity (μ := μ) hy i).ennreal_ofReal
  rw [weightBase, lintegral_add_measure, lintegral_map hm measurable_inl,
    lintegral_map hm measurable_inr, lintegral_count, tsum_fintype,
    Finset.sum_eq_single ({i} : Set Ω)]
  · simp only [weightDensity, Sum.elim_inl, Sum.elim_inr, ite_true]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_weight hy h01 i)
      (Eventually.of_forall fun x => (h01 x i).1), ← ENNReal.ofReal_add
      (integral_nonneg fun x => (h01 x i).1)
      (sub_nonneg.2 (integral_weight_le_one hy h01 i))]
    simp
  · intro c _ hc
    simp [weightDensity, hc.symm]
  · simp

/-- The experiment in the proof of Proposition 1: the signal `x : K` has the density `y_i(x)` in
state `i` with respect to `μ`, and the remaining probability is on a signal that reveals `i`. -/
private noncomputable def ofWeights (μ : Measure K) [IsProbabilityMeasure μ] (y : K → Ω → ℝ)
    (hy : ∀ i, Measurable fun x => y x i) (h01 : ∀ x i, 0 ≤ y x i ∧ y x i ≤ 1) :
    Experiment Ω (K ⊕ Set Ω) :=
  ofDensity (weightBase μ) (weightDensity μ y) (lintegral_weightDensity hy h01)

/-- The revealing signals add zero loss. -/
private lemma value_ofWeights {A : Type*} [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    (hy : ∀ i, Measurable fun x => y x i)
    (h01 : ∀ x i, 0 ≤ y x i ∧ y x i ≤ 1) (d : DecisionProblem Ω A) [d.Continuous] (π : FinDist Ω) :
    value d (ofWeights μ y hy h01) π
      = ∑ i, π i * d.bestPayoff i - ∫ x, d.loss (fun i => π i * y x i) ∂μ := by
  classical
  have hg : (ofWeights μ y hy h01).HasDensity (weightBase μ) (weightDensity μ y) :=
    hasDensity_ofDensity (measurable_weightDensity hy) (weightDensity_nonneg hy h01) _
  have hm : Measurable fun x => d.loss fun i => π i * weightDensity μ y x i :=
    d.continuous_loss.measurable.comp
      (measurable_pi_iff.2 fun i => (measurable_weightDensity hy i).const_mul _)
  have hint : Integrable (fun x => d.loss fun i => π i * weightDensity μ y x i) (weightBase μ) :=
    integrable_loss d hg π
  rw [value_eq_sub_loss d hg]
  congr 1
  change ∫ x, d.loss (fun i => π i * weightDensity μ y x i) ∂weightBase μ = _
  rw [weightBase] at hint ⊢
  rw [integral_add_measure (integrable_add_measure.1 hint).1 (integrable_add_measure.1 hint).2,
    integral_map measurable_inl.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_inr.aemeasurable hm.aestronglyMeasurable]
  have h0 : ∀ c : Set Ω, d.loss (fun i => π i * weightDensity μ y (Sum.inr c) i) = 0 := by
    intro c
    by_cases hc : ∃ j, ({j} : Set Ω) = c
    · obtain ⟨j, rfl⟩ := hc
      obtain ⟨a, ha⟩ := d.optimalIn_nonempty j
      refine d.loss_eq_zero_of_common (a := a) (fun i => mul_nonneg (π.2.1 i)
        (weightDensity_nonneg hy h01 _ i)) fun i hi => ?_
      by_cases hij : i = j
      · exact hij ▸ ha
      · simp [weightDensity, hij] at hi
    · have : (fun i => π i * weightDensity μ y (Sum.inr c) i) = 0 := by
        ext i
        have : ({i} : Set Ω) ≠ c := fun h => hc ⟨i, h⟩
        simp [weightDensity, this]
      rw [this, DecisionProblem.loss_zero]
  simp only [h0, integral_zero, add_zero]
  rfl

end Experiment

/-! ### Necessity -/

section Necessity

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] {y : K → Ω → ℝ}

/-- The separation argument in the proof of Proposition 1, on a compact space `K` of weights. If
every comparison of two probability measures on `K` for the rescaled losses in `𝒟` carries over to
`ℓ`, then sums of rescaled losses approximate `ℓ` uniformly on `K`. -/
private theorem exists_rescaledSum_close (hC : ∀ c ∈ C, ∀ t : ℝ, 0 ≤ t → t * c ∈ C)
    (hyc : Continuous y)
    {o : K} (ho : y o = 0) {ℓ : (Ω → ℝ) → ℝ} (hℓ : Continuous ℓ) (hℓ0 : ℓ 0 = 0)
    (h : ∀ μ ν : ProbabilityMeasure K, (∀ c ∈ C, ∀ d ∈ 𝒟, ∀ s : Ω → ℝ, (∀ i, 0 < s i) →
        c * ∫ x, d.problem.loss (fun i => s i * y x i) ∂(μ : Measure K)
          ≤ c * ∫ x, d.problem.loss (fun i => s i * y x i) ∂(ν : Measure K)) →
      ∫ x, ℓ (y x) ∂(μ : Measure K) ≤ ∫ x, ℓ (y x) ∂(ν : Measure K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ, RescaledSum 𝒟 C ψ ∧ ∀ x, |ψ (y x) - ℓ (y x)| < ε := by
  have : Nonempty (ProbabilityMeasure K) := ⟨⟨Measure.dirac o, inferInstance⟩⟩
  let D : ((Ω → ℝ) → ℝ) → ProbabilityMeasure K × ProbabilityMeasure K → ℝ := fun f p =>
    ∫ x, f (y x) ∂(p.1 : Measure K) - ∫ x, f (y x) ∂(p.2 : Measure K)
  have hint : ∀ (κ : ProbabilityMeasure K) (f : (Ω → ℝ) → ℝ), Continuous f →
      Integrable (fun x => f (y x)) (κ : Measure K) := fun κ f hf =>
    (hf.comp hyc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hDc : ∀ f, Continuous f → Continuous (D f) := fun f hf =>
    ((ProbabilityMeasure.continuous_integral_of_compactSpace (hf.comp hyc)).comp continuous_fst).sub
      ((ProbabilityMeasure.continuous_integral_of_compactSpace (hf.comp hyc)).comp continuous_snd)
  have hDadd : ∀ f f' p, Continuous f → Continuous f' → D (f + f') p = D f p + D f' p := by
    intro f f' p hf hf'
    simp only [D, Pi.add_apply]
    rw [integral_add (hint _ _ hf) (hint _ _ hf'), integral_add (hint _ _ hf) (hint _ _ hf')]
    ring
  have hDsmul : ∀ (t : ℝ) f p, D (t • f) p = t * D f p := by
    intro t f p
    simp only [D, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    ring
  let Y : Set (ProbabilityMeasure K × ProbabilityMeasure K → ℝ) :=
    {F | ∃ ψ, RescaledSum 𝒟 C ψ ∧ F = fun p => D ψ p - D ℓ p + ε}
  have hYconv : Convex ℝ Y := by
    rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨φ, hφ, rfl⟩ a b ha hb hab
    refine ⟨a • ψ + b • φ, (hψ.smul hC ha).add (hφ.smul hC hb), funext fun p => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hDadd _ _ _ (hψ.continuous.const_smul a) (hφ.continuous.const_smul b), hDsmul, hDsmul]
    linear_combination (ε - D ℓ p) * hab
  have hYcont : ∀ F ∈ Y, Continuous F := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact ((hDc _ hψ.continuous).sub (hDc _ hℓ)).add continuous_const
  have hYmix : ∀ p₁ p₂ : ProbabilityMeasure K × ProbabilityMeasure K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ p, ∀ F ∈ Y, F p = (1 - t) * F p₁ + t * F p₂ := by
    rintro ⟨μ₁, ν₁⟩ ⟨μ₂, ν₂⟩ t h0 h1
    obtain ⟨μ, hμ⟩ := ProbabilityMeasure.exists_mixture μ₁ μ₂ h0 h1
    obtain ⟨ν, hν⟩ := ProbabilityMeasure.exists_mixture ν₁ ν₂ h0 h1
    refine ⟨(μ, ν), ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩
    simp only [D]
    have h1 : Continuous fun x => ψ (y x) := hψ.continuous.comp hyc
    have h2 : Continuous fun x => ℓ (y x) := hℓ.comp hyc
    rw [hμ _ h1, hν _ h1, hμ _ h2, hν _ h2]
    ring
  have hYpos : ∀ p, ∃ F ∈ Y, 0 < F p := by
    rintro ⟨μ, ν⟩
    by_cases hdom : ∀ c ∈ C, ∀ d ∈ 𝒟, ∀ s : Ω → ℝ, (∀ i, 0 < s i) →
        c * ∫ x, d.problem.loss (fun i => s i * y x i) ∂(μ : Measure K)
          ≤ c * ∫ x, d.problem.loss (fun i => s i * y x i) ∂(ν : Measure K)
    · refine ⟨_, ⟨0, RescaledSum.zero, rfl⟩, ?_⟩
      have h1 := h μ ν hdom
      have h2 : D ℓ (μ, ν) ≤ 0 := sub_nonpos.2 h1
      have h3 : D 0 (μ, ν) = 0 := by simp [D]
      simp only [h3]; linarith
    · push Not at hdom
      obtain ⟨c, hc, d, hd, s, hs, hlt⟩ := hdom
      have hf := RescaledSum.single hd hc hs
      set f : (Ω → ℝ) → ℝ := fun y => c * d.problem.loss fun i => s i * y i
      have hpos : 0 < D f (μ, ν) := by
        simp only [D, f, integral_const_mul]
        linarith
      refine ⟨_, ⟨(|D ℓ (μ, ν)| / D f (μ, ν)) • f, hf.smul hC (by positivity), rfl⟩, ?_⟩
      simp only [hDsmul]
      rw [div_mul_cancel₀ _ hpos.ne']
      linarith [le_abs_self (D ℓ (μ, ν))]
  obtain ⟨F, ⟨ψ, hψ, rfl⟩, hF⟩ :=
    exists_forall_pos_of_forall_exists_pos hYconv hYcont hYmix hYpos
  refine ⟨ψ, hψ, fun x => ?_⟩
  have hdir : ∀ (f : (Ω → ℝ) → ℝ), Continuous f → ∀ x x' : K,
      D f (⟨Measure.dirac x, inferInstance⟩, ⟨Measure.dirac x', inferInstance⟩)
        = f (y x) - f (y x') := fun f hf x x' => by
    change ∫ z, f (y z) ∂Measure.dirac x - ∫ z, f (y z) ∂Measure.dirac x' = _
    have hfy : StronglyMeasurable fun z => f (y z) := (hf.comp hyc).stronglyMeasurable
    rw [integral_dirac' _ _ hfy, integral_dirac' _ _ hfy]
  have h1 := hF (⟨Measure.dirac x, inferInstance⟩, ⟨Measure.dirac o, inferInstance⟩)
  have h2 := hF (⟨Measure.dirac o, inferInstance⟩, ⟨Measure.dirac x, inferInstance⟩)
  simp only at h1 h2
  rw [hdir _ hψ.continuous, hdir _ hℓ, ho, hψ.apply_zero, hℓ0] at h1 h2
  rw [abs_lt]; constructor <;> linarith

variable [Nonempty Ω] {A : Type*} [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]

omit [TopologicalSpace K] [CompactSpace K] [T2Space K] [BorelSpace K] in
/-- Comparisons of two measures on `K` are comparisons of two experiments. -/
private lemma rankGE_ofWeights {μ ν : ProbabilityMeasure K} (hy : ∀ i, Measurable fun x => y x i)
    (h01 : ∀ x i, 0 ≤ y x i ∧ y x i ≤ 1) (d : DecisionProblem Ω A) [d.Continuous] :
    Experiment.ofWeights (μ : Measure K) y hy h01 ⪰[d] Experiment.ofWeights (ν : Measure K) y hy h01
      ↔ ∀ s : Ω → ℝ, (∀ i, 0 < s i) →
        ∫ x, d.loss (fun i => s i * y x i) ∂(μ : Measure K)
          ≤ ∫ x, d.loss (fun i => s i * y x i) ∂(ν : Measure K) := by
  constructor
  · intro h s hs
    set t := ∑ i, s i with ht
    have ht0 : 0 < t := Finset.sum_pos (fun i _ => hs i) Finset.univ_nonempty
    let π : FinDist Ω := ⟨fun i => s i / t, fun i => div_nonneg (hs i).le ht0.le, by
      rw [← Finset.sum_div, ← ht, div_self ht0.ne']⟩
    have h1 := h π fun i => div_pos (hs i) ht0
    rw [Experiment.value_ofWeights, Experiment.value_ofWeights, sub_le_sub_iff_left] at h1
    have h3 : ∀ x, d.loss (fun i => s i * y x i) = t * d.loss (fun i => π i * y x i) := by
      intro x
      rw [← d.loss_smul ht0.le]
      congr 1; ext i
      change s i * y x i = t * (s i / t * y x i)
      field_simp
    simp only [h3, integral_const_mul]
    exact mul_le_mul_of_nonneg_left h1 ht0.le
  · intro h π hπ
    rw [Experiment.value_ofWeights, Experiment.value_ofWeights, sub_le_sub_iff_left]
    exact h _ hπ

/-- The necessity part of Proposition 1 on a compact space of weights. -/
private theorem exists_close_or_exists_reversal (hC : ∀ c ∈ C, ∀ t : ℝ, 0 ≤ t → t * c ∈ C)
    (hyc : Continuous y) (h01 : ∀ x i, 0 ≤ y x i ∧ y x i ≤ 1) {o : K} (ho : y o = 0)
    {B : Type*} [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B]
    [MeasurableSpace B] [BorelSpace B] [Nonempty B]
    (g : DecisionProblem Ω B) [g.Continuous] :
    (∀ ε > 0, ∃ ψ, RescaledSum 𝒟 C ψ ∧ ∀ x, |ψ (y x) - g.loss (y x)| < ε) ∨
      ∃ (μ ν : ProbabilityMeasure K) (hy : ∀ i, Measurable fun x => y x i),
        (∀ c ∈ C, ∀ d ∈ 𝒟, ∀ s : Ω → ℝ, (∀ i, 0 < s i) →
          c * ∫ x, d.problem.loss (fun i => s i * y x i) ∂(μ : Measure K)
            ≤ c * ∫ x, d.problem.loss (fun i => s i * y x i) ∂(ν : Measure K)) ∧
        ¬ Experiment.ofWeights (μ : Measure K) y hy h01
          ⪰[g] Experiment.ofWeights (ν : Measure K) y hy h01 := by
  have hy : ∀ i, Measurable fun x => y x i := fun i =>
    ((continuous_apply i).comp hyc).measurable
  by_cases h : ∀ μ ν : ProbabilityMeasure K, (∀ c ∈ C, ∀ d ∈ 𝒟, ∀ s : Ω → ℝ, (∀ i, 0 < s i) →
        c * ∫ x, d.problem.loss (fun i => s i * y x i) ∂(μ : Measure K)
          ≤ c * ∫ x, d.problem.loss (fun i => s i * y x i) ∂(ν : Measure K)) →
      ∫ x, g.loss (y x) ∂(μ : Measure K) ≤ ∫ x, g.loss (y x) ∂(ν : Measure K)
  · exact .inl fun ε hε => exists_rescaledSum_close hC hyc ho g.continuous_loss g.loss_zero h hε
  · push Not at h
    obtain ⟨μ, ν, h1, h2⟩ := h
    refine .inr ⟨μ, ν, hy, h1, fun hr => ?_⟩
    have := (rankGE_ofWeights hy h01 g).1 hr (fun _ => 1) fun _ => one_pos
    simp only [one_mul] at this
    exact absurd this (not_le.2 h2)

end Necessity

/-! ### Proposition 1 -/

section Proposition

variable [Nonempty Ω] {B : Type*} [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B]

/-- **Proposition 1(i).** Equal values in every problem in `𝒟` imply equal values in `g`, for all
standard Borel experiments, if and only if sums of rescaled losses with weights of any sign
approximate the loss in `g` uniformly. -/
theorem sameValue_imp_iff_approximable_standardBorel (𝒟 : Set (CompactDecisionProblem Ω))
    (g : DecisionProblem Ω B) [g.Continuous] :
    (∀ (X Y : Type u) [MeasurableSpace X] [MeasurableSpace Y]
      [StandardBorelSpace X] [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
      (∀ d ∈ 𝒟, P ∼[d.problem] Q) → P ∼[g] Q) ↔
    Approximable 𝒟 Set.univ g.loss := by
  constructor
  · intro h ε hε
    let y : (Ω → I) → Ω → ℝ := fun x i => x i
    have hyc : Continuous y := by fun_prop
    have h01 : ∀ x i, 0 ≤ y x i ∧ y x i ≤ 1 := fun x i => (x i).2
    rcases exists_close_or_exists_reversal (𝒟 := 𝒟) (C := Set.univ) (fun _ _ _ _ => trivial) hyc h01
      (o := fun _ => 0) (by ext; simp [y]) g with h1 | ⟨μ, ν, hy, h1, h2⟩
    · obtain ⟨ψ, hψ, hc⟩ := h1 ε hε
      exact ⟨ψ, hψ, fun z hz => (hc fun i => ⟨z i, hz i⟩).le⟩
    · refine absurd (fun π hπ => (h _ _ _ _ (fun d hd π hπ => ?_) π hπ).ge) h2
      refine le_antisymm ((rankGE_ofWeights hy h01 d.problem).2 (fun s hs => ?_) π hπ)
        ((rankGE_ofWeights hy h01 d.problem).2 (fun s hs => ?_) π hπ)
      · have := h1 (-1) trivial d hd s hs; linarith
      · have := h1 1 trivial d hd s hs; linarith
  · intro hg X Y _ _ _ _ P Q h
    exact sameValue_of_approximable hg h

/-- The criterion also holds with unrestricted measurable signal spaces. -/
theorem sameValue_imp_iff_approximable (𝒟 : Set (CompactDecisionProblem Ω))
    (g : DecisionProblem Ω B) [g.Continuous] :
    (∀ (X Y : Type u) [MeasurableSpace X] [MeasurableSpace Y] (P : Experiment Ω X)
      (Q : Experiment Ω Y), (∀ d ∈ 𝒟, P ∼[d.problem] Q) → P ∼[g] Q) ↔
    Approximable 𝒟 Set.univ g.loss := by
  constructor
  · intro h
    exact (sameValue_imp_iff_approximable_standardBorel 𝒟 g).1 fun X Y _ _ _ _ P Q => h X Y P Q
  · intro hg X Y _ _ P Q h
    exact sameValue_of_approximable hg h

/-- **Proposition 1(ii), last part.** If sums of rescaled losses with nonnegative weights do not
approximate the loss in `g`, then the ranking in `𝒟` fails to imply the ranking in `g` for some
finite experiments. -/
theorem exists_finite_reversal {𝒟 : Set (CompactDecisionProblem Ω)} {g : DecisionProblem Ω B}
    [g.Continuous] (hg : ¬ Approximable 𝒟 (Set.Ici 0) g.loss) :
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)),
      (∀ d ∈ 𝒟, P ⪰[d.problem] Q) ∧ ¬ P ⪰[g] Q := by
  by_contra hcon
  apply hg
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := g.exists_loss_lipschitz
  obtain ⟨N, hN⟩ := exists_nat_gt (C * Fintype.card Ω / (ε / 2))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  -- the grid
  let y : (Ω → Fin (N + 1)) → Ω → ℝ := fun x i => (x i : ℝ) / N
  have hyc : Continuous y := continuous_of_discreteTopology
  have h01 : ∀ x i, 0 ≤ y x i ∧ y x i ≤ 1 := fun x i =>
    ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast (x i).is_le)⟩
  have hsmul : ∀ c ∈ Set.Ici (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t * c ∈ Set.Ici (0 : ℝ) :=
    fun c hc t ht => mul_nonneg ht hc
  rcases exists_close_or_exists_reversal (𝒟 := 𝒟) hsmul hyc h01 (o := fun _ => 0)
    (by ext; simp [y]) g with h1 | ⟨μ, ν, hy, h1, h2⟩
  · obtain ⟨ψ, hψ, hclose⟩ := h1 (ε / 2) (by positivity)
    refine ⟨ψ, hψ, fun z hz => ?_⟩
    have hNz : ∀ i, 0 ≤ N * z i := fun i => mul_nonneg hN0.le (hz i).1
    have hNz1 : ∀ i, N * z i ≤ N := fun i => mul_le_of_le_one_right hN0.le (hz i).2
    let lo : Ω → Fin (N + 1) := fun i =>
      ⟨⌊N * z i⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (hNz1 i))⟩
    let up : Ω → Fin (N + 1) := fun i => ⟨⌈N * z i⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.2 (hNz1 i))⟩
    have hlo : ∀ i, y lo i ≤ z i := fun i => by
      rw [div_le_iff₀ hN0, mul_comm]; exact Nat.floor_le (hNz i)
    have hup : ∀ i, z i ≤ y up i := fun i => by
      rw [le_div_iff₀ hN0, mul_comm]; exact Nat.le_ceil _
    have hlo' : ∀ i, |y lo i - z i| ≤ 1 / N := fun i => by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hlo i)), sub_le_iff_le_add, ← add_div,
        le_div_iff₀ hN0, mul_comm, add_comm]
      exact (Nat.lt_floor_add_one _).le
    have hup' : ∀ i, |y up i - z i| ≤ 1 / N := fun i => by
      rw [abs_of_nonneg (sub_nonneg.2 (hup i)), sub_le_iff_le_add, div_le_iff₀ hN0, add_mul,
        one_div, inv_mul_cancel₀ hN0.ne']
      have : (⌈N * z i⌉₊ : ℝ) < N * z i + 1 := Nat.ceil_lt_add_one (hNz i)
      change (⌈N * z i⌉₊ : ℝ) ≤ _
      linarith
    have hlip : ∀ x : Ω → ℝ, (∀ i, |x i - z i| ≤ 1 / N) → |g.loss x - g.loss z| ≤ ε / 2 := by
      intro x hx
      refine (hC x z).trans ?_
      calc C * ∑ i, |x i - z i| ≤ C * ∑ _i : Ω, (1 / N : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hx i) hC0
        _ = C * Fintype.card Ω / N := by simp; ring
        _ ≤ ε / 2 := by
            rw [div_le_iff₀ hN0]
            rw [div_lt_iff₀ (by positivity)] at hN
            linarith
    have h3 := abs_lt.1 (hclose lo)
    have h4 := abs_lt.1 (hclose up)
    have h5 := abs_le.1 (hlip _ hlo')
    have h6 := abs_le.1 (hlip _ hup')
    have h7 := hψ.mono hlo
    have h8 := hψ.mono hup
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨P, hP⟩ :=
      (Experiment.ofWeights (μ : Measure (Ω → Fin (N + 1))) y hy h01).exists_blackwellEquiv_fin
    obtain ⟨Q, hQ⟩ :=
      (Experiment.ofWeights (ν : Measure (Ω → Fin (N + 1))) y hy h01).exists_blackwellEquiv_fin
    refine (hcon ⟨_, _, P, Q, fun d hd => (hP.rankGE_iff hQ d.problem).1 ?_,
      fun h => h2 ((hP.rankGE_iff hQ g).2 h)⟩).elim
    · refine (rankGE_ofWeights hy h01 d.problem).2 fun s hs => ?_
      simpa using h1 1 (Set.mem_Ici.2 zero_le_one) d hd s hs

/-- **Proposition 1(ii).** The ranking in `𝒟` implies the ranking in `g`, for all
standard Borel experiments, if and only if sums of rescaled losses with nonnegative weights
approximate the loss in `g` uniformly. -/
theorem rankGE_imp_iff_approximable_standardBorel (𝒟 : Set (CompactDecisionProblem Ω))
    (g : DecisionProblem Ω B) [g.Continuous] :
    (∀ (X Y : Type w) [MeasurableSpace X] [MeasurableSpace Y]
      [StandardBorelSpace X] [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
      (∀ d ∈ 𝒟, P ⪰[d.problem] Q) → P ⪰[g] Q) ↔
      Approximable 𝒟 (Set.Ici 0) g.loss := by
  constructor
  · intro h
    by_contra hg
    obtain ⟨m, n, P, Q, h1, h2⟩ := exists_finite_reversal hg
    have hP := P.blackwellEquiv_map MeasurableEquiv.ulift.{0, w}.symm
    have hQ := Q.blackwellEquiv_map MeasurableEquiv.ulift.{0, w}.symm
    exact h2 ((hP.rankGE_iff hQ g).2 (h _ _ _ _ fun d hd =>
      (hP.rankGE_iff hQ d.problem).1 (h1 d hd)))
  · intro hg X Y _ _ _ _ P Q h
    exact rankGE_of_approximable_nonneg hg h

/-- The criterion also holds with unrestricted measurable signal spaces. -/
theorem rankGE_imp_iff_approximable (𝒟 : Set (CompactDecisionProblem Ω)) (g : DecisionProblem Ω B)
    [g.Continuous] :
    (∀ (X Y : Type w) [MeasurableSpace X] [MeasurableSpace Y] (P : Experiment Ω X)
      (Q : Experiment Ω Y), (∀ d ∈ 𝒟, P ⪰[d.problem] Q) → P ⪰[g] Q) ↔
      Approximable 𝒟 (Set.Ici 0) g.loss := by
  constructor
  · intro h
    exact (rankGE_imp_iff_approximable_standardBorel.{u, w} 𝒟 g).1 fun X Y _ _ _ _ P Q => h X Y P Q
  · intro hg X Y _ _ P Q h
    exact rankGE_of_approximable_nonneg hg h

end Proposition

/-! ### Inequalities that pass to limits -/

/-- A linear inequality that all rescaled losses of problems in `𝒟` satisfy also holds for every
limit of sums of these losses with nonnegative weights. -/
lemma Approximable.sum_nonneg {B : Type*} {g : DecisionProblem Ω B}
    (hg : Approximable 𝒟 (Set.Ici 0) g.loss) {G : Type*} [Fintype G]
    (c : G → ℝ) {y : G → Ω → ℝ} (hy : ∀ x i, 0 ≤ y x i)
    (h : ∀ d ∈ 𝒟, ∀ s : Ω → ℝ, (∀ i, 0 < s i) →
      0 ≤ ∑ x, c x * d.problem.loss fun i => s i * y x i) :
    0 ≤ ∑ x, c x * g.loss (y x) := by
  -- scale the points into the unit cube
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ ∀ x i, t * y x i ≤ 1 := by
    have hS : 0 ≤ ∑ x, ∑ i, y x i :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => hy x i
    refine ⟨(1 + ∑ x, ∑ i, y x i)⁻¹, by positivity, fun x i => ?_⟩
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    have h1 : y x i ≤ ∑ i, y x i :=
      Finset.single_le_sum (f := fun i => y x i) (fun i _ => hy x i) (Finset.mem_univ i)
    have h2 : ∑ i, y x i ≤ ∑ x, ∑ i, y x i :=
      Finset.single_le_sum (f := fun x => ∑ i, y x i)
        (fun x _ => Finset.sum_nonneg fun i _ => hy x i) (Finset.mem_univ x)
    linarith
  have hC : 0 ≤ ∑ x, |c x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have key : 0 ≤ t * ∑ x, c x * g.loss (y x) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨ψ, ⟨K, _, a, d, s, ha, hd, hs, hψ⟩, hclose⟩ :=
      hg (ε / (1 + ∑ x, |c x|)) (by positivity)
    have h1 : 0 ≤ ∑ x, c x * ψ (t • y x) := by
      have h2 : ∑ x, c x * ψ (t • y x)
          = ∑ k, a k * ∑ x, c x * (d k).problem.loss fun i => (s k i * t) * y x i := by
        simp only [hψ, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
        rw [show (fun i => s k i * (t • y x) i) = fun i => s k i * t * y x i from
          funext fun i => by simp [mul_assoc]]
        ring
      rw [h2]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ha k)
        (h _ (hd k) _ fun i => mul_pos (hs k i) ht0)
    have h3 : ∑ x, c x * ψ (t • y x) - t * ∑ x, c x * g.loss (y x) ≤ ε := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc ∑ x, (c x * ψ (t • y x) - t * (c x * g.loss (y x)))
          ≤ ∑ x, |c x| * (ε / (1 + ∑ x, |c x|)) := Finset.sum_le_sum fun x _ => by
            have h4 := hclose (t • y x) fun i => ⟨mul_nonneg ht0.le (hy x i), ht x i⟩
            rw [g.loss_smul ht0.le] at h4
            calc c x * ψ (t • y x) - t * (c x * g.loss (y x))
                = c x * (ψ (t • y x) - t * g.loss (y x)) := by ring
              _ ≤ |c x * (ψ (t • y x) - t * g.loss (y x))| := le_abs_self _
              _ = |c x| * |ψ (t • y x) - t * g.loss (y x)| := abs_mul _ _
              _ ≤ _ := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ = (∑ x, |c x|) / (1 + ∑ x, |c x|) * ε := by rw [← Finset.sum_mul]; ring
        _ ≤ 1 * ε := by
            refine mul_le_mul_of_nonneg_right ?_ hε.le
            rw [div_le_one (by positivity)]
            linarith
        _ = ε := one_mul ε
    linarith
  exact nonneg_of_mul_nonneg_right key ht0

end MathEconLib.Information
