/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Ranking.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Bounds on likelihood ratios

## Main definitions

* `Experiment.RatioBounded P R`: the likelihood ratios `b_i / b_j` are bounded by `R` almost surely.

## Main statements

* `exists_rankGE_not_blackwellGE_ratioBounded`: **Proposition S3**. With three or more states, for
  all `K` and `R > 1` there are finite experiments with likelihood ratios bounded by `R` such that
  `P` is at least as valuable as `Q` in every problem with at most `K` actions at every prior, yet
  `Q` is not a garbling of `P`.
* `exists_fullSupport_value_eq_of_ratioBounded`: the weak inequality is essential. A binary
  decision with opposite strict preferences in two states has a full-support prior at which
  the two experiments tie even though information is valuable.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section S.3.2 and Proposition S3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace MathEconLib.Probability
open scoped ENNReal unitInterval

namespace MathEconLib.Information

universe u v

variable {Ω : Type u} {A X Y : Type*} [Fintype Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- The likelihood ratios of `P` are bounded by `R`: `b_i ≤ R b_j` almost surely. -/
def Experiment.RatioBounded (P : Experiment Ω X) (R : ℝ) : Prop :=
  ∀ᵐ x ∂P.sumLaw, ∀ i j, P.likelihood x i ≤ R * P.likelihood x j

variable [Nonempty Ω]

private lemma ofReal_smooth (ε : I) : ENNReal.ofReal (1 - (ε : ℝ))
    + ENNReal.ofReal (ε / Fintype.card Ω) * Fintype.card Ω = 1 := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (div_nonneg ε.2.1 hn.le),
    div_mul_cancel₀ _ hn.ne', ← ENNReal.ofReal_add (sub_nonneg.2 ε.2.2) ε.2.1]
  simp

/-- With probability `ε`, the state used to draw the signal is replaced by an independent uniform
draw. -/
private noncomputable def Experiment.smooth (P : Experiment Ω X) (ε : I) : Experiment Ω X where
  law i := ENNReal.ofReal (1 - (ε : ℝ)) • P.law i + ENNReal.ofReal (ε / Fintype.card Ω) • P.sumLaw
  isProbabilityMeasure_law i := ⟨by
    rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, measure_univ, P.sumLaw_univ,
      smul_eq_mul, smul_eq_mul, mul_one, ofReal_smooth]⟩

/-- The densities of the smoothed experiment. -/
private noncomputable def smoothLikelihood (P : Experiment Ω X) (ε : ℝ) (x : X) (i : Ω) : ℝ :=
  (1 - ε) * P.likelihood x i + ε / Fintype.card Ω * ∑ j, P.likelihood x j

private lemma hasDensity_smooth (P : Experiment Ω X) (ε : I) :
    (P.smooth ε).HasDensity P.sumLaw (smoothLikelihood P ε) := by
  have h := P.hasDensity_likelihood
  have h1 : 0 ≤ 1 - (ε : ℝ) := sub_nonneg.2 ε.2.2
  have h2 : 0 ≤ (ε : ℝ) / Fintype.card Ω := div_nonneg ε.2.1 (Nat.cast_nonneg _)
  have hs : ∀ x, 0 ≤ ∑ j, P.likelihood x j := fun x => Finset.sum_nonneg fun j _ => h.nonneg x j
  have hms : Measurable fun x => ∑ j, P.likelihood x j := Finset.measurable_sum _ fun j _ =>
    h.measurable j
  refine ⟨fun i => ((h.measurable i).const_mul _).add (hms.const_mul _), fun x i =>
    add_nonneg (mul_nonneg h1 (h.nonneg x i)) (mul_nonneg h2 (hs x)), fun i => ?_⟩
  change (ENNReal.ofReal (1 - (ε : ℝ)) • P.law i + ENNReal.ofReal (ε / Fintype.card Ω) • P.sumLaw
    : Measure X) = P.sumLaw.withDensity fun x => ENNReal.ofReal (smoothLikelihood P ε x i)
  have h3 : (fun x => ENNReal.ofReal (smoothLikelihood P ε x i))
      = (fun x => ENNReal.ofReal (1 - (ε : ℝ)) * ENNReal.ofReal (P.likelihood x i)) + fun x =>
        ENNReal.ofReal (ε / Fintype.card Ω) * ENNReal.ofReal (∑ j, P.likelihood x j) := by
    ext x
    rw [Pi.add_apply, smoothLikelihood, ENNReal.ofReal_add (mul_nonneg h1 (h.nonneg x i))
      (mul_nonneg h2 (hs x)), ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2]
  rw [h3, withDensity_add_left ((h.measurable i).ennreal_ofReal.const_mul _)]
  change _ = P.sumLaw.withDensity
      (ENNReal.ofReal (1 - (ε : ℝ)) • fun x => ENNReal.ofReal (P.likelihood x i))
    + P.sumLaw.withDensity
      (ENNReal.ofReal (ε / Fintype.card Ω) • fun x => ENNReal.ofReal (∑ j, P.likelihood x j))
  rw [withDensity_smul _ (h.measurable i).ennreal_ofReal, withDensity_smul _ hms.ennreal_ofReal,
    ← h.sumLaw_eq, ← h.law_eq i]

/-! ### The comparison reduces to one for the original experiments -/

/-- The prior of the state used to draw the signal. -/
private noncomputable def smoothPrior (ε : I) (π : FinDist Ω) : FinDist Ω :=
  ⟨fun i => (1 - ε) * π i + ε / Fintype.card Ω, fun i =>
    add_nonneg (mul_nonneg (sub_nonneg.2 ε.2.2) (π.2.1 i))
      (div_nonneg ε.2.1 (Nat.cast_nonneg _)), by
    have hn : (Fintype.card Ω : ℝ) ≠ 0 := by simp
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, show ∑ i, π i = 1 from π.2.2]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp; ring⟩

/-- The conditional expectation of the payoff given the state used to draw the signal. -/
private noncomputable def DecisionProblem.smoothed (d : DecisionProblem Ω A) (ε : I)
    (π : FinDist Ω) : DecisionProblem Ω A where
  payoff a j := ((1 - ε) * π j * d.payoff a j + ε / Fintype.card Ω * ∑ i, π i * d.payoff a i)
    / smoothPrior ε π j

variable [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]

private instance (d : DecisionProblem Ω A) [d.Continuous] (ε : I) (π : FinDist Ω) :
    (d.smoothed ε π).Continuous :=
  ⟨fun j => ((continuous_const.mul (d.continuous_payoff j)).add
    (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (d.continuous_payoff i)))).div_const _⟩

private lemma value_smooth (d : DecisionProblem Ω A) [d.Continuous] (P : Experiment Ω X) {ε : I}
    (hε : 0 < ε) (π : FinDist Ω) :
    value d (P.smooth ε) π = value (d.smoothed ε π) P (smoothPrior ε π) := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hpos : ∀ j, 0 < smoothPrior ε π j := fun j => by
    change 0 < (1 - (ε : ℝ)) * π j + ε / Fintype.card Ω
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ε.2.2) (π.2.1 j)) (div_pos hε hn)
  rw [value_eq_integral d (hasDensity_smooth P ε), value_eq_integral _ P.hasDensity_likelihood]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine iSup_congr fun a => ?_
  change ∑ i, π i * smoothLikelihood P ε x i * d.payoff a i
    = ∑ j, smoothPrior ε π j * P.likelihood x j * (((1 - ε) * π j * d.payoff a j
      + ε / Fintype.card Ω * ∑ i, π i * d.payoff a i) / smoothPrior ε π j)
  have h1 : ∀ j, smoothPrior ε π j * P.likelihood x j * (((1 - ε) * π j * d.payoff a j
      + ε / Fintype.card Ω * ∑ i, π i * d.payoff a i) / smoothPrior ε π j)
      = π j * ((1 - ε) * P.likelihood x j) * d.payoff a j
        + P.likelihood x j * (ε / Fintype.card Ω * ∑ i, π i * d.payoff a i) := fun j => by
    have := (hpos j).ne'; field_simp
  simp only [h1, smoothLikelihood, Finset.sum_add_distrib, mul_add, add_mul]
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]; ring

private lemma fullSupport_smoothPrior {ε : I} (hε : 0 < ε) (π : FinDist Ω) :
    FullSupport (smoothPrior ε π) := fun j => by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  change 0 < (1 - (ε : ℝ)) * π j + ε / Fintype.card Ω
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ε.2.2) (π.2.1 j)) (div_pos hε hn)

/-- Smoothing preserves the failure of Blackwell's comparison, because the matrix is invertible. -/
private lemma blackwellGE_of_smooth {P : Experiment Ω X} {Q : Experiment Ω Y} {ε : I} (hε : ε < 1)
    (h : P.smooth ε ⪰ᴮ Q.smooth ε) : P ⪰ᴮ Q := by
  obtain ⟨G, hG, h1⟩ := h
  refine ⟨G, hG, fun i => Measure.ext fun E hE => ?_⟩
  have hκ : Measurable fun x => G x E := Kernel.measurable_coe _ hE
  rw [Measure.bind_apply hE (Kernel.aemeasurable _)]
  set a := ENNReal.ofReal (1 - (ε : ℝ)) with ha
  set c := ENNReal.ofReal (ε / Fintype.card Ω) with hc
  set p : Ω → ℝ≥0∞ := fun j => ∫⁻ x, G x E ∂P.law j with hp
  set q : Ω → ℝ≥0∞ := fun j => Q.law j E with hq
  have hp1 : ∀ j, p j ≠ ∞ := fun j => ne_top_of_le_ne_top ENNReal.one_ne_top (by
    calc p j ≤ ∫⁻ _, 1 ∂P.law j := lintegral_mono fun x => prob_le_one
      _ = 1 := by simp)
  have hq1 : ∀ j, q j ≠ ∞ := fun j => measure_ne_top _ _
  have hatop : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have key : ∀ j, a * q j + c * ∑ k, q k = a * p j + c * ∑ k, p k := by
    intro j
    have h2 := congrArg (fun m : Measure Y => m E) (h1 j)
    change (a • Q.law j + c • Q.sumLaw) E = ((a • P.law j + c • P.sumLaw).bind G) E at h2
    rw [Measure.bind_apply hE (Kernel.aemeasurable _), lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, Experiment.sumLaw, Experiment.sumLaw, _root_.sum_apply,
      lintegral_finsetSum_measure] at h2
    exact h2
  have hsum : ∑ k, q k = ∑ k, p k := by
    have h2 : ∑ j, (a * q j + c * ∑ k, q k) = ∑ j, (a * p j + c * ∑ k, p k) :=
      Finset.sum_congr rfl fun j _ => key j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h2
    have h3 : ∀ s : ℝ≥0∞, a * s + c * ((Fintype.card Ω : ℝ≥0∞) * s) = s := fun s => by
      rw [← mul_assoc, ← add_mul, ofReal_smooth, one_mul]
    rwa [h3, h3] at h2
  have h4 := key i
  rw [hsum, ENNReal.add_left_inj (ENNReal.mul_ne_top hctop
    (ENNReal.sum_ne_top.2 fun k _ => hp1 k))] at h4
  exact (ENNReal.mul_right_inj (by rw [ha]; simpa using hε) hatop).1 h4

/-- After smoothing, all likelihood ratios are at most `1 + n (1 - ε) / ε`. -/
private lemma ratioBounded_smooth (P : Experiment Ω X) {ε : I} (hε : 0 < ε) :
    (P.smooth ε).RatioBounded (1 + Fintype.card Ω * (1 - ε) / ε) := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hε0 : (0 : ℝ) < ε := hε
  have h1 : (P.smooth ε).sumLaw ≪ P.sumLaw := by
    rw [(hasDensity_smooth P ε).sumLaw_eq]; exact withDensity_absolutelyContinuous _ _
  filter_upwards [(hasDensity_smooth P ε).likelihood_eq, h1.ae_le P.sum_likelihood] with x hx hs i j
  have hg0 := (hasDensity_smooth P ε).nonneg x
  rw [hx i, hx j, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun k _ => hg0 k)
  simp only [smoothLikelihood]
  rw [show ∑ k, P.likelihood x k = 1 from hs, mul_one]
  have hi : P.likelihood x i ≤ 1 := by
    rw [← show ∑ k, P.likelihood x k = 1 from hs]
    exact Finset.single_le_sum (f := fun k => P.likelihood x k)
      (fun k _ => P.hasDensity_likelihood.nonneg x k) (Finset.mem_univ i)
  have hj : 0 ≤ P.likelihood x j := P.hasDensity_likelihood.nonneg x j
  have h2 : 0 ≤ 1 - (ε : ℝ) := sub_nonneg.2 ε.2.2
  have h3 : (1 + Fintype.card Ω * (1 - ε) / ε : ℝ) * (ε / Fintype.card Ω)
      = ε / Fintype.card Ω + (1 - (ε : ℝ)) := by field_simp
  have h4 : 0 ≤ (1 + Fintype.card Ω * (1 - ε) / ε : ℝ) * ((1 - ε) * P.likelihood x j) :=
    mul_nonneg (by positivity) (mul_nonneg h2 hj)
  rw [mul_add, h3]
  nlinarith

/-- **Proposition S3 (Bounded numbers of actions).** Let there be three or more states. For every
`K` and every `R > 1` there are finite experiments with likelihood ratios bounded by `R` such that
the first is at least as valuable as the second in every problem with at most `K` actions at every
prior, yet the second is not a garbling of the first. -/
theorem exists_rankGE_not_blackwellGE_ratioBounded (hn : 3 ≤ Fintype.card Ω) (K : ℕ) {R : ℝ}
    (hR : 1 < R) :
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)), P.RatioBounded R ∧
      Q.RatioBounded R ∧
      (∀ d : CompactDecisionProblem.{u, v} Ω, ENat.card d.Action ≤ K → P ⪰[d.problem] Q) ∧
      ¬ P ⪰ᴮ Q := by
  obtain ⟨m, n, P, Q, -, h1, h2⟩ :=
    exists_rankGE_not_blackwellGE.{u, v} hn (𝒟 := ∅) Set.finite_empty K
  have hn0 : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hd : 0 < Fintype.card Ω + (R - 1) := by linarith
  let ε : I := ⟨Fintype.card Ω / (Fintype.card Ω + (R - 1)), (div_pos hn0 hd).le,
    (div_le_one hd).2 (by linarith)⟩
  have hε : 0 < ε := by
    rw [← Subtype.coe_lt_coe]; exact div_pos hn0 hd
  have hε1 : ε < 1 := by
    rw [← Subtype.coe_lt_coe]; exact (div_lt_one hd).2 (by linarith)
  have hRε : 1 + Fintype.card Ω * (1 - (ε : ℝ)) / ε = R := by
    change 1 + Fintype.card Ω * (1 - Fintype.card Ω / (Fintype.card Ω + (R - 1)))
      / (Fintype.card Ω / (Fintype.card Ω + (R - 1))) = R
    have := hd.ne'
    field_simp
    ring
  refine ⟨m, n, P.smooth ε, Q.smooth ε, hRε ▸ ratioBounded_smooth P hε,
    hRε ▸ ratioBounded_smooth Q hε, fun d hd π _ => ?_,
    fun h => h2 (blackwellGE_of_smooth hε1 h)⟩
  rw [value_smooth d.problem P hε, value_smooth d.problem Q hε]
  exact h1 (d.problem.smoothed ε π).toCompact hd _ (fullSupport_smoothPrior hε π)

/-! ### Why the inequality in Proposition S3 must be weak -/

omit [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A] in
/-- Give the state favoring `a` enough prior weight to outweigh every possible likelihood
ratio in favor of `b`. -/
private lemma exists_fullSupport_dominant (d : DecisionProblem Ω A) {a b : A}
    (h2 : ∀ c, c = a ∨ c = b) {i : Ω} (hi : d.payoff b i < d.payoff a i)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ π : FinDist Ω, FullSupport π ∧ ∀ z : Ω → ℝ, (∀ k, 0 ≤ z k) →
      (∀ k, z k ≤ R * z i) → a ∈ d.optimal (fun k => π k * z k) := by
  classical
  let g := fun k => d.payoff a k - d.payoff b k
  have gi : 0 < g i := sub_pos.2 hi
  let M := ∑ k, |g k| * R
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) hR
  let m := M / g i
  have hm : 0 ≤ m := div_nonneg hM gi.le
  let y := fun k => 1 + if i = k then m else 0
  have hy : ∀ k, 0 < y k := fun k => by unfold y; split_ifs <;> positivity
  let t := ∑ k, y k
  have ht : 0 < t := Finset.sum_pos (fun k _ => hy k) Finset.univ_nonempty
  let π : FinDist Ω := ⟨fun k => y k / t, fun k => (div_pos (hy k) ht).le, by
    rw [← Finset.sum_div]; exact div_self ht.ne'⟩
  refine ⟨π, fun k => div_pos (hy k) ht, fun z hz hr c => ?_⟩
  rcases h2 c with h | h
  · subst c; exact le_rfl
  rw [h]
  have hl : ∑ k, z k * -g k ≤ M * z i := by
    unfold M
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_assoc, mul_comm (z k)]
    exact (mul_le_mul_of_nonneg_right (neg_le_abs _) (hz k)).trans
      (mul_le_mul_of_nonneg_left (hr k) (abs_nonneg _))
  have hmi : m * z i * g i = M * z i := by
    rw [mul_right_comm, show m * g i = M from div_mul_cancel₀ _ gi.ne']
  have hpos : 0 ≤ ∑ k, y k * z k * g k := by
    simp only [y, add_mul, one_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hmi]
    simp only [mul_neg, Finset.sum_neg_distrib] at hl
    linarith
  rw [← sub_nonneg, DecisionProblem.score, DecisionProblem.score, ← Finset.sum_sub_distrib]
  refine (div_nonneg hpos ht.le).trans_eq ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  change y k * z k * (d.payoff a k - d.payoff b k) / t =
    y k / t * z k * d.payoff a k - y k / t * z k * d.payoff b k
  ring

omit [Nonempty Ω] in
/-- If a fixed action is optimal at the weighted likelihoods almost surely, its payoff
without a signal is the value of the experiment. -/
private lemma value_eq_score_of_ae_optimal (d : DecisionProblem Ω A) [d.Continuous]
    (P : Experiment Ω X) (π : FinDist Ω) (a : A)
    (ha : ∀ᵐ x ∂P.sumLaw, a ∈ d.optimal (fun k => π k * P.likelihood x k)) :
    value d P π = d.score π a := by
  have hc : ∑ k, π k * rulePayoff d P (fun _ => a) k = d.score π a := by
    simp [rulePayoff, DecisionProblem.score]
  rw [← hc, value_eq_integral d P.hasDensity_likelihood,
    (rulePayoff_eq d P.hasDensity_likelihood π (δ := fun _ => a) measurable_const).1]
  exact integral_congr_ae (ha.mono fun _ h => (d.mem_optimal_iff.1 h).symm)

/-- **After Proposition S3.** When opposite actions are strictly best in two states,
any two experiments with bounded likelihood ratios tie at some full-support prior
at which learning the state has strictly positive value. -/
theorem exists_fullSupport_value_eq_of_ratioBounded {P : Experiment Ω X} {Q : Experiment Ω Y}
    {R S : ℝ} (hP : P.RatioBounded R) (hQ : Q.RatioBounded S)
    (d : DecisionProblem Ω A) [d.Continuous] {a b : A} (h2 : ∀ c, c = a ∨ c = b)
    {i j : Ω} (hi : d.payoff b i < d.payoff a i) (hj : d.payoff a j < d.payoff b j) :
    ∃ π : FinDist Ω, FullSupport π ∧ 0 < d.loss π ∧ value d P π = value d Q π := by
  let T := max 0 (max R S)
  obtain ⟨π, hπ, ha⟩ := exists_fullSupport_dominant d h2 hi (R := T) (le_max_left _ _)
  refine ⟨π, hπ, (d.loss_nonneg (y := π) π.2.1).lt_of_ne ?_, ?_⟩
  · intro he
    obtain ⟨c, hc⟩ := d.exists_common_of_loss_eq_zero (y := π) π.2.1 he.symm
    rcases h2 c with h | h
    · rw [h] at hc
      exact hj.not_ge (hc j (hπ j) b)
    · rw [h] at hc
      exact hi.not_ge (hc i (hπ i) a)
  · refine (value_eq_score_of_ae_optimal d P π a ?_).trans
      (value_eq_score_of_ae_optimal d Q π a ?_).symm
    · filter_upwards [hP] with x hx
      exact ha _ (P.hasDensity_likelihood.nonneg x) fun k => (hx k i).trans
        (mul_le_mul_of_nonneg_right ((le_max_left R S).trans (le_max_right _ _))
          (P.hasDensity_likelihood.nonneg x i))
    · filter_upwards [hQ] with x hx
      exact ha _ (Q.hasDensity_likelihood.nonneg x) fun k => (hx k i).trans
        (mul_le_mul_of_nonneg_right ((le_max_right R S).trans (le_max_right _ _))
          (Q.hasDensity_likelihood.nonneg x i))

end MathEconLib.Information
