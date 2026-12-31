/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.EqualValues.Basic
public import EveryPrior.Experiment.Constructions
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Payoffs that depend on the posterior

A payoff `v` on beliefs need not come from a decision problem. Its homogeneous extension plays the
part of the function `h_d`.

## Main definitions

* `homExt v`: the homogeneous extension `f(y) = |y| v(y / |y|)` to nonnegative weights.
* `posteriorValue v P π`: the expected posterior payoff `V_v(P, π) = n ∫ f(π ⊙ b) μ_P(db)`.
* `SamePosteriorValue v P Q`: equal expected posterior payoffs at every full-support prior.
* `jointSets v`: the collection `𝓘(v)` of the sets of at least two states on which `f` depends
  jointly.

## Main statements

* `posteriorValue_maxScore`: a decision problem is the special case `v = h_d`.
* `posteriorValue_ofMatrix`: the value of a finite experiment.
* `isJointKernel_homExt`: if `v` is Hölder continuous of exponent `β ≤ 1`, then
  `|f_S(y)| ≤ C (max y)^(1-β) (min y)^β`, so that Lemma 2 applies to `f_S`.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section S.1.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace MathEconLib.Probability
open scoped ENNReal NNReal

namespace MathEconLib.Information

variable {Ω X Y A : Type*} [Fintype Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A]

/-! ### Homogeneous functions on the orthant -/

/-- A continuous homogeneous function that vanishes at every full-support prior is zero. -/
lemma HomogeneousOn.eq_zero [Nonempty Ω] {f : (Ω → ℝ) → ℝ} (hf : HomogeneousOn f)
    (hc : ContinuousOn f (Set.Ici 0)) (h : ∀ π : FinDist Ω, FullSupport π → f π = 0) :
    ∀ y ∈ Set.Ici 0, f y = 0 := by
  have hpos : ∀ y : Ω → ℝ, (∀ i, 0 < y i) → f y = 0 := by
    intro y hy
    set t := ∑ i, y i with ht
    have ht0 : 0 < t := Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty
    let π : FinDist Ω := ⟨fun i => y i / t, fun i => div_nonneg (hy i).le ht0.le, by
      rw [← Finset.sum_div, ← ht, div_self ht0.ne']⟩
    have h1 : y = t • (π : Ω → ℝ) := by
      ext i
      change y i = t * (y i / t)
      field_simp
    rw [h1, hf t ht0.le (π : Ω → ℝ) fun i => π.2.1 i, h π fun i => div_pos (hy i) ht0, mul_zero]
  intro y hy
  have hc' : Continuous fun t : ℝ => f fun i => y i + |t| :=
    hc.comp_continuous (by fun_prop) fun t i => add_nonneg (hy i) (abs_nonneg t)
  have h1 : Tendsto (fun t : ℝ => f fun i => y i + |t|) (𝓝[>] 0) (𝓝 (f y)) := by
    have := (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hpos _ fun i => add_pos_of_nonneg_of_pos (hy i) (abs_pos.2 (ne_of_gt ht))).symm

/-- Integrals that agree at every full-support prior agree at all nonnegative weights. -/
lemma HomogeneousOn.integral_congr [Nonempty Ω] {f : (Ω → ℝ) → ℝ} (hf : HomogeneousOn f)
    (hc : ContinuousOn f (Set.Ici 0)) {μ ν : Measure (FinDist Ω)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ π : FinDist Ω, FullSupport π →
      ∫ b, f (fun i => π i * b i) ∂μ = ∫ b, f (fun i => π i * b i) ∂ν)
    (y : Ω → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∫ b, f (fun i => y i * b i) ∂μ = ∫ b, f (fun i => y i * b i) ∂ν := by
  have hcont : ∀ κ : Measure (FinDist Ω), IsFiniteMeasure κ →
      ContinuousOn (fun y : Ω → ℝ => ∫ b, f (fun i => y i * b i) ∂κ) (Set.Ici 0) := fun κ _ => by
    have h1 : Continuous fun y : Ω → ℝ => ∫ b, f (fun i => |y i| * b i) ∂κ := by
      have := continuous_parametric_integral_of_continuous (μ := κ)
        (f := fun (y : Ω → ℝ) (b : FinDist Ω) => f fun i => |y i| * b i)
        (hc.comp_continuous (continuous_pi fun i =>
          ((continuous_apply i).comp continuous_fst).abs.mul
            ((FinDist.continuous_apply i).comp continuous_snd))
          fun p => mul_belief_nonneg (fun i => abs_nonneg _) p.2) isCompact_univ
      simpa using this
    refine h1.continuousOn.congr fun y hy => ?_
    simp only [abs_of_nonneg (hy _)]
  have hhom : ∀ κ : Measure (FinDist Ω),
      HomogeneousOn fun y : Ω → ℝ => ∫ b, f (fun i => y i * b i) ∂κ := fun κ t ht y hy => by
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only [← hf t ht _ (mul_belief_nonneg hy b)]
    refine congrArg f (funext fun i => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have key := HomogeneousOn.eq_zero
    (f := fun y : Ω → ℝ => ∫ b, f (fun i => y i * b i) ∂μ - ∫ b, f (fun i => y i * b i) ∂ν)
    (fun t ht y hy => by
      have h1 := hhom μ t ht y hy
      have h2 := hhom ν t ht y hy
      simp only at h1 h2 ⊢
      rw [h1, h2, mul_sub])
    ((hcont μ inferInstance).sub (hcont ν inferInstance)) fun π hπ => sub_eq_zero.2 (h π hπ)
  exact sub_eq_zero.1 (key y hy)

/-! ### The homogeneous extension of a payoff on beliefs -/

variable [Nonempty Ω]

open Classical in
/-- The belief `y / |y|` for nonnegative weights `y ≠ 0`, where `|y| = ∑ i, y i`. -/
noncomputable def normalize (y : Ω → ℝ) : FinDist Ω :=
  if h : (∀ i, 0 ≤ y i) ∧ 0 < ∑ i, y i then
    ⟨fun i => y i / ∑ j, y j, fun i => div_nonneg (h.1 i) h.2.le, by
      rw [← Finset.sum_div, div_self h.2.ne']⟩
  else FinDist.uniform

/-- The entries of the belief proportional to `y`. -/
lemma normalize_apply {y : Ω → ℝ} (hy : y ∈ Set.Ici 0) (h : 0 < ∑ i, y i) (i : Ω) :
    normalize y i = y i / ∑ j, y j := by
  rw [normalize, dite_eq_left ⟨hy, h⟩]; rfl

/-- The homogeneous extension `f(y) = |y| v(y / |y|)` of a payoff on beliefs. -/
noncomputable def homExt (v : FinDist Ω → ℝ) (y : Ω → ℝ) : ℝ := (∑ i, y i) * v (normalize y)

private lemma normalize_smul {t : ℝ} (ht : 0 < t) {y : Ω → ℝ} (hy : y ∈ Set.Ici 0) :
    normalize (t • y) = normalize y := by
  have hs : ∑ i, (t • y) i = t * ∑ i, y i := by simp [Finset.mul_sum]
  have hty : t • y ∈ Set.Ici 0 := fun i => mul_nonneg ht.le (hy i)
  rcases (Finset.sum_nonneg fun i _ => hy i : 0 ≤ ∑ i, y i).eq_or_lt with h | h
  · rw [normalize, normalize, dite_eq_right fun h1 => ?_, dite_eq_right fun h1 => ?_]
    · rw [← h] at h1; exact lt_irrefl _ h1.2
    · rw [hs, ← h, mul_zero] at h1; exact lt_irrefl _ h1.2
  · refine Subtype.ext (funext fun i => ?_)
    refine (normalize_apply hty (hs ▸ mul_pos ht h) i).trans
      (Eq.trans ?_ (normalize_apply hy h i).symm)
    rw [hs, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht.ne']

/-- The homogeneous extension is homogeneous. -/
lemma homogeneousOn_homExt (v : FinDist Ω → ℝ) : HomogeneousOn (homExt v) := fun t ht y hy => by
  rcases ht.eq_or_lt with rfl | ht
  · simp [homExt]
  · rw [homExt, homExt, normalize_smul ht hy]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- The extension of a homogeneous function is the function itself. -/
lemma homExt_eq {f : (Ω → ℝ) → ℝ} (hf : HomogeneousOn f) {y : Ω → ℝ} (hy : y ∈ Set.Ici 0) :
    homExt (fun b => f b) y = f y := by
  rcases (Finset.sum_nonneg fun i _ => hy i : 0 ≤ ∑ i, y i).eq_or_lt with h | h
  · have h0 : y = 0 := funext fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hy j).1 h.symm i (Finset.mem_univ i)
    rw [h0, hf.apply_zero, homExt]; simp
  · rw [homExt, ← hf _ h.le (normalize y : Ω → ℝ) fun i => (normalize y).2.1 i]
    refine congrArg f (funext fun i => ?_)
    rw [Pi.smul_apply, smul_eq_mul, normalize_apply hy h]
    field_simp

private lemma exists_abs_bound_of_continuous {v : FinDist Ω → ℝ} (hv : Continuous v) :
    ∃ B, 0 ≤ B ∧ ∀ b, |v b| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  exact ⟨B, (abs_nonneg _).trans (hB FinDist.uniform trivial), fun b => hB b trivial⟩

/-- The homogeneous extension of a continuous payoff is continuous. -/
lemma continuousOn_homExt {v : FinDist Ω → ℝ} (hv : Continuous v) :
    ContinuousOn (homExt v) (Set.Ici 0) := by
  intro y hy
  have hsum : Tendsto (fun z : Ω → ℝ => ∑ i, z i) (𝓝[Set.Ici 0] y) (𝓝 (∑ i, y i)) :=
    ((continuous_finsetSum _ fun i _ => continuous_apply i).tendsto y).mono_left nhdsWithin_le_nhds
  rcases (Finset.sum_nonneg fun i _ => hy i : 0 ≤ ∑ i, y i).eq_or_lt with h | h
  · obtain ⟨B, hB0, hB⟩ := exists_abs_bound_of_continuous hv
    rw [ContinuousWithinAt, homExt, ← h, zero_mul]
    rw [← h] at hsum
    have h1 : Tendsto (fun z : Ω → ℝ => |∑ i, z i| * B) (𝓝[Set.Ici 0] y) (𝓝 0) := by
      simpa using hsum.abs.mul_const B
    refine squeeze_zero_norm (fun z => ?_) h1
    rw [Real.norm_eq_abs, homExt, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  · refine hsum.mul ((hv.tendsto _).comp (tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => ?_)))
    have h1 : Tendsto (fun z : Ω → ℝ => z i / ∑ j, z j) (𝓝[Set.Ici 0] y)
        (𝓝 (y i / ∑ j, y j)) :=
      (((continuous_apply i).tendsto y).mono_left nhdsWithin_le_nhds).div hsum h.ne'
    have h2 : (normalize y : Ω → ℝ) i = y i / ∑ j, y j := normalize_apply hy h i
    refine Tendsto.congr' ?_ (h2 ▸ h1)
    filter_upwards [hsum.eventually (lt_mem_nhds h), self_mem_nhdsWithin] with z hz hz'
    exact (normalize_apply hz' hz i).symm

/-! ### Expected posterior payoffs -/

/-- The expected posterior payoff `V_v(P, π) = n ∫ f(π ⊙ b) μ_P(db)`. -/
noncomputable def posteriorValue (v : FinDist Ω → ℝ) (P : Experiment Ω X) (π : FinDist Ω) : ℝ :=
  Fintype.card Ω * ∫ b, homExt v (fun i => π i * b i) ∂P.signalDist

/-- `P` and `Q` have the same expected posterior payoff at every (full-support) prior. -/
def SamePosteriorValue (v : FinDist Ω → ℝ) (P : Experiment Ω X) (Q : Experiment Ω Y) : Prop :=
  ∀ π, FullSupport π → posteriorValue v P π = posteriorValue v Q π

/-- A decision maker's value is the expected posterior payoff for `v = h_d`. -/
lemma posteriorValue_maxScore (d : DecisionProblem Ω A) [d.Continuous] (P : Experiment Ω X)
    (π : FinDist Ω) : posteriorValue (fun b => d.maxScore b) P π = value d P π := by
  rw [value_eq_signalDist, posteriorValue]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun b => ?_))
  exact homExt_eq (fun t ht y _ => d.maxScore_smul ht y)
    (mul_belief_nonneg (fun i => π.2.1 i) b)

/-- The expected posterior payoff as an integral over signals, for any dominating measure. -/
private lemma posteriorValue_eq_integral {v : FinDist Ω → ℝ} (hv : Continuous v)
    {P : Experiment Ω X} {lam : Measure X} {g : X → Ω → ℝ} (hg : P.HasDensity lam g)
    (π : FinDist Ω) : posteriorValue v P π = ∫ x, homExt v (fun i => π i * g x i) ∂lam := by
  have hc : Continuous fun b : FinDist Ω => homExt v fun i => π i * b i :=
    (continuousOn_homExt hv).comp_continuous (continuous_mul_belief π)
      (mul_belief_nonneg fun i => π.2.1 i)
  have hms : Measurable fun x => ∑ i, g x i := Finset.measurable_sum _ fun j _ => hg.measurable j
  have h0 : ∀ x, 0 ≤ ∑ i, g x i := fun x => Finset.sum_nonneg fun i _ => hg.nonneg x i
  rw [posteriorValue, ← P.integral_sumLaw_posterior (f := fun b => homExt v fun i => π i * b i)
    hc.measurable]
  have h1 : ∀ᵐ x ∂P.sumLaw, homExt v (fun i => π i * P.posterior x i)
      = homExt v fun i => π i * (g x i / ∑ j, g x j) := by
    filter_upwards [P.posterior_eq_likelihood, hg.likelihood_eq] with x h1 h2
    simp only [h1, h2]
  rw [integral_congr_ae h1, hg.sumLaw_eq,
    integral_withDensity_eq_integral_toReal_smul hms.ennreal_ofReal (by simp)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (h0 x), smul_eq_mul]
  rw [← homogeneousOn_homExt v _ (h0 x) (fun i => π i * (g x i / ∑ j, g x j))
    fun i => mul_nonneg (π.2.1 i) (div_nonneg (hg.nonneg x i) (h0 x))]
  refine congrArg _ (funext fun i => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases (h0 x).eq_or_lt with h | h
  · rw [← h, (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hg.nonneg x j).1 h.symm i
      (Finset.mem_univ i)]
    simp
  · field_simp

/-- The expected posterior payoff under a finite experiment. -/
lemma posteriorValue_ofMatrix {v : FinDist Ω → ℝ} (hv : Continuous v) {G : Type*} [Fintype G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] {q : G → Ω → ℝ} (h0 : ∀ x i, 0 ≤ q x i)
    (h1 : ∀ i, ∑ x, q x i = 1) (π : FinDist Ω) :
    posteriorValue v (Experiment.ofMatrix q h0 h1) π
      = ∑ x, homExt v fun i => π i * q x i := by
  rw [posteriorValue_eq_integral hv (Experiment.hasDensity_ofMatrix h0 h1),
    integral_fintype .of_finite]
  simp [measureReal_def]

/-! ### Joint dependence -/

variable [DecidableEq Ω]

/-- The collection `𝓘(v)` of the sets of at least two states on which the payoff depends
jointly. -/
def jointSets (v : FinDist Ω → ℝ) : Set (Finset Ω) :=
  {S | 2 ≤ S.card ∧ ∃ y ∈ Set.Ici 0, interaction (homExt v) S y ≠ 0}

/-- Raising one weight changes the extension of a Hölder continuous payoff by at most
`K |y|^(1-β) t^β`. -/
private lemma abs_homExt_add_single_sub_le {v : FinDist Ω → ℝ} {C : ℝ≥0} {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : β ≤ 1) (hv : HolderWith C β v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ Set.Ici 0, ∀ (j : Ω) (t : ℝ), 0 ≤ t →
      |homExt v (y + Pi.single j t) - homExt v y|
        ≤ K * ((∑ i, y i + t) ^ (1 - (β : ℝ)) * t ^ (β : ℝ)) := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_bound_of_continuous (hv.continuous hβ0)
  refine ⟨C + B, by positivity, fun y hy j t ht => ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · have : y + Pi.single j (0 : ℝ) = y := by simp
    rw [this, sub_self, abs_zero, Real.zero_rpow (by exact_mod_cast hβ0.ne')]; simp
  set z := y + Pi.single j t with hz
  set s := ∑ i, y i with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => hy i
  have hzs : ∑ i, z i = s + t := by simp [hz, Finset.sum_add_distrib, hs]
  have hz0 : z ∈ Set.Ici 0 := fun i => by
    have h1 : 0 ≤ (Pi.single j t : Ω → ℝ) i := by
      by_cases h : i = j
      · subst h; simpa using ht.le
      · simp [h]
    exact add_nonneg (hy i) h1
  have hst : 0 < s + t := by linarith
  have hβ1 : (β : ℝ) ≤ 1 := by exact_mod_cast hβ
  have hβ0' : (0 : ℝ) < β := by exact_mod_cast hβ0
  -- `t ≤ |z|^(1-β) t^β`
  have hte : t ≤ (s + t) ^ (1 - (β : ℝ)) * t ^ (β : ℝ) := by
    calc t = t ^ (1 - (β : ℝ)) * t ^ (β : ℝ) := by rw [← Real.rpow_add ht]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ht.le (by linarith) (by linarith)) (Real.rpow_nonneg ht.le _)
  -- the distance between the two beliefs
  have hd : s * |v (normalize z) - v (normalize y)|
      ≤ C * ((s + t) ^ (1 - (β : ℝ)) * t ^ (β : ℝ)) := by
    rcases hs0.eq_or_lt with h | h
    · rw [← h, zero_mul]; positivity
    have hdist : dist (normalize z) (normalize y) ≤ t / (s + t) := by
      rw [Subtype.dist_eq, dist_pi_le_iff (by positivity)]
      intro i
      have h1 : (normalize z : Ω → ℝ) i = z i / (s + t) :=
        (normalize_apply hz0 (by rw [hzs]; exact hst) i).trans (by rw [hzs])
      have h2 : (normalize y : Ω → ℝ) i = y i / s := normalize_apply hy h i
      have h3 : y i ≤ s := Finset.single_le_sum (fun k _ => hy k) (Finset.mem_univ i)
      have h4 : 0 ≤ y i := hy i
      change dist ((normalize z : Ω → ℝ) i) ((normalize y : Ω → ℝ) i) ≤ _
      rw [h1, h2, Real.dist_eq, div_sub_div _ _ hst.ne' h.ne', abs_div,
        abs_of_pos (mul_pos hst h), div_le_div_iff₀ (mul_pos hst h) hst]
      have h5 : |z i * s - (s + t) * y i| ≤ t * s := by
        by_cases hij : i = j
        · subst hij
          have : z i = y i + t := by simp [hz]
          rw [this, abs_le]; constructor <;> nlinarith
        · have : z i = y i := by simp [hz, hij]
          rw [this, abs_le]; constructor <;> nlinarith
      nlinarith [abs_nonneg (z i * s - (s + t) * y i)]
    have h1 := hv.dist_le (normalize z) (normalize y)
    rw [Real.dist_eq] at h1
    have h2 : |v (normalize z) - v (normalize y)| ≤ C * (t / (s + t)) ^ (β : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist hβ0'.le) C.2)
    have h3 : (s + t) * (t / (s + t)) ^ (β : ℝ) = (s + t) ^ (1 - (β : ℝ)) * t ^ (β : ℝ) := by
      rw [Real.div_rpow ht.le hst.le, Real.rpow_sub hst, Real.rpow_one]; field_simp
    calc s * |v (normalize z) - v (normalize y)|
        ≤ (s + t) * (C * (t / (s + t)) ^ (β : ℝ)) :=
          mul_le_mul (by linarith) h2 (abs_nonneg _) hst.le
      _ = _ := by rw [← h3]; ring
  have hexp : homExt v z - homExt v y
      = s * (v (normalize z) - v (normalize y)) + t * v (normalize z) := by
    rw [homExt, homExt, hzs, ← hs]; ring
  rw [hexp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_pos ht, add_mul]
  refine add_le_add hd ?_
  calc t * |v (normalize z)| ≤ t * B := mul_le_mul_of_nonneg_left (hB _) ht.le
    _ = B * t := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hte hB0

/-- The joint part of the extension of a Hölder continuous payoff satisfies the assumptions of
Lemma 2. -/
lemma isJointKernel_homExt {v : FinDist Ω → ℝ} {C : ℝ≥0} {β : ℝ≥0} (hβ0 : 0 < β) (hβ : β ≤ 1)
    (hv : HolderWith C β v) (S : Finset Ω) :
    IsJointKernel (interaction (homExt v) S) S β where
  continuousOn := continuousOn_interaction (continuousOn_homExt (hv.continuous hβ0)) S
  homogeneousOn := (homogeneousOn_homExt v).interaction S
  eq_zero _ _ _ hi h := interaction_eq_zero_of_apply_eq_zero _ hi h
  indicator y _ := interaction_indicator _ S y
  growth := by
    obtain ⟨K, hK0, hK⟩ := abs_homExt_add_single_sub_le hβ0 hβ hv
    have hβ1 : 0 ≤ 1 - (β : ℝ) := sub_nonneg.2 (by exact_mod_cast hβ)
    refine ⟨2 ^ Fintype.card Ω * (K * (Fintype.card Ω : ℝ) ^ (1 - (β : ℝ))), by positivity,
      fun y hy i hi j hj hj0 hmax _ => ?_⟩
    have hyi : 0 ≤ y i := hy i
    have hB : ∀ T ⊆ S.erase j,
        |homExt v (Set.indicator ↑(insert j T) y) - homExt v (Set.indicator ↑T y)|
        ≤ K * (Fintype.card Ω : ℝ) ^ (1 - (β : ℝ)) * (y i ^ (1 - (β : ℝ)) * y j ^ (β : ℝ)) := by
      intro T hT
      have hjT : j ∉ T := fun h => Finset.notMem_erase j S (hT h)
      have h1 : Set.indicator ↑(insert j T) y
          = Set.indicator ↑T y + (Pi.single j (y j) : Ω → ℝ) := by
        ext l
        by_cases hl : l = j
        · subst hl; simp [Set.indicator, hjT]
        · simp [Set.indicator, hl]
      have h2 : ∑ l, Set.indicator ↑T y l + y j ≤ Fintype.card Ω * y i := by
        have h3 : ∑ l, Set.indicator ↑T y l + y j = ∑ l, Set.indicator ↑(insert j T) y l := by
          rw [h1]; simp [Finset.sum_add_distrib]
        rw [h3]
        refine (Finset.sum_le_card_nsmul _ _ (y i) fun l _ => ?_).trans_eq (by simp)
        unfold Set.indicator
        split_ifs with hl
        · refine hmax l ?_
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 hl) with rfl | hl
          exacts [hj, Finset.mem_of_mem_erase (hT hl)]
        · exact hyi
      rw [h1]
      refine (hK _ (Set.indicator_nonneg fun i _ => hy i) j (y j) hj0.le).trans ?_
      have h4 : 0 ≤ ∑ l, Set.indicator ↑T y l := Finset.sum_nonneg fun l _ =>
        Set.indicator_nonneg (fun i _ => hy i) l
      have h5 := Real.rpow_le_rpow (by linarith) h2 hβ1
      rw [Real.mul_rpow (Nat.cast_nonneg _) hyi] at h5
      have h6 : 0 ≤ y j ^ (β : ℝ) := Real.rpow_nonneg hj0.le _
      calc K * ((∑ l, Set.indicator ↑T y l + y j) ^ (1 - (β : ℝ)) * y j ^ (β : ℝ))
          ≤ K * ((Fintype.card Ω : ℝ) ^ (1 - (β : ℝ)) * y i ^ (1 - (β : ℝ)) * y j ^ (β : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 h6) hK0
        _ = _ := by ring
    refine (abs_interaction_le_of_forall _ hj y hB).trans ?_
    have h7 : (2 : ℝ) ^ (S.erase j).card ≤ 2 ^ Fintype.card Ω :=
      pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ _)
    refine (mul_le_mul_of_nonneg_right h7 (mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg hyi _) (Real.rpow_nonneg hj0.le _)))).trans_eq (by ring)

end MathEconLib.Information
