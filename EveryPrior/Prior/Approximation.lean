/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.EqualValues.PosteriorPayoffs
public import EveryPrior.Experiment.Comparison
public import EveryPrior.ForMathlib.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Finitely many priors and approximate comparisons

## Main statements

* `exists_finite_not_sameValue`: values at a fixed finite list of priors do not determine the value
  function, even among finite experiments.
* `uniform_approximation_iff`: **Proposition S7**. States with the same optimal action in `d` have
  an optimal action in common in `g` if and only if, whenever values in `d` are close enough at
  suitable finitely many priors, values in `g` are close at every prior.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Remark 3, Section S.4.2 and Proposition S7.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace MathEconLib.Probability
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MathEconLib.Information

universe u

variable {Ω : Type u} {A B X Y : Type*} [Fintype Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B]

/-! ### Continuity in the experiment and the prior -/

/-- The distributions of the posterior under the uniform prior. -/
private def meanUniform (Ω : Type*) [Fintype Ω] : Set (ProbabilityMeasure (FinDist Ω)) :=
  {μ | ∀ i, ∫ b, b i ∂(μ : Measure (FinDist Ω)) = 1 / Fintype.card Ω}

private lemma isCompact_meanUniform : IsCompact (meanUniform Ω) := by
  refine IsClosed.isCompact ?_
  rw [meanUniform, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq
    (ProbabilityMeasure.continuous_integral_of_compactSpace (FinDist.continuous_apply i))
    continuous_const

/-- The average loss at the weights `π i * b i`. For the posterior law under the uniform prior,
multiplying by the number of states gives the expected loss at `π`. -/
noncomputable def meanPosteriorLoss (d : DecisionProblem Ω A)
    (μ : ProbabilityMeasure (FinDist Ω)) (π : FinDist Ω) : ℝ :=
  ∫ b, d.loss (fun i => π i * b i) ∂(μ : Measure (FinDist Ω))

omit [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] in
/-- The average loss is jointly continuous in the posterior law and prior. -/
lemma continuous_meanPosteriorLoss (d : DecisionProblem Ω A) [d.Continuous] :
    Continuous fun p : ProbabilityMeasure (FinDist Ω) × FinDist Ω =>
      meanPosteriorLoss d p.1 p.2 := by
  obtain ⟨C, hC0, hC⟩ := d.exists_loss_lipschitz
  refine continuous_prod_of_continuous_lipschitzWith' _ (Real.toNNReal C)
    (fun μ => LipschitzWith.of_dist_le_mul fun π π' => ?_)
    fun π => ProbabilityMeasure.continuous_integral_of_compactSpace
      (d.continuous_loss.comp (continuous_mul_belief π))
  have hint : ∀ π : FinDist Ω, Integrable (fun b : FinDist Ω => d.loss fun i => π i * b i)
      (μ : Measure (FinDist Ω)) := fun π =>
    integrable_comp_mul_belief d.continuous_loss.continuousOn (fun i => π.2.1 i) _
  rw [Real.coe_toNNReal _ hC0, Real.dist_eq]
  simp only [meanPosteriorLoss]
  rw [← integral_sub (hint π) (hint π')]
  refine (abs_integral_le_integral_abs).trans ?_
  have hb : ∀ b : FinDist Ω, |d.loss (fun i => π i * b i) - d.loss fun i => π' i * b i|
      ≤ C * dist π π' := fun b => by
    refine (hC _ _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    -- Weight each coordinate bound by its belief mass before summing.
    have hsum : ∑ i, dist π π' * b i = dist π π' := by
      rw [← Finset.mul_sum, show ∑ i, b i = 1 from b.2.2, mul_one]
    refine le_trans ?_ hsum.le
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ b i from b.2.1 i)]
    exact mul_le_mul_of_nonneg_right (dist_le_pi_dist (π : Ω → ℝ) π' i) (b.2.1 i)
  refine (integral_mono ((hint π).sub (hint π')).abs (integrable_const _) hb).trans_eq ?_
  simp

variable [Nonempty Ω]

/-- The distribution `μ_P` as a probability measure. -/
private noncomputable def Experiment.signalProb (P : Experiment Ω X) : ProbabilityMeasure
    (FinDist Ω) :=
  ⟨P.signalDist, inferInstance⟩

private lemma Experiment.signalProb_mem (P : Experiment Ω X) : P.signalProb ∈ meanUniform Ω :=
  fun i => integral_signalDist P i

private lemma value_sub_value (d : DecisionProblem Ω A) [d.Continuous] (P : Experiment Ω X)
    (Q : Experiment Ω Y) (π : FinDist Ω) :
    value d P π - value d Q π
      = Fintype.card Ω *
        (meanPosteriorLoss d Q.signalProb π - meanPosteriorLoss d P.signalProb π) := by
  rw [value_eq_sub_loss_signalDist, value_eq_sub_loss_signalDist]
  simp only [meanPosteriorLoss, Experiment.signalProb, ProbabilityMeasure.coe_mk]
  ring

/-- Differences in value are bounded over priors. -/
private lemma bddAbove_abs_value_sub (d : DecisionProblem Ω A) [d.Continuous] (P : Experiment Ω X)
    (Q : Experiment Ω Y) : BddAbove (Set.range fun ρ => |value d P ρ - value d Q ρ|) := by
  exact (isCompact_range ((continuous_value d P).sub (continuous_value d Q)).abs).bddAbove

/-- Every distribution of beliefs with mean `(1/n, …, 1/n)` comes from an experiment. -/
private lemma exists_signalProb_eq {μ : ProbabilityMeasure (FinDist Ω)} (hμ : μ ∈ meanUniform Ω) :
    ∃ P : Experiment Ω (FinDist Ω), P.signalProb = μ :=
  ⟨Experiment.ofSignalDist (μ : Measure (FinDist Ω)) hμ,
    Subtype.ext (Experiment.signalDist_ofSignalDist _ _)⟩

/-- **Proposition S7 (Uniform approximation).** Let `d` have a unique optimal action for each known
state. States with the same optimal action in `d` also have an optimal action in common in `g` if
and only if for every `ε > 0` there are finitely many full-support priors and a `δ > 0` such that
values in `g` differ by less than `ε`, uniformly over all priors, whenever values in `d` differ by
at most `δ` at these finitely many priors. -/
theorem uniform_approximation_iff {d : DecisionProblem Ω A} [d.Continuous] (hd : d.UniqueOptimal)
    (g : DecisionProblem Ω B) [g.Continuous] :
    (∀ i, ∃ a, ∀ j ∈ d.cell i, a ∈ g.optimalIn j) ↔
      ∀ ε : ℝ, 0 < ε → ∃ (F : Finset (FinDist Ω)) (δ : ℝ), (∀ π ∈ F, FullSupport π) ∧ 0 < δ ∧
        ∀ (X Y : Type u) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
          [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
            (∀ π ∈ F, |value d P π - value d Q π| ≤ δ) →
          ⨆ ρ, |value g P ρ - value g Q ρ| < ε := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  rw [← sameValue_transfer_iff hd]
  constructor
  · intro h ε hε
    let X := ProbabilityMeasure (FinDist Ω) × ProbabilityMeasure (FinDist Ω) × FinDist Ω
    let ι := {π : FinDist Ω // FullSupport π} × {δ : ℝ // 0 < δ}
    -- pairs of experiments and priors at which values in `g` differ by `ε / 2`
    let s : Set X := (meanUniform Ω ×ˢ meanUniform Ω ×ˢ Set.univ) ∩
      {x | ε / 2 ≤ |Fintype.card Ω *
        (meanPosteriorLoss g x.2.1 x.2.2 - meanPosteriorLoss g x.1 x.2.2)|}
    let t : ι → Set X := fun j =>
      {x | |Fintype.card Ω *
        (meanPosteriorLoss d x.2.1 j.1.1 - meanPosteriorLoss d x.1 j.1.1)| ≤ j.2.1}
    have hc1 : Continuous fun x : X => meanPosteriorLoss g x.2.1 x.2.2 :=
      (continuous_meanPosteriorLoss g).comp (by fun_prop : Continuous fun x : X => (x.2.1, x.2.2))
    have hc2 : Continuous fun x : X => meanPosteriorLoss g x.1 x.2.2 :=
      (continuous_meanPosteriorLoss g).comp (by fun_prop : Continuous fun x : X => (x.1, x.2.2))
    have hc3 : ∀ π : FinDist Ω, Continuous fun x : X => meanPosteriorLoss d x.2.1 π := fun π =>
      (continuous_meanPosteriorLoss d).comp (by fun_prop : Continuous fun x : X => (x.2.1, π))
    have hc4 : ∀ π : FinDist Ω, Continuous fun x : X => meanPosteriorLoss d x.1 π := fun π =>
      (continuous_meanPosteriorLoss d).comp (by fun_prop : Continuous fun x : X => (x.1, π))
    have hs : IsCompact s := by
      refine (isCompact_meanUniform.prod (isCompact_meanUniform.prod isCompact_univ)).inter_right ?_
      exact isClosed_le continuous_const ((hc1.sub hc2).const_mul _).abs
    have ht : ∀ j, IsClosed (t j) := fun j =>
      isClosed_le (((hc3 _).sub (hc4 _)).const_mul _).abs continuous_const
    have hdisj : Disjoint s (⋂ j, t j) := by
      rw [Set.disjoint_left]
      rintro ⟨μ, ν, ρ⟩ ⟨⟨hμ, hν, -⟩, hx⟩ hx'
      obtain ⟨P, rfl⟩ := exists_signalProb_eq hμ
      obtain ⟨Q, rfl⟩ := exists_signalProb_eq hν
      have h1 : P ∼[d] Q := fun π hπ => by
        rw [← sub_eq_zero, value_sub_value, ← abs_nonpos_iff]
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        rw [zero_add]
        exact Set.mem_iInter.1 hx' (⟨π, hπ⟩, ⟨δ, hδ⟩)
      have h2 := (h _ _ P Q h1).integral_loss_eq ρ fun i => ρ.2.1 i
      have h3 : ε / 2 ≤ |Fintype.card Ω *
          (meanPosteriorLoss g Q.signalProb ρ - meanPosteriorLoss g P.signalProb ρ)| :=
        hx
      rw [show meanPosteriorLoss g Q.signalProb ρ = meanPosteriorLoss g P.signalProb ρ from h2.symm,
        sub_self, mul_zero, abs_zero] at h3
      linarith
    obtain ⟨u, hu⟩ := hs.elim_finite_subfamily_closed t ht hdisj
    classical
    obtain ⟨δ, hδ, hδu⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ u, δ ≤ j.2.1 := by
      rcases u.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, by simp⟩
      · obtain ⟨j, -, hj⟩ := u.exists_min_image (fun j => j.2.1) hne
        exact ⟨j.2.1, j.2.2, hj⟩
    refine ⟨u.image fun j => j.1.1, δ, fun π hπ => ?_, hδ, fun X Y _ _ _ _ P Q hPQ => ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hπ
      exact j.1.2
    · refine lt_of_le_of_lt (ciSup_le fun ρ => ?_) (half_lt_self hε)
      by_contra! hρ
      rw [value_sub_value] at hρ
      have hmem : (P.signalProb, Q.signalProb, ρ) ∈ s :=
        ⟨⟨P.signalProb_mem, Q.signalProb_mem, trivial⟩, hρ.le⟩
      refine Set.disjoint_left.1 hu hmem ?_
      simp only [Set.mem_iInter]
      intro j hj
      have h1 := hPQ j.1.1 (Finset.mem_image_of_mem _ hj)
      rw [value_sub_value] at h1
      exact h1.trans (hδu j hj)
  · intro h X Y _ _ _ _ P Q hPQ ρ _
    rw [← sub_eq_zero, ← abs_nonpos_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨F, δ, hF, hδ, h1⟩ := h ε hε
    have h2 := h1 X Y P Q fun π hπ => by rw [hPQ π (hF π hπ), sub_self, abs_zero]; exact hδ.le
    rw [zero_add]
    exact (le_ciSup (bddAbove_abs_value_sub g P Q) ρ).trans h2.le

/-- Proposition S7 with a nonempty set of interior priors and arbitrary signal spaces. -/
theorem exists_nonempty_priors_approx.{w, w'} {d : DecisionProblem Ω A} [d.Continuous]
    (hd : d.UniqueOptimal) (g : DecisionProblem Ω B) [g.Continuous]
    (h : ∀ i, ∃ a, ∀ j ∈ d.cell i, a ∈ g.optimalIn j) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset (FinDist Ω)) (δ : ℝ), F.Nonempty ∧ (∀ π ∈ F, FullSupport π) ∧ 0 < δ ∧
      ∀ (X : Type w) (Y : Type w') [MeasurableSpace X] [MeasurableSpace Y]
        (P : Experiment Ω X) (Q : Experiment Ω Y),
        (∀ π ∈ F, |value d P π - value d Q π| ≤ δ) →
        ⨆ ρ, |value g P ρ - value g Q ρ| < ε := by
  classical
  obtain ⟨F, δ, hF, hδ, hbound⟩ := (uniform_approximation_iff hd g).1 h ε hε
  refine ⟨insert FinDist.uniform F, δ, ⟨_, Finset.mem_insert_self _ _⟩, ?_, hδ,
    fun X Y _ _ P Q hPQ => ?_⟩
  · intro π hπ
    rcases Finset.mem_insert.1 hπ with rfl | hp
    · exact fullSupport_uniform
    · exact hF π hp
  · obtain ⟨P', hP⟩ := exists_signalProb_eq P.signalProb_mem
    obtain ⟨Q', hQ⟩ := exists_signalProb_eq Q.signalProb_mem
    have h1 := hbound _ _ P' Q' fun π hπ => by
      have h2 := hPQ π (Finset.mem_insert_of_mem hπ)
      rw [value_sub_value, hP, hQ]
      rwa [value_sub_value] at h2
    simpa only [value_sub_value, hP, hQ] using h1

/-! ### No finite list of priors is enough -/

omit [Nonempty Ω] in
/-- Two different vectors of weights on distinct points are told apart by a continuous function. -/
private lemma exists_continuous_separating {G : Type*} [Finite G] {b : G → FinDist Ω}
    (hb : Function.Injective b) (x₀ : G) :
    ∃ v : FinDist Ω → ℝ, Continuous v ∧ v (b x₀) ≠ 0 ∧ ∀ x, x ≠ x₀ → v (b x) = 0 := by
  have := Fintype.ofFinite G
  classical
  refine ⟨fun β => ∏ x ∈ Finset.univ.erase x₀, dist β (b x), by fun_prop, ?_, fun x hx => ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun x hx => ?_
    exact dist_ne_zero.2 fun h => (Finset.mem_erase.1 hx).1 (hb h).symm
  · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hx, Finset.mem_univ x⟩) (dist_self _)

/-- Arbitrarily many distinct interior beliefs whose average is uniform. -/
private lemma exists_points {i₀ j₀ : Ω} (hne : i₀ ≠ j₀) (N : ℕ) :
    ∃ b : Fin N × Bool → FinDist Ω, Function.Injective b ∧ (∀ x, FullSupport (b x)) ∧
      ∀ i, ∑ x, b x i = Fintype.card (Fin N × Bool) * (1 / Fintype.card Ω) := by
  classical
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  set n : ℝ := (Fintype.card Ω : ℝ) with hn'
  -- pairs on a segment, symmetric about the uniform belief
  let sg : Bool → ℝ := fun k => if k then 1 else -1
  let r : Fin N → ℝ := fun m => (((m : ℕ) : ℝ) + 1) / (n * (N + 1))
  have hr0 : ∀ m, 0 < r m := fun m => by positivity
  have hr1 : ∀ m, r m < 1 / n := fun m => by
    have h1 : ((m : ℕ) : ℝ) + 1 < N + 1 := by
      have : ((m : ℕ) : ℝ) < N := by exact_mod_cast m.2
      linarith
    rw [div_lt_div_iff₀ (by positivity) hn, one_mul, mul_comm]
    exact mul_lt_mul_of_pos_left h1 hn
  have hrinj : ∀ m m', r m = r m' → m = m' := fun m m' h => by
    have h1 := mul_right_cancel₀ (inv_ne_zero (by positivity : n * ((N : ℝ) + 1) ≠ 0)) h
    exact Fin.ext (by exact_mod_cast add_right_cancel h1)
  let e : Ω → ℝ := fun i => (if i = i₀ then 1 else 0) - if i = j₀ then 1 else 0
  have he : ∑ i, e i = 0 := by simp [e]
  have he1 : ∀ i, |e i| ≤ 1 := fun i => by
    simp only [e]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    all_goals norm_num
  have hpos : ∀ (x : Fin N × Bool) i, 0 < 1 / n + sg x.2 * r x.1 * e i := fun x i => by
    have h1 : |sg x.2 * r x.1 * e i| < 1 / n := by
      have h2 : |sg x.2| = 1 := by simp only [sg]; split_ifs <;> simp
      rw [abs_mul, abs_mul, h2, one_mul, abs_of_pos (hr0 _)]
      exact (mul_le_of_le_one_right (hr0 _).le (he1 i)).trans_lt (hr1 _)
    linarith [neg_abs_le (sg x.2 * r x.1 * e i)]
  refine ⟨fun x => ⟨fun i => 1 / n + sg x.2 * r x.1 * e i, fun i => (hpos x i).le, ?_⟩, ?_, hpos,
    fun i => ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, he]; simp [n]
  · rintro ⟨m, k⟩ ⟨m', k'⟩ h
    have h1 : 1 / n + sg k * r m * e i₀ = 1 / n + sg k' * r m' * e i₀ :=
      congrFun (congrArg Subtype.val h) i₀
    have h2 : e i₀ = 1 := by simp [e, hne]
    rw [h2, mul_one, mul_one, add_right_inj] at h1
    have h3 := hr0 m
    have h4 := hr0 m'
    cases k <;> cases k' <;> simp only [sg, ite_true, Bool.false_eq_true, ite_false] at h1
    · rw [hrinj m m' (by linarith)]
    · exfalso; linarith
    · exfalso; linarith
    · rw [hrinj m m' (by linarith)]
  · change ∑ x : Fin N × Bool, (1 / n + sg x.2 * r x.1 * e i) = _
    have h1 : ∑ x : Fin N × Bool, sg x.2 * r x.1 * e i = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [Fintype.sum_bool]
      simp only [sg, ite_true, Bool.false_eq_true, ite_false]; ring
    rw [Finset.sum_add_distrib, h1, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

section Weights

variable {G : Type*} [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {b : G → FinDist Ω} {w : G → ℝ}

private lemma homExt_smul_belief (u : FinDist Ω → ℝ) {r : ℝ} (hr : 0 ≤ r) (β : FinDist Ω) :
    homExt u (r • (β : Ω → ℝ)) = r * u β := by
  have h1 : ∑ i, β i = 1 := β.2.2
  rw [homogeneousOn_homExt u r hr (β : Ω → ℝ) fun i => β.2.1 i, homExt, h1, one_mul]
  refine congrArg (fun γ => r * u γ) (Subtype.ext (funext fun i => ?_))
  refine (normalize_apply (y := fun i => β i) (fun i => β.2.1 i) (by rw [h1]; exact one_pos)
    i).trans ?_
  change β i / ∑ j, β j = β i
  rw [h1, div_one]

/-- Expectations over the posterior of this experiment. -/
private lemma integral_ofPoints {u : FinDist Ω → ℝ} (hu : Continuous u) (hw0 : ∀ x, 0 ≤ w x)
    (hw : ∀ i, ∑ x, w x * b x i = 1 / Fintype.card Ω) :
    ∫ β, u β ∂(Experiment.ofPoints w hw0 b hw).signalDist = ∑ x, w x * u (b x) := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hun : ∀ i, (FinDist.uniform : FinDist Ω) i = 1 / Fintype.card Ω := fun i => by simp
  have h1 : posteriorValue u (.ofPoints w hw0 b hw) FinDist.uniform
      = ∑ x, homExt u fun i => (FinDist.uniform : FinDist Ω) i
        * ((Fintype.card Ω : ℝ) * w x * b x i) := posteriorValue_ofMatrix hu _ _ _
  have h3 : ∀ β : FinDist Ω, homExt u (fun i => (FinDist.uniform : FinDist Ω) i * β i)
      = 1 / Fintype.card Ω * u β := fun β => by
    rw [← homExt_smul_belief u (by positivity) β]
    exact congrArg _ (funext fun i => by rw [hun, Pi.smul_apply, smul_eq_mul])
  have h4 : ∀ x, homExt u (fun i => (FinDist.uniform : FinDist Ω) i
      * ((Fintype.card Ω : ℝ) * w x * b x i)) = w x * u (b x) := fun x => by
    rw [← homExt_smul_belief u (hw0 x) (b x)]
    refine congrArg _ (funext fun i => ?_)
    rw [hun, Pi.smul_apply, smul_eq_mul]; field_simp
  rw [posteriorValue] at h1
  simp only [h3, h4, integral_const_mul] at h1
  rw [← h1]; field_simp

end Weights

omit [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [Nonempty Ω] [TopologicalSpace A] in
/-- A perturbation of the weights that preserves the first moments and the values in `d` at the
priors in `F`. -/
private lemma exists_perturbation {G : Type*} [Fintype G] (b : G → FinDist Ω)
    (d : DecisionProblem Ω A)
    (F : Finset (FinDist Ω)) (hG : Fintype.card Ω + F.card < Fintype.card G) :
    ∃ c : G → ℝ, c ≠ 0 ∧ (∀ i, ∑ x, c x * b x i = 0) ∧
      ∀ π ∈ F, ∑ x, c x * d.loss (fun i => π i * b x i) = 0 := by
  let T : (G → ℝ) →ₗ[ℝ] (Ω ⊕ F → ℝ) :=
    { toFun := fun c => Sum.elim (fun i => ∑ x, c x * b x i)
        fun π => ∑ x, c x * d.loss fun i => π.1 i * b x i
      map_add' := fun c c' => by
        ext (i | π) <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t c => by
        ext (i | π) <;> simp [Finset.mul_sum, mul_assoc] }
  obtain ⟨c, hc, hc0⟩ : ∃ c ∈ LinearMap.ker T, c ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt ?_)
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe] using hG
  have hT := LinearMap.mem_ker.1 hc
  exact ⟨c, hc0, fun i => congrFun hT (Sum.inl i), fun π hπ => congrFun hT (Sum.inr ⟨π, hπ⟩)⟩

/-- **Section S.4.2.** Let `d` have a unique optimal action for each known state, not the same one
for all states. Then values at a fixed finite list of priors do not determine the value function,
even for finite experiments. -/
theorem exists_finite_not_sameValue {d : DecisionProblem Ω A} [d.Continuous]
    (hd : d.UniqueOptimal) {i₀ j₀ : Ω} (hij : ¬ d.SameCell i₀ j₀) (F : Finset (FinDist Ω)) :
    ∃ (n : ℕ) (P Q : Experiment Ω (Fin n)), (∀ π ∈ F, value d P π = value d Q π) ∧
      ¬ P ∼[d] Q := by
  have hne : i₀ ≠ j₀ := fun h => hij (h ▸ d.sameCell_self i₀)
  let G := Fin (Fintype.card Ω + F.card + 1) × Bool
  obtain ⟨b, hinj, hpos, hmean⟩ : ∃ b : G → FinDist Ω, _ := exists_points hne _
  have hG : Fintype.card Ω + F.card < Fintype.card G := by
    simp only [G, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  obtain ⟨c, hc0, hc1, hc2⟩ := exists_perturbation b d F hG
  have hg0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast (Nat.zero_le _).trans_lt hG
  set t : ℝ := 1 / (Fintype.card G * (1 + ∑ x, |c x|)) with ht
  have hsum0 : 0 ≤ ∑ x, |c x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have ht0 : 0 < t := by positivity
  -- the two vectors of weights
  let w : ℝ → G → ℝ := fun s x => 1 / Fintype.card G + s * c x
  have hw0 : ∀ x, 0 ≤ w 0 x := fun x => by simp only [w, zero_mul, add_zero]; positivity
  have hwt : ∀ x, 0 ≤ w t x := fun x => by
    have h1 : |t * c x| ≤ 1 / Fintype.card G := by
      rw [abs_mul, abs_of_pos ht0, ht, div_mul_eq_mul_div, one_mul,
        div_le_div_iff₀ (by positivity) hg0, one_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hg0.le
      have := Finset.single_le_sum (f := fun x => |c x|) (fun x _ => abs_nonneg _)
        (Finset.mem_univ x)
      linarith
    simp only [w]; linarith [neg_abs_le (t * c x)]
  have hw1 : ∀ s i, ∑ x, w s x * b x i = 1 / Fintype.card Ω := fun s i => by
    simp only [w, add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hc1, mul_zero, add_zero, hmean]
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (one_div_mul_cancel hg0.ne')).trans
      (one_mul _))
  let P := Experiment.ofPoints (w 0) hw0 b (hw1 0)
  let Q := Experiment.ofPoints (w t) hwt b (hw1 t)
  obtain ⟨P', hP⟩ := P.exists_blackwellEquiv_fin
  obtain ⟨Q', hQ⟩ := Q.exists_blackwellEquiv_fin
  refine ⟨_, P', Q', fun π hπ => ?_, fun h' => ?_⟩
  · rw [← hP.value_eq, ← hQ.value_eq, Experiment.value_ofPoints, Experiment.value_ofPoints]
    have h1 : ∀ s, ∑ x, w s x * d.loss (fun i => π i * b x i)
        = ∑ x, 1 / Fintype.card G * d.loss fun i => π i * b x i := fun s => by
      simp only [w, add_mul, Finset.sum_add_distrib, mul_assoc]
      rw [← Finset.mul_sum (f := fun x => c x * d.loss fun i => π i * b x i), hc2 π hπ, mul_zero,
        add_zero]
    rw [h1, h1]
  · have h : P ∼[d] Q := fun π hπ => by rw [hP.value_eq, hQ.value_eq]; exact h' π hπ
    obtain ⟨x₀, hx₀⟩ : ∃ x, c x ≠ 0 := by
      by_contra! h0; exact hc0 (funext h0)
    obtain ⟨v, hv, hv0, hv1⟩ := exists_continuous_separating hinj x₀
    -- a function that vanishes outside `U_d` and at all but one of the points
    set u : FinDist Ω → ℝ := fun β => v β * (β i₀ * β j₀) with hu
    have huc : Continuous u :=
      hv.mul ((FinDist.continuous_apply i₀).mul (FinDist.continuous_apply j₀))
    have hu1 : ∀ s : ℝ, ∑ x, w s x * u (b x) = w s x₀ * u (b x₀) := fun s =>
      Finset.sum_eq_single x₀ (fun x _ hx => by simp [hu, hv1 x hx]) (by simp)
    have hopen : ∀ R : Experiment Ω G, ∫ β, u β ∂R.signalDist
        = ∫ β in d.undecidedBeliefs, u β ∂R.signalDist := fun R => by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun β hβ => ?_).symm
      by_contra h0
      refine hβ ⟨i₀, j₀, lt_of_le_of_ne (β.2.1 i₀) fun h => h0 ?_,
        lt_of_le_of_ne (β.2.1 j₀) fun h => h0 ?_, hij⟩
      · have h' : β i₀ = 0 := h.symm
        simp [hu, h']
      · have h' : β j₀ = 0 := h.symm
        simp [hu, h']
    have h2 := hopen P
    rw [h.restrict_eq hd, ← hopen, integral_ofPoints huc, integral_ofPoints huc, hu1, hu1] at h2
    have h3 : u (b x₀) ≠ 0 := mul_ne_zero hv0 (mul_ne_zero (hpos x₀ i₀).ne' (hpos x₀ j₀).ne')
    have h4 := mul_right_cancel₀ h3 h2
    simp only [w, zero_mul, add_zero] at h4
    exact mul_ne_zero ht0.ne' hx₀ (by linarith)

end MathEconLib.Information
