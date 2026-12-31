/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Uniqueness for multivariate Laplace transforms, and deconvolution

These are the analytic facts behind the recovery of likelihoods in `EveryPrior.EqualValues.Recover`.

## Main statements

* `MeasureTheory.Measure.ext_of_integral_translate_eq`: a nonzero continuous function `Φ` with
  exponential decay after tilting can be deconvolved: if `∫ Φ(z + r) μ(dr) = ∫ Φ(z + r) ν(dr)` for
  every `z`, then `μ = ν`.

## Implementation notes

The proof uses that the Laplace transform, on a nonempty open set of functionals, determines a
finite measure on a separable Banach space.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- If the moment generating functions agree near zero, then so do the characteristic functions. -/
private lemma complexMGF_I_eq_of_mgf_eq_near_zero {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {X : α → ℝ} {Y : β → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hμ : ∀ t : ℝ, |t| < ε → Integrable (fun x => Real.exp (t * X x)) μ)
    (hν : ∀ t : ℝ, |t| < ε → Integrable (fun x => Real.exp (t * Y x)) ν)
    (h : ∀ t : ℝ, |t| < ε → mgf X μ t = mgf Y ν t) :
    complexMGF X μ I = complexMGF Y ν I := by
  have hball : ∀ t : ℝ, |t| < ε → t ∈ Metric.ball (0 : ℝ) ε := fun t ht => by simpa using ht
  have h1 : Metric.ball (0 : ℝ) ε ⊆ interior (integrableExpSet X μ) :=
    interior_maximal (fun t ht => hμ t (by simpa using ht)) Metric.isOpen_ball
  have h2 : Metric.ball (0 : ℝ) ε ⊆ interior (integrableExpSet Y ν) :=
    interior_maximal (fun t ht => hν t (by simpa using ht)) Metric.isOpen_ball
  have hX : AnalyticOnNhd ℂ (complexMGF X μ) {z | z.re ∈ Metric.ball (0 : ℝ) ε} :=
    analyticOnNhd_complexMGF.mono fun z hz => h1 hz
  have hY : AnalyticOnNhd ℂ (complexMGF Y ν) {z | z.re ∈ Metric.ball (0 : ℝ) ε} :=
    analyticOnNhd_complexMGF.mono fun z hz => h2 hz
  have hconv : IsPreconnected {z : ℂ | z.re ∈ Metric.ball (0 : ℝ) ε} :=
    ((convex_ball (0 : ℝ) ε).linear_preimage reLm).isPreconnected
  have hreal : ∃ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), complexMGF X μ t = complexMGF Y ν t := by
    refine Eventually.frequently ?_
    have : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ Metric.ball (0 : ℝ) ε :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε)
    filter_upwards [this] with t ht
    rw [complexMGF_ofReal, complexMGF_ofReal, h t (by simpa using ht)]
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hX hY hconv (z₀ := (0 : ℂ))
    (by simpa using hε) ?_ (by simpa using hε)
  rw [frequently_iff_seq_forall] at hreal ⊢
  obtain ⟨xs, hxs, heq⟩ := hreal
  refine ⟨fun n => xs n, ?_, heq⟩
  rw [tendsto_nhdsWithin_iff] at hxs ⊢
  refine ⟨?_, by simpa using hxs.2⟩
  have := (continuous_ofReal.tendsto (0 : ℝ)).comp hxs.1
  rw [ofReal_zero] at this
  exact this

variable [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

/-- Uniqueness for Laplace transforms on a nonempty open set of functionals. -/
private theorem MeasureTheory.Measure.ext_of_integral_exp_dual {μ ν : Measure E}
    {V : Set (StrongDual ℝ E)}
    (hV : IsOpen V) (hne : V.Nonempty) (hμ : ∀ L ∈ V, Integrable (fun x => Real.exp (L x)) μ)
    (hν : ∀ L ∈ V, Integrable (fun x => Real.exp (L x)) ν)
    (h : ∀ L ∈ V, ∫ x, Real.exp (L x) ∂μ = ∫ x, Real.exp (L x) ∂ν) : μ = ν := by
  obtain ⟨L₀, hL₀⟩ := hne
  have hexp : Measurable fun x : E => Real.exp (L₀ x) := by fun_prop
  -- tilted measures
  let w : E → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (L₀ x))
  have hw : Measurable w := hexp.ennreal_ofReal
  have hfin : ∀ (m : Measure E), Integrable (fun x => Real.exp (L₀ x)) m →
      IsFiniteMeasure (m.withDensity w) := fun m hm =>
    isFiniteMeasure_withDensity_ofReal hm.2
  have := hfin μ (hμ L₀ hL₀)
  have := hfin ν (hν L₀ hL₀)
  have hint : ∀ (m : Measure E) (g : E → ℝ),
      ∫ x, g x ∂m.withDensity w = ∫ x, Real.exp (L₀ x) * g x ∂m := fun m g => by
    rw [integral_withDensity_eq_integral_toReal_smul hw (by simp [w])]
    simp [w, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hintble : ∀ (m : Measure E) (g : E → ℝ),
      Integrable g (m.withDensity w) ↔ Integrable (fun x => Real.exp (L₀ x) * g x) m :=
    fun m g => by
    rw [integrable_withDensity_iff_integrable_smul' hw (by simp [w])]
    simp [w, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hexpadd : ∀ (M : StrongDual ℝ E) (t : ℝ) (x : E),
      Real.exp (L₀ x) * Real.exp (t * M x) = Real.exp ((L₀ + t • M) x) := fun M t x => by
    rw [← Real.exp_add]; simp
  have key : μ.withDensity w = ν.withDensity w := by
    refine Measure.ext_of_charFunDual (funext fun M => ?_)
    -- a neighborhood of zero in the direction `M`
    obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, ∀ t : ℝ, |t| < ε → L₀ + t • M ∈ V := by
      have hc : Continuous fun t : ℝ => L₀ + t • M := by fun_prop
      have hmem : (fun t : ℝ => L₀ + t • M) ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
        hc.continuousAt.preimage_mem_nhds (hV.mem_nhds (by simpa using hL₀))
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hmem
      exact ⟨ε, hε, fun t ht => hsub (by simpa using ht)⟩
    have := complexMGF_I_eq_of_mgf_eq_near_zero (X := M) (Y := M) (μ := μ.withDensity w)
      (ν := ν.withDensity w) hε
      (fun t ht => (hintble μ _).2 (by simpa only [hexpadd] using hμ _ (hεV t ht)))
      (fun t ht => (hintble ν _).2 (by simpa only [hexpadd] using hν _ (hεV t ht)))
      (fun t ht => by
        rw [mgf, mgf, hint, hint]
        simpa only [hexpadd] using h _ (hεV t ht))
    simp only [complexMGF] at this
    rw [charFunDual_apply, charFunDual_apply]
    simpa only [mul_comm] using this
  have hinv : ∀ m : Measure E, (m.withDensity w).withDensity (fun x => (w x)⁻¹) = m := fun m =>
    withDensity_inv_same hw (Eventually.of_forall fun x => by simp [w, Real.exp_pos])
      (Eventually.of_forall fun x => by simp [w])
  rw [← hinv μ, key, hinv ν]

/-- A continuous function whose Laplace transform vanishes on a nonempty open set is zero. -/
private theorem eq_zero_of_integral_mul_exp_dual_eq_zero {m : Measure E}
    [m.IsOpenPosMeasure] {Φ : E → ℝ} (hΦ : Continuous Φ) {V : Set (StrongDual ℝ E)}
    (hV : IsOpen V) (hne : V.Nonempty)
    (hint : ∀ L ∈ V, Integrable (fun x => Φ x * Real.exp (L x)) m)
    (h : ∀ L ∈ V, ∫ x, Φ x * Real.exp (L x) ∂m = 0) : Φ = 0 := by
  obtain ⟨L₀, hL₀⟩ := hne
  let F : E → ℝ := fun x => Φ x * Real.exp (L₀ x)
  have hF : Continuous F := by fun_prop
  have hFi : Integrable F m := hint L₀ hL₀
  let μ := m.withDensity fun x => ENNReal.ofReal (F x)
  let ν := m.withDensity fun x => ENNReal.ofReal (-F x)
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hFi.2
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hFi.neg.2
  have hm1 : Measurable fun x => ENNReal.ofReal (F x) := hF.measurable.ennreal_ofReal
  have hm2 : Measurable fun x => ENNReal.ofReal (-F x) := hF.neg.measurable.ennreal_ofReal
  -- shifted set of functionals
  let W : Set (StrongDual ℝ E) := (fun L => L₀ + L) ⁻¹' V
  have hW : IsOpen W := hV.preimage (by fun_prop)
  have hWne : W.Nonempty := ⟨0, by simpa [W] using hL₀⟩
  have hprod : ∀ (L : StrongDual ℝ E) x, F x * Real.exp (L x) = Φ x * Real.exp ((L₀ + L) x) :=
    fun L x => by simp only [F, mul_assoc, ← Real.exp_add]; simp
  have hbase : ∀ L ∈ W, Integrable (fun x => F x * Real.exp (L x)) m := fun L hL => by
    simpa only [hprod] using hint _ hL
  have hpos : ∀ L ∈ W, Integrable (fun x => max (F x) 0 * Real.exp (L x)) m := fun L hL => by
    refine (hbase L hL).mono (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hneg : ∀ L ∈ W, Integrable (fun x => max (-F x) 0 * Real.exp (L x)) m := fun L hL => by
    refine (hbase L hL).mono (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hμν : μ = ν := by
    refine Measure.ext_of_integral_exp_dual hW hWne (fun L hL => ?_) (fun L hL => ?_)
      fun L hL => ?_
    · rw [integrable_withDensity_iff_integrable_smul' hm1 (by simp)]
      simpa [ENNReal.toReal_ofReal'] using hpos L hL
    · rw [integrable_withDensity_iff_integrable_smul' hm2 (by simp)]
      simpa [ENNReal.toReal_ofReal'] using hneg L hL
    · rw [integral_withDensity_eq_integral_toReal_smul hm1 (by simp),
        integral_withDensity_eq_integral_toReal_smul hm2 (by simp), ← sub_eq_zero,
        ← integral_sub]
      · have h0 := h _ hL
        simp only [← hprod] at h0
        rw [← h0]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [ENNReal.toReal_ofReal', smul_eq_mul]
        rcases le_total (F x) 0 with hx | hx
        · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
        · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
      · simpa [ENNReal.toReal_ofReal'] using hpos L hL
      · simpa [ENNReal.toReal_ofReal'] using hneg L hL
  have hae : (fun x => ENNReal.ofReal (F x)) =ᵐ[m] fun x => ENNReal.ofReal (-F x) :=
    (withDensity_eq_iff hm1.aemeasurable hm2.aemeasurable
      hFi.lintegral_lt_top.ne).1 hμν
  have hF0 : F =ᵐ[m] 0 := by
    filter_upwards [hae] with x hx
    rcases lt_trichotomy (F x) 0 with h1 | h1 | h1
    · rw [ENNReal.ofReal_of_nonpos h1.le, eq_comm, ENNReal.ofReal_eq_zero] at hx
      simp only [Pi.zero_apply]; linarith
    · exact h1
    · rw [ENNReal.ofReal_of_nonpos (by linarith : -F x ≤ 0), ENNReal.ofReal_eq_zero] at hx
      simp only [Pi.zero_apply]; linarith
  have hF00 : F = 0 := (Continuous.ae_eq_iff_eq m hF continuous_const).1 hF0
  ext x
  have := congrFun hF00 x
  simpa [F, Real.exp_ne_zero] using this

end Uniqueness

section Deconvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

/-- **Deconvolution.** Let `Φ` be a nonzero continuous function such that `Φ e^L` is integrable for
every functional `L` in a nonempty open set `V`. If `μ` and `ν` are finite measures with Laplace
transforms at `-L`, `L ∈ V`, that depend continuously on `L`, and `Φ` has the same integrals
against all translates of `μ` and `ν`, then `μ = ν`. -/
theorem MeasureTheory.Measure.ext_of_integral_translate_eq {m : Measure E} [SFinite m]
    [m.IsAddLeftInvariant] [m.IsOpenPosMeasure] {μ ν : Measure E} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {Φ : E → ℝ} (hΦ : Continuous Φ) (hΦ0 : Φ ≠ 0)
    {V : Set (StrongDual ℝ E)} (hV : IsOpen V) (hne : V.Nonempty)
    (hint : ∀ L ∈ V, Integrable (fun z => Φ z * Real.exp (L z)) m)
    (hμ : ∀ L ∈ V, Integrable (fun r => Real.exp (-L r)) μ)
    (hν : ∀ L ∈ V, Integrable (fun r => Real.exp (-L r)) ν)
    (hμc : ContinuousOn (fun L : StrongDual ℝ E => ∫ r, Real.exp (-L r) ∂μ) V)
    (hνc : ContinuousOn (fun L : StrongDual ℝ E => ∫ r, Real.exp (-L r) ∂ν) V)
    (h : ∀ z, ∫ r, Φ (r + z) ∂μ = ∫ r, Φ (r + z) ∂ν) : μ = ν := by
  -- the transform of the convolution is a product
  have hfac : ∀ (κ : Measure E) [IsFiniteMeasure κ], ∀ L ∈ V,
      Integrable (fun r => Real.exp (-L r)) κ →
      ∫ z, (∫ r, Φ (r + z) ∂κ) * Real.exp (L z) ∂m
        = (∫ r, Real.exp (-L r) ∂κ) * ∫ z, Φ z * Real.exp (L z) ∂m := fun κ _ L hL hκ => by
    have h1 : Integrable (fun p : E × E => Real.exp (-L p.1) * (Φ p.2 * Real.exp (L p.2)))
        (κ.prod m) := hκ.mul_prod (hint L hL)
    have h2 : MeasurePreserving (fun p : E × E => (p.1, p.1 + p.2)) (κ.prod m) (κ.prod m) :=
      measurePreserving_prod_add κ m
    have h3 : Integrable (fun p : E × E => Φ (p.1 + p.2) * Real.exp (L p.2)) (κ.prod m) := by
      refine (h2.integrable_comp_of_integrable h1).congr (Eventually.of_forall fun p => ?_)
      simp only [Function.comp, map_add]
      rw [mul_comm, mul_assoc, ← Real.exp_add]
      congr 2; ring
    calc ∫ z, (∫ r, Φ (r + z) ∂κ) * Real.exp (L z) ∂m
        = ∫ z, ∫ r, Φ (r + z) * Real.exp (L z) ∂κ ∂m := by
          simp_rw [integral_mul_const]
      _ = ∫ r, ∫ z, Φ (r + z) * Real.exp (L z) ∂m ∂κ := (integral_integral_swap h3).symm
      _ = ∫ r, Real.exp (-L r) * ∫ z, Φ z * Real.exp (L z) ∂m ∂κ := by
          refine integral_congr_ae (Eventually.of_forall fun r => ?_)
          have := integral_add_left_eq_self (μ := m)
            (fun z => Real.exp (-L r) * (Φ z * Real.exp (L z))) r
          simp only [integral_const_mul] at this
          rw [← integral_const_mul] at this
          simp only
          rw [← this]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [map_add]
          rw [mul_left_comm, ← Real.exp_add]
          congr 2; ring
      _ = _ := integral_mul_const _ _
  -- if the transforms of `μ` and `ν` differ somewhere, then the transform of `Φ` vanishes nearby
  have heq : ∀ L ∈ V, ∫ r, Real.exp (-L r) ∂μ = ∫ r, Real.exp (-L r) ∂ν := by
    by_contra! hcon
    obtain ⟨L₁, hL₁, hdiff⟩ := hcon
    let W : Set (StrongDual ℝ E) :=
      V ∩ (fun L : StrongDual ℝ E => ∫ r, Real.exp (-L r) ∂μ - ∫ r, Real.exp (-L r) ∂ν) ⁻¹' {0}ᶜ
    have hWo : IsOpen W := (hμc.sub hνc).isOpen_inter_preimage hV isOpen_compl_singleton
    have hWne : W.Nonempty := ⟨L₁, hL₁, by simpa [sub_eq_zero] using hdiff⟩
    refine hΦ0 (eq_zero_of_integral_mul_exp_dual_eq_zero (m := m) hΦ hWo hWne
      (fun L hL => hint L hL.1) fun L hL => ?_)
    have h1 := hfac μ L hL.1 (hμ L hL.1)
    have h2 := hfac ν L hL.1 (hν L hL.1)
    simp only [h] at h1
    rw [h2, eq_comm, ← sub_eq_zero, ← sub_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by simpa using hL.2)
  refine Measure.ext_of_integral_exp_dual (V := Neg.neg ⁻¹' V) (hV.preimage continuous_neg) ?_
    (fun L hL => ?_) (fun L hL => ?_) fun L hL => ?_
  · obtain ⟨L, hL⟩ := hne
    exact ⟨-L, by simpa using hL⟩
  · simpa using hμ _ hL
  · simpa using hν _ hL
  · simpa using heq _ hL

end Deconvolution
