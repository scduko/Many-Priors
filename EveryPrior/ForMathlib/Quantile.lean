/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The quantile coupling

Let `m` and `m'` be probability measures on `ℝ`.

## Main definitions

* `ProbabilityTheory.lexCdf m s u`: the distribution function with atoms split,
  `m (-∞, s) + u * m {s}` for `u ∈ [0, 1]`.
* `ProbabilityTheory.quantile m t`: the smallest `s` with `t ≤ m (-∞, s]`, for `t ∈ (0, 1)`. It is
  zero for other `t`.

## Main statements

* `ProbabilityTheory.map_quantile_lexCdf`: if `s` has the distribution `m` and `u` is an independent
  uniform draw, then `quantile m' (lexCdf m s u)` has the distribution `m'`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory unitInterval

namespace ProbabilityTheory

variable (m : Measure ℝ) [IsProbabilityMeasure m]

/-- The distribution function of `m`, randomized at atoms. -/
noncomputable def lexCdf (s : ℝ) (u : I) : ℝ := m.real (Iio s) + u * m.real {s}

private lemma measureReal_Iio_add (s : ℝ) : m.real (Iio s) + m.real {s} = m.real (Iic s) := by
  rw [← measureReal_union (by simp) (measurableSet_singleton s), Iio_union_right]

private lemma lexCdf_le (s : ℝ) (u : I) : lexCdf m s u ≤ m.real (Iic s) := by
  rw [← measureReal_Iio_add, lexCdf]
  have := mul_le_of_le_one_left (measureReal_nonneg (μ := m) (s := {s})) u.2.2
  linarith

omit [IsProbabilityMeasure m] in
private lemma le_lexCdf (s : ℝ) (u : I) : m.real (Iio s) ≤ lexCdf m s u :=
  le_add_of_nonneg_right (mul_nonneg u.2.1 measureReal_nonneg)

private lemma lexCdf_le_one (s : ℝ) (u : I) : lexCdf m s u ≤ 1 :=
  (lexCdf_le m s u).trans measureReal_le_one

/-- The distribution function with atoms split is jointly measurable. -/
lemma measurable_lexCdf : Measurable fun z : ℝ × I => lexCdf m z.1 z.2 := by
  have h1 : Measurable fun s => m.real (Iio s) :=
    Monotone.measurable fun s t hst => measureReal_mono (Iio_subset_Iio hst)
  have h2 : Measurable fun s => m.real (Iic s) :=
    Monotone.measurable fun s t hst => measureReal_mono (Iic_subset_Iic.2 hst)
  have h3 : Measurable fun s => m.real {s} := by
    have : (fun s => m.real {s}) = fun s => m.real (Iic s) - m.real (Iio s) :=
      funext fun s => by rw [← measureReal_Iio_add]; ring
    rw [this]; exact h2.sub h1
  exact (h1.comp measurable_fst).add
    ((measurable_subtype_coe.comp measurable_snd).mul (h3.comp measurable_fst))

/-- Every level strictly between zero and one is reached at some point, possibly by a jump. -/
private lemma exists_level {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ s, t ≤ m.real (Iic s) ∧ ∀ s' < s, m.real (Iic s') < t := by
  have hne : {s | t ≤ cdf m s}.Nonempty :=
    ((tendsto_cdf_atTop m).eventually (lt_mem_nhds h1)).exists.imp fun s hs => le_of_lt hs
  have hbdd : BddBelow {s | t ≤ cdf m s} := by
    obtain ⟨s, hs⟩ := ((tendsto_cdf_atBot m).eventually (gt_mem_nhds h0)).exists
    exact ⟨s, fun s' hs' => le_of_not_gt fun h =>
      (lt_of_le_of_lt (hs'.trans (monotone_cdf m h.le)) hs).false⟩
  refine ⟨sInf {s | t ≤ cdf m s}, ?_, fun s' hs' => ?_⟩
  · rw [← ProbabilityTheory.cdf_eq_real]
    have h2 : Tendsto (cdf m) (𝓝[>] sInf {s | t ≤ cdf m s})
        (𝓝 (cdf m (sInf {s | t ≤ cdf m s}))) :=
      ((cdf m).right_continuous _).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    refine ge_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨s', hs', hlt⟩ := exists_lt_of_csInf_lt hne hs
    exact hs'.trans (monotone_cdf m hlt.le)
  · rw [← ProbabilityTheory.cdf_eq_real]
    exact not_le.1 fun h => (csInf_le hbdd h).not_gt hs'

/-- `lexCdf m s u` is uniformly distributed, for levels strictly between zero and one. -/
private lemma prod_lexCdf_lt {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (m.prod (volume : Measure I)) {z | lexCdf m z.1 z.2 < t} = ENNReal.ofReal t := by
  obtain ⟨s, hs, hs'⟩ := exists_level m h0 h1
  have hs2 : m.real (Iio s) ≤ t := by
    obtain ⟨v, hv, hvs, hvt⟩ := exists_seq_strictMono_tendsto s
    have h2 : Tendsto (fun n => m.real (Iic (v n))) atTop (𝓝 (m.real (Iio s))) := by
      have h3 : ⋃ n, Iic (v n) = Iio s := iUnion_Iic_eq_Iio_of_lt_of_tendsto hvs hvt
      rw [← h3]
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (tendsto_measure_iUnion_atTop fun a b hab => Iic_subset_Iic.2 (hv.monotone hab))
    exact le_of_tendsto' h2 fun n => (hs' _ (hvs n)).le
  have hset : {z : ℝ × I | lexCdf m z.1 z.2 < t}
      = Iio s ×ˢ univ ∪ {s} ×ˢ {u : I | (u : ℝ) * m.real {s} < t - m.real (Iio s)} := by
    ext ⟨s', u⟩
    simp only [mem_ofPred_eq, mem_union, mem_prod, mem_Iio, mem_univ, and_true, mem_singleton_iff]
    constructor
    · intro h
      rcases lt_trichotomy s' s with h2 | rfl | h2
      · exact .inl h2
      · exact .inr ⟨rfl, by rw [lexCdf] at h; linarith⟩
      · refine absurd h (not_lt.2 (hs.trans ((measureReal_mono ?_).trans (le_lexCdf m s' u))))
        exact fun r hr => lt_of_le_of_lt hr h2
    · rintro (h | ⟨rfl, h⟩)
      · exact (lexCdf_le m s' u).trans_lt (hs' s' h)
      · rw [lexCdf]; linarith
  have hmeas : MeasurableSet {u : I | (u : ℝ) * m.real {s} < t - m.real (Iio s)} :=
    measurableSet_lt (measurable_subtype_coe.mul_const _) measurable_const
  rw [hset, measure_union _ ((measurableSet_singleton s).prod hmeas), Measure.prod_prod,
    Measure.prod_prod, measure_univ, mul_one]
  swap
  · rw [Set.disjoint_left]
    rintro ⟨s', u⟩ h ⟨h2, -⟩
    simp [show s' = s from h2] at h
  have key : m.real {s} * (volume : Measure I).real
      {u : I | (u : ℝ) * m.real {s} < t - m.real (Iio s)} = t - m.real (Iio s) := by
    have h2 := measureReal_Iio_add m s
    rcases (measureReal_nonneg (μ := m) (s := {s})).eq_or_lt with h3 | h3
    · rw [← h3] at h2 ⊢; linarith
    · have h4 : (t - m.real (Iio s)) / m.real {s} ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) h3.le, (div_le_one h3).2 (by linarith)⟩
      have h5 : {u : I | (u : ℝ) * m.real {s} < t - m.real (Iio s)}
          = Iio (⟨_, h4⟩ : I) := by
        ext u
        exact (lt_div_iff₀ h3).symm
      have h6 : (volume : Measure I).real (Iio (⟨_, h4⟩ : I))
          = (t - m.real (Iio s)) / m.real {s} := by
        rw [measureReal_def, unitInterval.volume_Iio, ENNReal.toReal_ofReal h4.1]
      rw [h5, h6]
      field_simp
  rw [← ofReal_measureReal, ← ofReal_measureReal, ← ofReal_measureReal,
    ← ENNReal.ofReal_mul measureReal_nonneg, key, ← ENNReal.ofReal_add measureReal_nonneg
      (by linarith)]
  congr 1; ring

/-- Almost surely, `lexCdf m s u` is strictly between zero and one. -/
lemma ae_lexCdf_mem : ∀ᵐ z ∂m.prod (volume : Measure I), lexCdf m z.1 z.2 ∈ Ioo (0 : ℝ) 1 := by
  have h0 : ∀ᵐ z ∂m.prod (volume : Measure I), 0 < lexCdf m z.1 z.2 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    have h1 : (0 : ℝ) < min (ε : ℝ) (1 / 2) := lt_min (by exact_mod_cast hε) (by norm_num)
    have h2 := prod_lexCdf_lt m h1 ((min_le_right _ _).trans_lt (by norm_num))
    refine (measure_mono fun z hz => ?_).trans (h2.trans_le ?_)
    · exact lt_of_le_of_lt (not_lt.1 hz) h1
    · rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have h1 : ∀ᵐ z ∂m.prod (volume : Measure I), lexCdf m z.1 z.2 < 1 := by
    have hm : MeasurableSet {z : ℝ × I | lexCdf m z.1 z.2 < 1} :=
      measurableSet_lt (measurable_lexCdf m) measurable_const
    refine (prob_compl_eq_zero_iff hm).2 (le_antisymm prob_le_one ?_)
    have h2 : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[<] 1) (𝓝 1) := by
      have := (ENNReal.continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      rwa [ENNReal.ofReal_one] at this
    refine le_of_tendsto h2 ?_
    have h3 : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    filter_upwards [self_mem_nhdsWithin, h3] with t ht ht0
    rw [← prod_lexCdf_lt m ht0 ht]
    exact measure_mono fun z hz => lt_trans hz ht
  filter_upwards [h0, h1] with z h h' using ⟨h, h'⟩

private lemma prod_lexCdf_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (m.prod (volume : Measure I)) {z | lexCdf m z.1 z.2 ≤ t} = ENNReal.ofReal t := by
  rcases h1.eq_or_lt with rfl | h1
  · have : {z : ℝ × I | lexCdf m z.1 z.2 ≤ 1} = univ :=
      eq_univ_of_forall fun z => lexCdf_le_one m _ _
    rw [this, measure_univ, ENNReal.ofReal_one]
  refine le_antisymm ?_ ?_
  · have h2 : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] t) (𝓝 (ENNReal.ofReal t)) :=
      (ENNReal.continuous_ofReal.tendsto t).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h2 ?_
    have h3 : ∀ᶠ t' : ℝ in 𝓝[>] t, t' < 1 := nhdsWithin_le_nhds (gt_mem_nhds h1)
    filter_upwards [self_mem_nhdsWithin, h3] with t' ht ht1
    rw [← prod_lexCdf_lt m (h0.trans_lt ht) ht1]
    exact measure_mono fun z hz => lt_of_le_of_lt hz ht
  · rcases h0.eq_or_lt with rfl | h0
    · simp
    · rw [← prod_lexCdf_lt m h0 h1]
      exact measure_mono fun z (hz : lexCdf m z.1 z.2 < t) => (le_of_lt hz : lexCdf m z.1 z.2 ≤ t)

/-- The quantile function of `m`, set to zero outside `(0, 1)`. -/
noncomputable def quantile (t : ℝ) : ℝ :=
  open Classical in if t ∈ Ioo (0 : ℝ) 1 then sInf {s | t ≤ m.real (Iic s)} else 0

/-- The quantile function inverts the distribution function. -/
lemma quantile_le_iff {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    quantile m t ≤ s ↔ t ≤ m.real (Iic s) := by
  obtain ⟨r, hr, hr'⟩ := exists_level m ht.1 ht.2
  have h1 : {s | t ≤ m.real (Iic s)} = Ici r := by
    ext s
    refine ⟨fun h => le_of_not_gt fun h2 => (hr' s h2).not_ge h, fun h => ?_⟩
    exact hr.trans (measureReal_mono (Iic_subset_Iic.2 h))
  have h2 : quantile m t = r := by rw [quantile, ite_eq_left ht, h1, csInf_Ici]
  rw [h2]
  exact (Set.ext_iff.1 h1 s).symm

/-- The quantile function is measurable. -/
lemma measurable_quantile : Measurable (quantile m) := by
  refine measurable_of_Iic fun s => ?_
  have h1 : quantile m ⁻¹' Iic s
      = Ioo 0 1 ∩ Iic (m.real (Iic s)) ∪ (Ioo 0 1)ᶜ ∩ {_t | (0 : ℝ) ≤ s} := by
    ext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, ht, true_and, mem_compl_iff,
        not_true, false_and, or_false]
      exact quantile_le_iff m ht s
    · have : quantile m t = 0 := by rw [quantile, ite_eq_right ht]
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, ht, false_and, mem_compl_iff,
        not_false_iff, true_and, false_or, this, mem_ofPred_eq]
  rw [h1]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

/-- **Quantile coupling.** If `s` has the distribution `m` and `u` is an independent uniform draw,
then `quantile m' (lexCdf m s u)` has the distribution `m'`. -/
theorem map_quantile_lexCdf (m' : Measure ℝ) [IsProbabilityMeasure m'] :
    (m.prod (volume : Measure I)).map (fun z => quantile m' (lexCdf m z.1 z.2)) = m' := by
  have hm : Measurable fun z : ℝ × I => quantile m' (lexCdf m z.1 z.2) :=
    (measurable_quantile m').comp (measurable_lexCdf m)
  refine Measure.ext_of_Iic _ _ fun s => ?_
  rw [Measure.map_apply hm measurableSet_Iic, ← ofReal_measureReal (μ := m'),
    ← prod_lexCdf_le m (measureReal_nonneg (μ := m') (s := Iic s)) measureReal_le_one]
  refine measure_congr ?_
  filter_upwards [ae_lexCdf_mem m] with z hz
  exact quantile_le_iff m' hz s

end ProbabilityTheory
