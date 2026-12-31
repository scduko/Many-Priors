/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.EqualValues.Recover

/-!
# From likelihood ratios to beliefs

The induction at the end of Appendix A. Beliefs are split into strata according to their support.

## Main definitions

* `beliefSupport b`: the states with positive probability under `b`.

## Main statements

* `restrict_eq_of_jointKernel`: if, for every `S` in a family of sets of states that is closed under
  supersets, two finite measures on beliefs cannot be told apart by some joint kernel on `S`, then
  the measures agree on the beliefs whose support is in the family.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Appendix A, proof of Theorem 1.
-/

@[expose] public section

open MeasureTheory Filter Topology MathEconLib.Probability
open scoped ENNReal

namespace MathEconLib.Information

variable {Ω : Type*} [Fintype Ω]

/-- States that a belief leaves possible. -/
noncomputable abbrev beliefSupport (b : FinDist Ω) : Finset Ω := b.support

/-- The support consists of the states with positive probability. -/
lemma mem_beliefSupport {b : FinDist Ω} {i : Ω} : i ∈ beliefSupport b ↔ 0 < b i := by
  simp [beliefSupport, FinDist.support]

/-- The beliefs with support `S`. -/
private def stratum (S : Finset Ω) : Set (FinDist Ω) := {b | beliefSupport b = S}

private lemma measurableSet_stratum (S : Finset Ω) : MeasurableSet (stratum S) := by
  have : stratum S = ⋂ i, {b : FinDist Ω | 0 < b i ↔ i ∈ S} := by
    ext b; simp [stratum, Finset.ext_iff, mem_beliefSupport]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  have h := measurableSet_lt (measurable_const (a := (0 : ℝ))) (FinDist.measurable_apply (Ω := Ω) i)
  by_cases hi : i ∈ S
  · simpa [hi] using h
  · simp only [hi, iff_false]
    exact h.compl

variable [DecidableEq Ω] {S : Finset Ω} {k : Ω}

omit [DecidableEq Ω] in
private lemma positiveOn_sdiff_stratum :
    positiveOn S \ stratum S = ⋃ T ∈ {T : Finset Ω | S ⊂ T}, stratum T := by
  ext b
  simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨beliefSupport b, Finset.ssubset_iff_subset_ne.2
      ⟨fun i hi => mem_beliefSupport.2 (h1 i hi), fun h => h2 h.symm⟩, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨fun i hi => mem_beliefSupport.1 (hT.1 hi), fun h => hT.ne (Eq.symm h)⟩

omit [DecidableEq Ω] in
private lemma stratum_subset_positiveOn : stratum S ⊆ positiveOn S := fun b hb i hi => by
  rw [← mem_beliefSupport]; rw [show beliefSupport b = S from hb]; exact hi

omit [Fintype Ω] in
private lemma expWeight_ref (z : OtherStates S k → ℝ) : expWeight S k z k = 1 := by simp [expWeight]

private lemma sum_expWeight_pos (z : OtherStates S k → ℝ) : 0 < ∑ i, expWeight S k z i :=
  Finset.sum_pos' (fun i _ => expWeight_nonneg z i) ⟨k, Finset.mem_univ k, by simp [expWeight_ref]⟩

/-- The belief on `S` with given log likelihood ratios. -/
private noncomputable def ofLogRatio (S : Finset Ω) (k : Ω) (z : OtherStates S k → ℝ) : FinDist Ω :=
  ⟨fun i => expWeight S k z i / ∑ j, expWeight S k z j,
    fun i => div_nonneg (expWeight_nonneg z i) (sum_expWeight_pos z).le, by
      rw [← Finset.sum_div, div_self (sum_expWeight_pos z).ne']⟩

private lemma measurable_ofLogRatio : Measurable (ofLogRatio S k) := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun i => ?_)
  have h : ∀ i, Measurable fun z => expWeight S k z i := fun i =>
    ((continuous_apply i).comp continuous_expWeight).measurable
  exact (h i).div (Finset.measurable_fun_sum _ fun j _ => h j)

private lemma ofLogRatio_logRatio (hk : k ∈ S) {b : FinDist Ω} (hb : b ∈ stratum S) :
    ofLogRatio S k (logRatio S k b) = b := by
  have hpos := stratum_subset_positiveOn hb
  have hbk := hpos k hk
  have h1 : ∀ i, expWeight S k (logRatio S k b) i = b i / b k := by
    intro i
    by_cases hi : i ∈ S
    · have h := congrFun (expWeight_mul_belief (k := k) hk hpos 0) i
      have h0 : expWeight S k 0 i = 1 := by
        rw [expWeight_of_mem _ hi]; simp [extendByZero]
      simp only [h0, one_mul, add_zero, Pi.smul_apply, smul_eq_mul] at h
      rw [h]; field_simp
    · have hik : i ≠ k := fun h => hi (h ▸ hk)
      have hbi : b i = 0 := by
        refine le_antisymm (not_lt.1 fun h => hi ?_) (b.nonneg i)
        rw [← show beliefSupport b = S from hb]; exact mem_beliefSupport.2 h
      simp [expWeight, hi, hik, hbi]
  refine Subtype.ext (funext fun i => ?_)
  change expWeight S k (logRatio S k b) i / ∑ j, expWeight S k (logRatio S k b) j = b i
  simp only [h1]
  rw [← Finset.sum_div, show ∑ i, b i = 1 from b.sum_one]
  field_simp

private lemma ratioLaw_add (μ ν : Measure (FinDist Ω)) :
    ratioLaw S k (μ + ν) = ratioLaw S k μ + ratioLaw S k ν := by
  rw [ratioLaw, Measure.restrict_add, withDensity_add_measure,
    Measure.map_add _ _ measurable_logRatio]
  rfl

private lemma ratioLaw_eq_add (μ : Measure (FinDist Ω)) :
    ratioLaw S k μ = ratioLaw S k (μ.restrict (positiveOn S \ stratum S))
      + ratioLaw S k (μ.restrict (stratum S)) := by
  rw [← ratioLaw_add, add_comm]
  nth_rewrite 1 [← Set.inter_eq_self_of_subset_right (stratum_subset_positiveOn (S := S))]
  rw [Measure.restrict_inter_add_sdiff _ (measurableSet_stratum S), ratioLaw, ratioLaw,
    Measure.restrict_restrict (measurableSet_positiveOn S), Set.inter_self]

/-- On a stratum the likelihood ratios pin down the belief. -/
private lemma restrict_stratum_eq (hk : k ∈ S) {μ ν : Measure (FinDist Ω)}
    (h : ratioLaw S k (μ.restrict (stratum S)) = ratioLaw S k (ν.restrict (stratum S))) :
    μ.restrict (stratum S) = ν.restrict (stratum S) := by
  have key : ∀ κ : Measure (FinDist Ω),
      ((ratioLaw S k (κ.restrict (stratum S))).map (ofLogRatio S k)).withDensity
        (fun b => (ENNReal.ofReal (b k))⁻¹) = κ.restrict (stratum S) := fun κ => by
    have hm := (FinDist.measurable_apply (Ω := Ω) k).ennreal_ofReal
    have hae : ∀ᵐ b ∂κ.restrict (stratum S), b ∈ stratum S :=
      ae_restrict_mem (measurableSet_stratum S)
    rw [ratioLaw, Measure.restrict_restrict (measurableSet_positiveOn S),
      Set.inter_eq_self_of_subset_right stratum_subset_positiveOn,
      Measure.map_map measurable_ofLogRatio measurable_logRatio]
    have hid : ofLogRatio S k ∘ logRatio S k
        =ᵐ[(κ.restrict (stratum S)).withDensity fun b => ENNReal.ofReal (b k)] id :=
      (withDensity_absolutelyContinuous _ _).ae_le
        (hae.mono fun b hb => ofLogRatio_logRatio hk hb)
    rw [Measure.map_congr hid, Measure.map_id]
    exact withDensity_inv_same hm
      (hae.mono fun b hb => (ENNReal.ofReal_pos.2 (stratum_subset_positiveOn hb k hk)).ne')
      (Eventually.of_forall fun b => ENNReal.ofReal_ne_top)
  rw [← key μ, ← key ν, h]

omit [DecidableEq Ω] in
/-- **Completion of the proof of Theorem 1.** Let `𝒮` be a family of nonempty sets of states that is
closed under supersets. If for every `S ∈ 𝒮` two finite measures give some joint kernel on `S` the
same integrals, then they agree on the beliefs whose support is in `𝒮`. -/
theorem restrict_eq_of_jointKernel {𝒮 : Set (Finset Ω)} (hup : ∀ S ∈ 𝒮, ∀ T, S ⊆ T → T ∈ 𝒮)
    (hne : ∀ S ∈ 𝒮, S.Nonempty) {μ ν : Measure (FinDist Ω)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ S ∈ 𝒮, ∃ (F : (Ω → ℝ) → ℝ) (β : ℝ), IsJointKernel F S β ∧ β ≤ 1 ∧
      1 - 1 / (S.card : ℝ) < β ∧ (∃ y, (∀ i, 0 ≤ y i) ∧ F y ≠ 0) ∧
      ∀ y : Ω → ℝ, (∀ i, 0 ≤ y i) →
        ∫ b, F (fun i => y i * b i) ∂μ = ∫ b, F (fun i => y i * b i) ∂ν) :
    μ.restrict {b | beliefSupport b ∈ 𝒮} = ν.restrict {b | beliefSupport b ∈ 𝒮} := by
  classical
  have key : ∀ S : Finset Ω, S ∈ 𝒮 → μ.restrict (stratum S) = ν.restrict (stratum S) := by
    intro S
    induction S using WellFoundedGT.induction with
    | ind S ih =>
    intro hS
    obtain ⟨k, hk⟩ := hne S hS
    obtain ⟨F, β, hF, hβ, hβS, h0, heq⟩ := h S hS
    have h1 := recover_ratioLaw hF hβ hβS hk h0 heq
    have h2 : μ.restrict (positiveOn S \ stratum S) = ν.restrict (positiveOn S \ stratum S) := by
      rw [positiveOn_sdiff_stratum, Measure.restrict_biUnion_congr (Set.to_countable _)]
      exact fun T hT => ih T hT (hup S hS T hT.1)
    rw [ratioLaw_eq_add μ, ratioLaw_eq_add ν, h2, Measure.add_right_inj] at h1
    exact restrict_stratum_eq hk h1
  have hU : {b : FinDist Ω | beliefSupport b ∈ 𝒮} = ⋃ S ∈ 𝒮, stratum S := by
    ext b; simp [stratum]
  rw [hU, Measure.restrict_biUnion_congr (Set.to_countable 𝒮)]
  exact key

end MathEconLib.Information
