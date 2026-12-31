/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Garbling
public import EveryPrior.ForMathlib.SumStandardBorel

/-!
# The two extreme experiments

Suppose each known state has a unique optimal payoff vector in `d`. The sets `C(i)` then form a
partition, and a signal settles the decision precisely when its posterior lies outside `U_d`.
For these signals, `P_d^+` reports `{i}` and `P_d^-` reports `C(i)`, as in eq. (5).

## Main definitions

* `Experiment.relabel P hU lab`: keep every signal of `P` whose posterior lies in `U`, and replace
  every other signal by the label `lab i` of the true state `i`.
* `upperExperiment d P`, `lowerExperiment d P`: the experiments `P_d^+` and `P_d^-`.
* `settleProb d P i`: the probability `q_i` that the signal settles the decision in state `i`.
* `DecisionProblem.cells d`: the partition `𝒞_d`.

## Main statements

* `settleProb_eq`: eq. (4) for `q_i`.
* `upperExperiment_ge`, `ge_lowerExperiment`: `P_d^+ ⪰ᴮ P ⪰ᴮ P_d^-`.
* `value_upperExperiment_sub_value_lowerExperiment`: eq. (7), the width of the interval of values.
* `value_upperExperiment_eq_value_lowerExperiment_iff`: when this width is zero.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section 3 and Theorem 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace MathEconLib.Probability
open scoped ENNReal

namespace MathEconLib.Information

variable {Ω X Y A B : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B]
  [BorelSpace B] [Nonempty B]

noncomputable instance instFintypeSet : Fintype (Set Ω) := Fintype.ofFinite _

namespace Experiment

variable (P : Experiment Ω X)

/-- The density `n b_i` of the posterior in state `i` with respect to `μ_P`. -/
noncomputable def postDensity (i : Ω) (b : FinDist Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Fintype.card Ω * b i)

/-- The probability `P_i{b ∉ U}` that the posterior is outside `U` in state `i`. -/
noncomputable def outProb (U : Set (FinDist Ω)) (i : Ω) : ℝ≥0∞ :=
  P.law i (P.posterior ⁻¹' Uᶜ)

private lemma outProb_le_one (U : Set (FinDist Ω)) (i : Ω) : P.outProb U i ≤ 1 := prob_le_one

/-- The probability of a posterior outside `U` is finite. -/
lemma outProb_ne_top (U : Set (FinDist Ω)) (i : Ω) : P.outProb U i ≠ ∞ :=
  ((P.outProb_le_one U i).trans_lt ENNReal.one_lt_top).ne

variable {U : Set (FinDist Ω)}

/-- The probability of a posterior in `U` in state `i`, as an integral over `μ_P`. -/
lemma setLIntegral_postDensity (hU : MeasurableSet U) (i : Ω) :
    ∫⁻ b in U, postDensity i b ∂P.signalDist = P.law i (P.posterior ⁻¹' U) := by
  rw [← withDensity_apply _ hU, ← Measure.map_apply P.measurable_posterior hU,
    P.law_map_posterior]
  rfl

private lemma add_outProb (hU : MeasurableSet U) (i : Ω) :
    ∫⁻ b in U, postDensity i b ∂P.signalDist + P.outProb U i = 1 := by
  rw [P.setLIntegral_postDensity hU, outProb, Set.preimage_compl,
    prob_add_prob_compl (P.measurable_posterior hU)]

/-- Keep the signals whose posterior lies in `U`, and replace the others by a label of the state. -/
noncomputable def relabel (hU : MeasurableSet U) (lab : Ω → Set Ω) :
    Experiment Ω (FinDist Ω ⊕ Set Ω) where
  law i := ((P.signalDist.restrict U).withDensity (postDensity i)).map Sum.inl
    + P.outProb U i • Measure.dirac (Sum.inr (lab i))
  isProbabilityMeasure_law i := ⟨by
    rw [_root_.add_apply, Measure.map_apply measurable_inl MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, _root_.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ]
    simpa using P.add_outProb hU i⟩

variable {P} {hU : MeasurableSet U} {lab : Ω → Set Ω}

private lemma relabel_law_apply (i : Ω) {E : Set (FinDist Ω ⊕ Set Ω)} (hE : MeasurableSet E) :
    (P.relabel hU lab).law i E = P.law i (P.posterior ⁻¹' (U ∩ Sum.inl ⁻¹' E))
      + P.outProb U i * E.indicator 1 (Sum.inr (lab i)) := by
  have hE' : MeasurableSet (Sum.inl ⁻¹' E : Set (FinDist Ω)) := measurable_inl hE
  change (((P.signalDist.restrict U).withDensity (postDensity i)).map Sum.inl
    + P.outProb U i • Measure.dirac (Sum.inr (lab i)) : Measure (FinDist Ω ⊕ Set Ω)) E = _
  rw [_root_.add_apply, Measure.map_apply measurable_inl hE, _root_.smul_apply,
    Measure.dirac_apply' _ hE, withDensity_apply _ hE', Measure.restrict_restrict hE',
    Set.inter_comm, P.setLIntegral_postDensity (hU.inter hE'), smul_eq_mul]

/-- The common dominating measure for a relabeled experiment. -/
private noncomputable def relabelBase (P : Experiment Ω X) (U : Set (FinDist Ω)) :
    Measure (FinDist Ω ⊕ Set Ω) :=
  (P.signalDist.restrict U).map Sum.inl + (Measure.count (α := Set Ω)).map Sum.inr

open Classical in
/-- The densities of a relabeled experiment. -/
private noncomputable def relabelDensity (P : Experiment Ω X) (U : Set (FinDist Ω))
    (lab : Ω → Set Ω) : FinDist Ω ⊕ Set Ω → Ω → ℝ :=
  Sum.elim (fun b i => Fintype.card Ω * b i)
    (fun c i => if lab i = c then (P.outProb U i).toReal else 0)

private lemma hasDensity_relabel :
    (P.relabel hU lab).HasDensity (P.relabelBase U) (P.relabelDensity U lab) where
  measurable i := by
    refine measurable_fun_sum ?_ (measurable_of_countable _)
    exact (FinDist.measurable_apply i).const_mul _
  nonneg x i := by
    rcases x with b | c
    · exact mul_nonneg (Nat.cast_nonneg _) (b.2.1 i)
    · simp only [relabelDensity, Sum.elim_inr]
      split_ifs <;> simp
  law_eq i := by
    classical
    have hg : Measurable fun x => ENNReal.ofReal (P.relabelDensity U lab x i) := by
      refine Measurable.ennreal_ofReal (measurable_fun_sum ?_ (measurable_of_countable _))
      exact (FinDist.measurable_apply i).const_mul _
    refine Measure.ext fun (E : Set (FinDist Ω ⊕ Set Ω)) (hE : MeasurableSet E) => ?_
    refine (relabel_law_apply i hE).trans ?_
    rw [withDensity_apply _ hE, relabelBase, Measure.restrict_add, lintegral_add_measure,
      setLIntegral_map hE hg measurable_inl, setLIntegral_map hE hg measurable_inr,
      Measure.restrict_restrict (measurable_inl hE), Set.inter_comm _ U]
    congr 1
    · exact (P.setLIntegral_postDensity (hU.inter (measurable_inl hE)) i).symm
    · rw [← lintegral_indicator (measurable_inr hE), lintegral_count, tsum_fintype,
        Finset.sum_eq_single (lab i)]
      · by_cases h : (Sum.inr (lab i) : FinDist Ω ⊕ Set Ω) ∈ E
        · simp [h, relabelDensity, ENNReal.ofReal_toReal (P.outProb_ne_top U i)]
        · simp [h]
      · intro c _ hc
        by_cases h : (Sum.inr c : FinDist Ω ⊕ Set Ω) ∈ E
        · simp [h, relabelDensity, hc.symm]
        · simp [h]
      · simp

open Classical in
/-- The value of a relabeled experiment: signals in `U` contribute as before, and each label pools
the states that carry it. -/
private theorem value_relabel (g : DecisionProblem Ω B) [g.Continuous] (π : FinDist Ω) :
    value g (P.relabel hU lab) π
      = ∫ b in U, g.maxScore (fun i => π i * (Fintype.card Ω * b i)) ∂P.signalDist
        + ∑ c : Set Ω, g.maxScore fun i =>
          if lab i = c then π i * (P.outProb U i).toReal else 0 := by
  have hD := hasDensity_relabel (P := P) (hU := hU) (lab := lab)
  have hint := integrable_maxScore g hD π
  rw [value_eq_integral g hD]
  change ∫ x, g.maxScore (fun i => π i * P.relabelDensity U lab x i) ∂(P.relabelBase U) = _
  have hm : Measurable fun x => g.maxScore fun i => π i * P.relabelDensity U lab x i := by
    refine g.continuous_maxScore.measurable.comp (measurable_pi_iff.2 fun i => ?_)
    exact (hD.measurable i).const_mul _
  change Integrable (fun x => g.maxScore fun i => π i * P.relabelDensity U lab x i)
    (P.relabelBase U) at hint
  rw [relabelBase] at hint ⊢
  rw [integral_add_measure hint.left_of_add_measure hint.right_of_add_measure,
    integral_map measurable_inl.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_inr.aemeasurable hm.aestronglyMeasurable, integral_count]
  simp only [relabelDensity, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero]

/-! ### Garblings between relabeled experiments -/

/-- If the experiments agree on `U`, then relabeling gives the same distributions. -/
lemma outProb_congr {Q : Experiment Ω Y} (hU : MeasurableSet U)
    (h : P.signalDist.restrict U = Q.signalDist.restrict U) (i : Ω) :
    P.outProb U i = Q.outProb U i := by
  have h1 := P.add_outProb hU i
  have h2 := Q.add_outProb hU i
  rw [h, ← h2] at h1
  refine (ENNReal.add_right_inj ?_).1 h1
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (h2 ▸ le_self_add)

private lemma relabel_law_congr {Q : Experiment Ω Y} (hU : MeasurableSet U) (lab : Ω → Set Ω)
    (h : P.signalDist.restrict U = Q.signalDist.restrict U) (i : Ω) :
    (P.relabel hU lab).law i = (Q.relabel hU lab).law i := by
  change ((P.signalDist.restrict U).withDensity (postDensity i)).map Sum.inl
    + P.outProb U i • Measure.dirac (Sum.inr (lab i))
    = ((Q.signalDist.restrict U).withDensity (postDensity i)).map Sum.inl
    + Q.outProb U i • Measure.dirac (Sum.inr (lab i))
  rw [h, outProb_congr hU h]

/-- If the experiments agree on `U`, then relabeling gives equally informative experiments. -/
lemma relabel_ge_of_restrict_eq {Q : Experiment Ω Y} (hU : MeasurableSet U) (lab : Ω → Set Ω)
    (h : P.signalDist.restrict U = Q.signalDist.restrict U) :
    P.relabel hU lab ⪰ᴮ Q.relabel hU lab :=
  BlackwellGE.of_map (P := P.relabel hU lab) (Q := Q.relabel hU lab) (f := id) measurable_id
    fun i => by rw [relabel_law_congr hU lab h]; exact Measure.map_id.symm

open Classical in
/-- Redraw a signal outside `U` in the reported state. -/
private noncomputable def redraw (P : Experiment Ω X) (U : Set (FinDist Ω)) (c : Set Ω) :
    Measure X :=
  have := P.nonempty_signal
  if h : ∃ i, c = {i} ∧ P.outProb U i ≠ 0 then
    ProbabilityTheory.cond (P.law h.choose) (P.posterior ⁻¹' Uᶜ)
  else Measure.dirac (Classical.arbitrary _)

private lemma redraw_singleton {i : Ω} (hi : P.outProb U i ≠ 0) :
    P.redraw U {i} = ProbabilityTheory.cond (P.law i) (P.posterior ⁻¹' Uᶜ) := by
  have h : ∃ j, ({i} : Set Ω) = {j} ∧ P.outProb U j ≠ 0 := ⟨i, rfl, hi⟩
  rw [redraw, dite_eq_left h]
  have : i = h.choose := Set.singleton_injective h.choose_spec.1
  rw [← this]

private instance (c : Set Ω) : IsProbabilityMeasure (P.redraw U c) := by
  rw [redraw]
  split_ifs with h
  · exact ProbabilityTheory.cond_isProbabilityMeasure h.choose_spec.2
  · infer_instance

/-- Reporting the state itself for signals outside `U` is at least as informative as `P`. -/
private theorem relabel_singleton_ge [StandardBorelSpace X] (P : Experiment Ω X)
    (hU : MeasurableSet U) : P.relabel hU (fun i => {i}) ⪰ᴮ P := by
  let K : Kernel (Set Ω) X := ⟨P.redraw U, measurable_of_countable _⟩
  have hK : IsMarkovKernel K := ⟨fun c => (inferInstance : IsProbabilityMeasure (P.redraw U c))⟩
  let G : Kernel (FinDist Ω ⊕ Set Ω) X := Kernel.sumElim P.condSignal K
  refine ⟨G, (inferInstance : IsMarkovKernel G), fun i => ?_⟩
  change P.law i = (((P.signalDist.restrict U).withDensity (postDensity i)).map Sum.inl
    + P.outProb U i • Measure.dirac (Sum.inr {i})).bind G
  have hpost := P.measurable_posterior
  ext E hE
  have hGm : Measurable fun x => G x E := Kernel.measurable_coe _ hE
  have hcm : Measurable fun b => P.condSignal b E := Kernel.measurable_coe _ hE
  rw [Measure.bind_apply hE (Kernel.aemeasurable _), lintegral_add_measure,
    lintegral_smul_measure, lintegral_dirac' _ hGm, lintegral_map hGm measurable_inl]
  change _ = ∫⁻ b, P.condSignal b E ∂(P.signalDist.restrict U).withDensity (postDensity i)
    + P.outProb U i * P.redraw U {i} E
  have h1 : (P.signalDist.restrict U).withDensity (postDensity i)
      = ((P.law i).map P.posterior).restrict U := by
    rw [P.law_map_posterior, restrict_withDensity hU]; rfl
  rw [h1, Measure.restrict_map hpost hU, lintegral_map hcm hpost,
    P.lintegral_law_condSignal i hU hE]
  have h2 : P.outProb U i * P.redraw U {i} E = P.law i (E ∩ P.posterior ⁻¹' Uᶜ) := by
    by_cases hi : P.outProb U i = 0
    · rw [hi, zero_mul]
      exact (measure_mono_null Set.inter_subset_right hi).symm
    · rw [redraw_singleton hi, ProbabilityTheory.cond_apply (hpost hU.compl), ← mul_assoc]
      rw [show P.law i (P.posterior ⁻¹' Uᶜ) = P.outProb U i from rfl,
        ENNReal.mul_inv_cancel hi (P.outProb_ne_top U i), one_mul, Set.inter_comm]
  rw [h2, Set.preimage_compl, ← Set.sdiff_eq]
  exact (measure_inter_add_sdiff E (hpost hU)).symm

open Classical in
/-- If every signal outside `U` determines the label, then relabeling is a garbling. -/
private theorem ge_relabel (P : Experiment Ω X) (hU : MeasurableSet U) (lab : Ω → Set Ω)
    (hlab : ∀ b ∉ U, ∀ i j, 0 < b i → 0 < b j → lab i = lab j) :
    P ⪰ᴮ P.relabel hU lab := by
  have hpost := P.measurable_posterior
  -- choose a state that the signal leaves possible
  let s : FinDist Ω → Ω := fun b => (FinDist.exists_pmf_pos b).choose
  have hs : ∀ b : FinDist Ω, 0 < b (s b) := fun b => (FinDist.exists_pmf_pos b).choose_spec
  -- the label as a measurable function of the posterior outside `U`
  let L : FinDist Ω → Set Ω := fun b => if b ∈ U then ∅ else lab (s b)
  have hL : ∀ b ∉ U, ∀ i, 0 < b i → L b = lab i := fun b hb i hi => by
    simp only [L, hb, ite_false]; exact hlab b hb _ _ (hs b) hi
  have hLm : Measurable L := by
    refine measurable_to_countable' fun c => ?_
    have : L ⁻¹' {c} = (U ∩ {b | (∅ : Set Ω) = c})
        ∪ (Uᶜ ∩ ⋃ i ∈ {i | lab i = c}, {b : FinDist Ω | 0 < b i}) := by
      ext b
      by_cases hb : b ∈ U
      · simp [L, hb]
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff, hb,
          false_and, Set.mem_compl_iff, not_false_eq_true, true_and, false_or, Set.mem_iUnion,
          Set.mem_ofPred_eq, exists_prop]
        constructor
        · intro h; exact ⟨s b, by rw [← h, hL b hb _ (hs b)], hs b⟩
        · rintro ⟨i, hi, hbi⟩; rw [hL b hb i hbi, hi]
    rw [this]
    refine (hU.inter (MeasurableSet.const _)).union (hU.compl.inter ?_)
    exact MeasurableSet.biUnion (Set.to_countable _) fun i _ =>
      measurableSet_lt measurable_const (FinDist.measurable_apply i)
  let f : X → FinDist Ω ⊕ Set Ω := fun x =>
    if P.posterior x ∈ U then Sum.inl (P.posterior x) else Sum.inr (L (P.posterior x))
  have hf : Measurable f := Measurable.ite (hpost hU) (measurable_inl.comp hpost)
    (measurable_inr.comp (hLm.comp hpost))
  refine BlackwellGE.of_map (P := P) (Q := P.relabel hU lab) (f := f) hf fun i => ?_
  refine Measure.ext fun (E : Set (FinDist Ω ⊕ Set Ω)) (hE : MeasurableSet E) => ?_
  refine (relabel_law_apply i hE).trans ?_
  rw [Measure.map_apply hf hE, ← measure_inter_add_sdiff (f ⁻¹' E) (hpost hU)]
  congr 1
  · congr 1
    ext x
    by_cases hx : P.posterior x ∈ U <;> simp [f, hx]
  · -- outside `U` the label is almost surely that of the true state
    have hpos : ∀ᵐ x ∂P.law i, 0 < P.posterior x i := by
      have hD := P.hasDensity_posterior
      rw [hD.law_eq i, ae_withDensity_iff (hD.measurable i).ennreal_ofReal]
      exact Filter.Eventually.of_forall fun x hx => by simpa using hx
    by_cases hmem : (Sum.inr (lab i) : FinDist Ω ⊕ Set Ω) ∈ E
    · simp only [hmem, Set.indicator_of_mem, Pi.one_apply, mul_one]
      refine measure_congr ?_
      filter_upwards [hpos] with x hx
      change P.posterior x ∈ Uᶜ ↔ f x ∈ E ∧ ¬ P.posterior x ∈ U
      by_cases hxU : P.posterior x ∈ U
      · simp [hxU]
      · simp [f, hxU, hL _ hxU i hx, hmem]
    · simp only [hmem, not_false_eq_true, Set.indicator_of_notMem, mul_zero]
      refine (measure_eq_zero_iff_ae_notMem.2 ?_).symm
      filter_upwards [hpos] with x hx
      rintro ⟨h1, h2⟩
      have hxU : ¬ P.posterior x ∈ U := h2
      have h1' : f x ∈ E := h1
      simp only [f, hxU, ite_false, hL _ hxU i hx] at h1'
      exact hmem h1'

end Experiment

section Endpoints

variable (d : DecisionProblem Ω A) (P : Experiment Ω X)

omit [Nonempty Ω] in
/-- The set `U_d` is measurable. -/
lemma DecisionProblem.measurableSet_undecidedBeliefs : MeasurableSet d.undecidedBeliefs :=
  d.isOpen_undecidedBeliefs.measurableSet

/-- The probability `q_i` of a posterior outside `U_d` in state `i` (eq. (4)). Under
`UniqueOptimal` this is exactly the probability that the signal settles the decision.
With ties, pairwise common optima need not give a common optimum for the whole support. -/
noncomputable def settleProb (i : Ω) : ℝ := (P.outProb d.undecidedBeliefs i).toReal

/-- `P_d^+`: replace every posterior outside `U_d` by a report of the state. -/
noncomputable def upperExperiment : Experiment Ω (FinDist Ω ⊕ Set Ω) :=
  P.relabel d.measurableSet_undecidedBeliefs fun i => {i}

/-- `P_d^-`: replace every posterior outside `U_d` by the cell of the state. -/
noncomputable def lowerExperiment : Experiment Ω (FinDist Ω ⊕ Set Ω) :=
  P.relabel d.measurableSet_undecidedBeliefs d.cell

variable {d P}

/-- The probability `q_i` is nonnegative. -/
lemma settleProb_nonneg (i : Ω) : 0 ≤ settleProb d P i := ENNReal.toReal_nonneg

/-- Eq. (4): `q_i = 1 - n ∫_{U_d} b_i μ_P(db)`. -/
theorem settleProb_eq (i : Ω) :
    settleProb d P i = 1 - Fintype.card Ω * ∫ b in d.undecidedBeliefs, b i ∂P.signalDist := by
  have h := congrArg ENNReal.toReal (P.add_outProb d.measurableSet_undecidedBeliefs i)
  have hle : ∫⁻ b in d.undecidedBeliefs, Experiment.postDensity i b ∂P.signalDist ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (P.add_outProb d.measurableSet_undecidedBeliefs i ▸ le_self_add)
  rw [ENNReal.toReal_add hle (P.outProb_ne_top _ i), ENNReal.toReal_one] at h
  have h2 : (∫⁻ b in d.undecidedBeliefs, Experiment.postDensity i b ∂P.signalDist).toReal
      = Fintype.card Ω * ∫ b in d.undecidedBeliefs, b i ∂P.signalDist := by
    rw [← integral_const_mul, integral_eq_lintegral_of_nonneg_ae]
    · rfl
    · exact Filter.Eventually.of_forall fun b => mul_nonneg (Nat.cast_nonneg _) (b.2.1 i)
    · exact ((FinDist.measurable_apply i).const_mul _).aestronglyMeasurable
  rw [settleProb]; linarith

/-- `P_d^+ ⪰ᴮ P`: the upper endpoint is at least as informative as the experiment. -/
theorem upperExperiment_ge [StandardBorelSpace X] : upperExperiment d P ⪰ᴮ P :=
  P.relabel_singleton_ge d.measurableSet_undecidedBeliefs

variable [TopologicalSpace A] [CompactSpace A] [Nonempty A] [d.Continuous]

omit [Nonempty Ω] in
/-- A signal outside `U_d` only leaves possible states in the same cell. -/
private lemma cell_eq_of_notMem_undecidedBeliefs (hd : d.UniqueOptimal) {b : FinDist Ω}
    (hb : b ∉ d.undecidedBeliefs) {i j : Ω} (hi : 0 < b i) (hj : 0 < b j) :
    d.cell i = d.cell j := by
  rw [hd.cell_eq_iff]
  by_contra h
  exact hb ⟨i, j, hi, hj, h⟩

/-- `P ⪰ᴮ P_d^-`: the lower endpoint pools signals of the experiment. -/
theorem ge_lowerExperiment (hd : d.UniqueOptimal) : P ⪰ᴮ lowerExperiment d P :=
  P.ge_relabel d.measurableSet_undecidedBeliefs d.cell fun _ hb _ _ hi hj =>
    cell_eq_of_notMem_undecidedBeliefs hd hb hi hj

open Classical in
/-- The distinct sets `d.cell i`. With attainment and `UniqueOptimal` they form the partition
`𝒞_d`. -/
noncomputable def DecisionProblem.cells (d : DecisionProblem Ω A) : Finset (Set Ω) :=
  Finset.univ.image d.cell

open Classical in
/-- Eq. (7): the width of the interval of values in `g` is the gain from learning the state after
a report of the cell. The minimum over actions is `ℓ_g` at the weights `ρ_i q_i`, `i ∈ C`. -/
theorem value_upperExperiment_sub_value_lowerExperiment (hd : d.UniqueOptimal)
    (g : DecisionProblem Ω B) [g.Continuous] (ρ : FinDist Ω) :
    value g (upperExperiment d P) ρ - value g (lowerExperiment d P) ρ
      = ∑ C ∈ d.cells, g.loss fun i => if i ∈ C then ρ i * settleProb d P i else 0 := by
  rw [upperExperiment, lowerExperiment, Experiment.value_relabel, Experiment.value_relabel,
    add_sub_add_left_eq_sub]
  set y : Ω → ℝ := fun i => ρ i * settleProb d P i with hy
  have hy0 : ∀ i, 0 ≤ y i := fun i => mul_nonneg (ρ.2.1 i) (settleProb_nonneg i)
  have h0 : g.maxScore 0 = 0 := by simpa using g.maxScore_smul le_rfl 0
  -- reports of the state
  have hup : ∑ c : Set Ω, g.maxScore (fun i => if ({i} : Set Ω) = c then y i else 0)
      = ∑ i, y i * g.bestPayoff i := by
    have hinj : Function.Injective fun i : Ω => ({i} : Set Ω) := Set.singleton_injective
    have hz : ∀ c ∈ (Finset.univ : Finset (Set Ω)),
        c ∉ Finset.univ.image (fun i : Ω => ({i} : Set Ω)) →
          g.maxScore (fun i => if ({i} : Set Ω) = c then y i else 0) = 0 := fun c _ hc => by
      have : (fun i => if ({i} : Set Ω) = c then y i else 0) = 0 := by
        ext i
        have : ({i} : Set Ω) ≠ c := fun h => hc (Finset.mem_image.2 ⟨i, Finset.mem_univ i, h⟩)
        simp [this]
      rw [this, h0]
    rw [← Finset.sum_subset (Finset.subset_univ _) hz, Finset.sum_image fun i _ j _ h => hinj h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (fun j => if ({j} : Set Ω) = {i} then y j else 0) = y i • Pi.single i 1 := by
      ext j
      by_cases hij : j = i <;> simp [hij]
    rw [h1, g.maxScore_smul (hy0 i)]
    congr 1
    simp [DecisionProblem.maxScore, DecisionProblem.bestPayoff, DecisionProblem.score,
      Pi.single_apply]
  -- reports of the cell
  have hlow : ∑ c : Set Ω, g.maxScore (fun i => if d.cell i = c then y i else 0)
      = ∑ C ∈ d.cells, g.maxScore fun i => if i ∈ C then y i else 0 := by
    have hz : ∀ c ∈ (Finset.univ : Finset (Set Ω)), c ∉ d.cells
        → g.maxScore (fun i => if d.cell i = c then y i else 0) = 0 := fun c _ hc => by
      have : (fun i => if d.cell i = c then y i else 0) = 0 := by
        ext i
        have : d.cell i ≠ c := fun h => hc (Finset.mem_image.2 ⟨i, Finset.mem_univ i, h⟩)
        simp [this]
      rw [this, h0]
    rw [← Finset.sum_subset (Finset.subset_univ _) hz]
    refine Finset.sum_congr rfl fun C hC => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hC
    congr 1
    ext i
    have : d.cell i = d.cell j ↔ i ∈ d.cell j := by
      rw [eq_comm, hd.cell_eq_iff]; rfl
    simp [this]
  have hsum : ∑ i, y i * g.bestPayoff i
      = ∑ C ∈ d.cells, ∑ i, (if i ∈ C then y i else 0) * g.bestPayoff i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (d.cell i)]
    · simp [show i ∈ d.cell i from d.sameCell_self i]
    · intro C hC hne
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hC
      have : i ∉ d.cell j := fun h => hne ((hd.cell_eq_iff.2 h))
      simp [this]
    · intro h
      exact absurd (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩) h
  rw [show (∑ c : Set Ω, g.maxScore fun i => if ({i} : Set Ω) = c
      then ρ i * (P.outProb d.undecidedBeliefs i).toReal else 0) = _ from hup,
    show (∑ c : Set Ω, g.maxScore fun i => if d.cell i = c
      then ρ i * (P.outProb d.undecidedBeliefs i).toReal else 0) = _ from hlow, hsum,
    ← Finset.sum_sub_distrib]
  rfl

/-- The sentence after eq. (7): the width of the interval is zero if and only if, for each cell,
some action in `g` is optimal in every state `i` of the cell with `ρ_i q_i > 0`. -/
theorem value_upperExperiment_eq_value_lowerExperiment_iff (hd : d.UniqueOptimal)
    (g : DecisionProblem Ω B) [g.Continuous] (ρ : FinDist Ω) :
    value g (upperExperiment d P) ρ = value g (lowerExperiment d P) ρ ↔
      ∀ i, ∃ a, ∀ j ∈ d.cell i, 0 < ρ j * settleProb d P j → a ∈ g.optimalIn j := by
  classical
  have hnn : ∀ (C : Set Ω) i, 0 ≤ if i ∈ C then ρ i * settleProb d P i else 0 := fun C i => by
    split_ifs
    exacts [mul_nonneg (ρ.2.1 i) (settleProb_nonneg i), le_rfl]
  rw [← sub_eq_zero, value_upperExperiment_sub_value_lowerExperiment hd,
    Finset.sum_eq_zero_iff_of_nonneg fun C _ => g.loss_nonneg (hnn C)]
  constructor
  · intro h i
    obtain ⟨a, ha⟩ := g.exists_common_of_loss_eq_zero (hnn _)
      (h (d.cell i) (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩))
    exact ⟨a, fun j hj hpos => ha j (by rw [ite_eq_left hj]; exact hpos)⟩
  · intro h C hC
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨a, ha⟩ := h i
    refine g.loss_eq_zero_of_common (a := a) (hnn _) fun j hj => ?_
    by_cases hjC : j ∈ d.cell i
    · exact ha j hjC (by rwa [ite_eq_left hjC] at hj)
    · rw [ite_eq_right hjC] at hj; exact absurd hj (lt_irrefl _)

/-- The endpoints have the same value in `d` itself. -/
theorem value_upperExperiment_eq_value_lowerExperiment [MetrizableSpace A] [MeasurableSpace A]
    [BorelSpace A] (hd : d.UniqueOptimal) (π : FinDist Ω) :
    value d (upperExperiment d P) π = value d (lowerExperiment d P) π := by
  refine (value_upperExperiment_eq_value_lowerExperiment_iff hd d π).2 fun i => ?_
  obtain ⟨a, ha⟩ := d.optimalIn_nonempty i
  exact ⟨a, fun _ hj _ => (hd.sameCell_iff ha).1 hj⟩

end Endpoints

end MathEconLib.Information
