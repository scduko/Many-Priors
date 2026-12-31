/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.EqualValues.Basic
public import EveryPrior.Experiment.Constructions

/-!
# Value in other decision problems

## Main statements

* `forall_between_blackwellEquiv_iff`: the last claim of **Theorem 1**, on when all experiments
  between `P_d^-` and `P_d^+` are equivalent.
* `signalDist_eq_iff_blackwellEquiv`: `μ_P = μ_Q` if and only if `P ∼ᴮ Q`.
* `SameValue.blackwellEquiv`: if each known state has a unique optimal payoff vector and
  these vectors are distinct across states, equal values imply equivalence.
* `SameValue.transfer`: under `d.UniqueOptimal`, equal values in `d` imply equal values in `g`
  if each cell of `d` has an action in `g` that is optimal throughout that cell.
* `setOf_value_eq_Icc`: eq. (6), the experiments with the same value as `P` in `d` have values in
  `g` that fill an interval, with the endpoints attained by `P_d^-` and `P_d^+`.
* `sameValue_transfer_iff`, `sameValue_transfer_iff_refines`: **Corollary 1**.
* `sameValue_sum_iff`: **Remark 1**, on finite lists of decision problems.
* `isLeast_cost_lowerExperiment_of_standardBorel`: **Example 1**, the least costly experiment.
  `isLeast_cost_lowerExperiment` covers costs defined on all measurable signal spaces.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section 2 (`signalDist_eq_iff_blackwellEquiv`), Theorem 1 and Section 3.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace MathEconLib.Probability
open scoped ENNReal unitInterval

namespace MathEconLib.Information

universe u

variable {Ω : Type u} {X Y Z A B : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A]
  [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B] [MeasurableSpace B]
  [BorelSpace B] [Nonempty B]
  {d : DecisionProblem Ω A} [d.Continuous] {g : DecisionProblem Ω B} [g.Continuous]
  {P : Experiment Ω X} {Q : Experiment Ω Y}

/-! ### When the interval is a point -/

omit [StandardBorelSpace X] in
/-- Processing the labels is a garbling of a relabeled experiment. -/
private lemma Experiment.relabel_ge_of_map {P : Experiment Ω X} {U : Set (FinDist Ω)}
    (hU : MeasurableSet U)
    {lab lab' : Ω → Set Ω} (f : Set Ω → Set Ω) (h : ∀ i, P.outProb U i ≠ 0 → f (lab i) = lab' i) :
    P.relabel hU lab ⪰ᴮ P.relabel hU lab' := by
  have hf : Measurable f := measurable_of_countable _
  have hm : Measurable (Sum.map (id : FinDist Ω → FinDist Ω) f) := measurable_id.sumMap hf
  refine BlackwellGE.of_map (P := P.relabel hU lab) (Q := P.relabel hU lab') hm fun i => ?_
  have key : ((P.signalDist.restrict U).withDensity (postDensity i)).map Sum.inl
      + P.outProb U i • Measure.dirac (Sum.inr (lab' i))
      = (((P.signalDist.restrict U).withDensity (postDensity i)).map Sum.inl
      + P.outProb U i • Measure.dirac (Sum.inr (lab i))).map (Sum.map id f) := by
    rw [Measure.map_add _ _ hm, Measure.map_map hm measurable_inl, Measure.map_smul,
      Measure.map_dirac' hm]
    swap
    · exact hm.aemeasurable
    congr 1
    by_cases h0 : P.outProb U i = 0
    · simp [h0]
    · rw [Sum.map_inr, h i h0]
  exact key

open Classical in
/-- Read the state off a report of the cell, if only one state in the cell is possible. -/
private noncomputable def unpool (d : DecisionProblem Ω A) (P : Experiment Ω X) (C : Set Ω) :
    Set Ω :=
  if h : ∃ i, d.cell i = C ∧ 0 < settleProb d P i then {h.choose} else C

omit [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [StandardBorelSpace X] in
private lemma lowerExperiment_ge_upperExperiment (hd : d.UniqueOptimal)
    (h : ∀ i j, d.SameCell i j → 0 < settleProb d P i → 0 < settleProb d P j → i = j) :
    lowerExperiment d P ⪰ᴮ upperExperiment d P := by
  refine Experiment.relabel_ge_of_map d.measurableSet_undecidedBeliefs (unpool d P) fun i h0 => ?_
  have hi : 0 < settleProb d P i := ENNReal.toReal_pos h0 (P.outProb_ne_top _ i)
  have hex : ∃ j, d.cell j = d.cell i ∧ 0 < settleProb d P j := ⟨i, rfl, hi⟩
  rw [unpool, dite_eq_left hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  rw [h _ _ (hd.cell_eq_iff.1 h1) h2 hi]

omit [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] in
/-- **Theorem 1, last part.** Under `d.UniqueOptimal`, all experiments between `P_d^-` and `P_d^+`
are equivalent if and only if each cell contains at most one state in which the signal of `P`
settles the decision with positive probability. -/
theorem forall_between_blackwellEquiv_iff (hd : d.UniqueOptimal) (P : Experiment Ω X) :
    (∀ (Y Z : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
      [StandardBorelSpace Z] (Q : Experiment Ω Y) (R : Experiment Ω Z),
      upperExperiment d P ⪰ᴮ Q → Q ⪰ᴮ lowerExperiment d P →
      upperExperiment d P ⪰ᴮ R → R ⪰ᴮ lowerExperiment d P → Q ∼ᴮ R) ↔
      ∀ i j, d.SameCell i j → 0 < settleProb d P i → 0 < settleProb d P j → i = j := by
  classical
  constructor
  · intro h i j hij hi hj
    have hUL : upperExperiment d P ⪰ᴮ lowerExperiment d P :=
      upperExperiment_ge.trans (ge_lowerExperiment hd)
    have heq := h _ _ _ _ (.refl (upperExperiment d P)) hUL hUL (.refl (lowerExperiment d P))
    let ρ : FinDist Ω := FinDist.uniform
    let : TopologicalSpace Ω := ⊥
    have : DiscreteTopology Ω := ⟨rfl⟩
    let : MeasurableSpace Ω := ⊤
    obtain ⟨a, ha⟩ := (value_upperExperiment_eq_value_lowerExperiment_iff (P := P) hd
      (DecisionProblem.guess Ω) ρ).1 (heq.value_eq _ _) i
    have key : ∀ k ∈ d.cell i, 0 < settleProb d P k → a = k := fun k hk hpos => by
      simpa only [DecisionProblem.optimalIn_guess, Set.mem_singleton_iff] using
        ha k hk (mul_pos (fullSupport_uniform k) hpos)
    exact (key i (d.sameCell_self i) hi).symm.trans (key j hij hj)
  · intro h Y Z _ _ _ _ Q R hQ1 hQ2 hR1 hR2
    have := lowerExperiment_ge_upperExperiment hd h
    exact ⟨hQ2.trans (this.trans hR1), hR2.trans (this.trans hQ1)⟩

/-- Under `d.UniqueOptimal`, equal values imply equivalence if each cell contains at most one
state in which the signal of `P` settles the decision with positive probability. -/
theorem SameValue.blackwellEquiv_of_settleProb (hd : d.UniqueOptimal)
    (hP : ∀ i j, d.SameCell i j → 0 < settleProb d P i → 0 < settleProb d P j → i = j)
    (h : P ∼[d] Q) : P ∼ᴮ Q := by
  have h' := between_of_restrict_eq hd (h.restrict_eq hd)
  have h1 := lowerExperiment_ge_upperExperiment hd hP
  exact ⟨(ge_lowerExperiment hd).trans (h1.trans h'.1), h'.2.trans (h1.trans upperExperiment_ge)⟩

/-- If each known state has a unique optimal payoff vector and these vectors are distinct across
states, equal values imply equivalence. -/
theorem SameValue.blackwellEquiv (hd : d.UniqueOptimal) (hinj : ∀ i j, d.SameCell i j → i = j)
    (h : P ∼[d] Q) : P ∼ᴮ Q :=
  h.blackwellEquiv_of_settleProb hd fun i j hij _ _ => hinj i j hij

/-! ### The posterior distribution is a complete invariant -/

omit [StandardBorelSpace X] in
open Classical in
/-- If the beliefs outside `U` are the vertices of the simplex, then `U` has probability
`n μ_P{e_i}` of not occurring in state `i`. -/
private lemma Experiment.outProb_eq_card_mul_signalDist {U : Set (FinDist Ω)} (hU : MeasurableSet U)
    (hvert : ∀ b ∉ U, ∀ i, 0 < b i → b = FinDist.pure i)
    (hpure : ∀ i, (FinDist.pure i : FinDist Ω) ∉ U) (R : Experiment Ω X) (i : Ω) :
    R.outProb U i = Fintype.card Ω * R.signalDist {FinDist.pure i} := by
  have h1 := R.setLIntegral_postDensity hU.compl i
  refine Eq.trans h1.symm ?_
  have h2 : ∀ b ∈ Uᶜ, Experiment.postDensity i b
      = ({FinDist.pure i} : Set (FinDist Ω)).indicator (fun _ => (Fintype.card Ω : ℝ≥0∞)) b := by
    intro b hb
    obtain ⟨j, hj⟩ := b.exists_pmf_pos
    obtain rfl := hvert b hb j hj
    by_cases hij : j = i
    · subst hij; simp [Experiment.postDensity]
    · have hne : (FinDist.pure j : FinDist Ω) ≠ FinDist.pure i := fun h => by
        have := congrArg (fun b : FinDist Ω => b i) h
        simp [hij] at this
      simp [Experiment.postDensity, hij, hne]
  rw [setLIntegral_congr_fun hU.compl h2, lintegral_indicator (measurableSet_singleton _),
    Measure.restrict_restrict (measurableSet_singleton _), Set.inter_eq_self_of_subset_left
      (Set.singleton_subset_iff.2 (hpure i)), lintegral_const, Measure.restrict_apply .univ,
    Set.univ_inter]

omit [StandardBorelSpace X] [StandardBorelSpace Y] in
/-- Equivalent experiments have the same distribution of the posterior. -/
theorem BlackwellEquiv.signalDist_eq (h : P ∼ᴮ Q) : P.signalDist = Q.signalDist := by
  classical
  let : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  let : MeasurableSpace Ω := ⊤
  set d := DecisionProblem.guess Ω
  have hd : d.UniqueOptimal := DecisionProblem.uniqueOptimal_guess
  have hU := SameValue.restrict_eq (d := d) hd fun π _ => h.value_eq d π
  have hms := d.measurableSet_undecidedBeliefs
  -- outside `U_d` a belief is the vertex of its only possible state
  have hvert : ∀ b : FinDist Ω, b ∉ d.undecidedBeliefs → ∀ i, 0 < b i → b = FinDist.pure i := by
    intro b hb i hi
    refine FinDist.eq_pure_of_pmf_eq_one ?_
    have h0 : ∀ j, j ≠ i → b j = 0 := fun j hj => by
      by_contra hne
      exact hb ⟨i, j, hi, lt_of_le_of_ne (b.2.1 j) (Ne.symm hne),
        fun h => hj (DecisionProblem.sameCell_guess.1 h).symm⟩
    have h1 : ∑ j, b j = 1 := b.2.2
    rwa [Finset.sum_eq_single i (fun j _ hj => h0 j hj) (by simp)] at h1
  have hpure : ∀ i, (FinDist.pure i : FinDist Ω) ∉ d.undecidedBeliefs := by
    rintro i ⟨j, k, hj, hk, hjk⟩
    simp only [FinDist.pure_apply] at hj hk
    split_ifs at hj hk with h1 h2
    · exact hjk (h1 ▸ h2 ▸ d.sameCell_self i)
    all_goals simp_all
  have hset : d.undecidedBeliefsᶜ = ⋃ i, {(FinDist.pure i : FinDist Ω)} := by
    ext b
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · intro hb
      obtain ⟨i, hi⟩ := b.exists_pmf_pos
      exact ⟨i, hvert b hb i hi⟩
    · rintro ⟨i, rfl⟩; exact hpure i
  have hn : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := by simp
  have hUc : P.signalDist.restrict d.undecidedBeliefsᶜ
      = Q.signalDist.restrict d.undecidedBeliefsᶜ := by
    rw [hset, Measure.restrict_iUnion_congr]
    intro i
    have h1 := Experiment.outProb_congr hms hU i
    rw [Experiment.outProb_eq_card_mul_signalDist hms hvert hpure,
      Experiment.outProb_eq_card_mul_signalDist hms hvert hpure,
      ENNReal.mul_right_inj hn (by simp)] at h1
    rw [Measure.restrict_singleton, Measure.restrict_singleton, h1]
  rw [← Measure.restrict_add_restrict_compl (μ := P.signalDist) hms, hU, hUc,
    Measure.restrict_add_restrict_compl hms]

/-- `μ_P` is a complete invariant for equivalence of experiments. -/
theorem signalDist_eq_iff_blackwellEquiv : P.signalDist = Q.signalDist ↔ P ∼ᴮ Q :=
  ⟨blackwellEquiv_of_signalDist_eq, BlackwellEquiv.signalDist_eq⟩

/-! ### Eq. (6) and Corollary 1 -/

/-- Eq. (6): the values in `g` of the experiments with the same value as `P` in `d` form the
interval between the values of `P_d^-` and `P_d^+`. -/
theorem setOf_value_eq_Icc (hd : d.UniqueOptimal) (g : DecisionProblem Ω B) [g.Continuous]
    (P : Experiment Ω X) (ρ : FinDist Ω) :
    {v | ∃ (Y : Type u) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Experiment Ω Y),
        Q ∼[d] P ∧ v = value g Q ρ}
      = Set.Icc (value g (lowerExperiment d P) ρ) (value g (upperExperiment d P) ρ) := by
  ext v
  constructor
  · rintro ⟨Y, _, _, Q, hQ, rfl⟩
    have h := between_of_restrict_eq hd (hQ.restrict_eq hd).symm
    exact ⟨h.2.value_le g ρ, h.1.value_le g ρ⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨s, t, hs0, ht0, hst, ht⟩ : v ∈ segment ℝ (value g (lowerExperiment d P) ρ)
        (value g (upperExperiment d P) ρ) := by
      rw [segment_eq_Icc (h1.trans h2)]; exact ⟨h1, h2⟩
    simp only [smul_eq_mul] at ht
    refine ⟨_, _, inferInstance, .mix ⟨t, ht0, by linarith⟩ (upperExperiment d P)
      (lowerExperiment d P),
      fun π _ => ?_, ?_⟩
    · have h3 := value_eq_of_mem_interval hd (upperExperiment_ge (P := P).trans (.refl P))
        (ge_lowerExperiment hd) π
      have h4 := value_eq_of_between hd (upperExperiment_ge (P := P)) (ge_lowerExperiment hd) π
      rw [Experiment.value_mix, value_upperExperiment_eq_value_lowerExperiment hd, h4]
      ring
    · rw [eq_sub_of_add_eq hst] at ht
      rw [Experiment.value_mix, ← ht]
      ring

omit [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] in
private lemma settleProb_revealing [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (d : DecisionProblem Ω A) [d.Continuous] (i : Ω) :
    settleProb d (Experiment.revealing Ω) i = 1 := by
  classical
  have h : (FinDist.pure i : FinDist Ω) ∉ d.undecidedBeliefs := by
    rintro ⟨k, l, hk, hl, hkl⟩
    simp only [FinDist.pure_apply] at hk hl
    split_ifs at hk hl with h1 h2
    · exact hkl (h1 ▸ h2 ▸ d.sameCell_self i)
    all_goals simp_all
  have h1 : i ∈ (Experiment.revealing Ω).posterior ⁻¹' d.undecidedBeliefsᶜ := by
    rwa [Set.mem_preimage, Experiment.posterior_revealing]
  change (Measure.dirac i _).toReal = 1
  rw [Measure.dirac_apply_of_mem h1, ENNReal.toReal_one]

/-- Under `d.UniqueOptimal`, equal values carry over to `g` if each cell of `d` has an action in
`g` that is optimal throughout that cell. This is the "if" part of Corollary 1. -/
theorem SameValue.transfer (hPQ : P ∼[d] Q) (hd : d.UniqueOptimal) (g : DecisionProblem Ω B)
    [g.Continuous] (h : ∀ i, ∃ a, ∀ j ∈ d.cell i, a ∈ g.optimalIn j) : P ∼[g] Q := by
  intro π _
  obtain ⟨h₁, h₂⟩ := between_of_restrict_eq hd (hPQ.restrict_eq hd)
  have heq := (value_upperExperiment_eq_value_lowerExperiment_iff (P := P) hd g π).2 fun i => by
    obtain ⟨a, ha⟩ := h i
    exact ⟨a, fun j hj _ => ha j hj⟩
  exact le_antisymm
    (((upperExperiment_ge (d := d) (P := P)).value_le g π).trans (heq.le.trans (h₂.value_le g π)))
    ((h₁.value_le g π).trans (heq.le.trans ((ge_lowerExperiment hd).value_le g π)))

/-- **Corollary 1 (Equal values in another problem).** Equal values in `d` at every prior imply
equal values in `g` at every prior, for all experiments, if and only if for every cell of `𝒞_d`
some action in `g` is optimal in every state of the cell. -/
theorem sameValue_transfer_iff (hd : d.UniqueOptimal) (g : DecisionProblem Ω B) [g.Continuous] :
    (∀ (X Y : Type u) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y), P ∼[d] Q → P ∼[g] Q) ↔
      ∀ i, ∃ a, ∀ j ∈ d.cell i, a ∈ g.optimalIn j := by
  classical
  constructor
  · intro h i
    let : MeasurableSpace Ω := ⊤
    let ρ : FinDist Ω := FinDist.uniform
    have hsame : upperExperiment d (Experiment.revealing Ω) ∼[d]
        lowerExperiment d (Experiment.revealing Ω) := fun π _ =>
      value_upperExperiment_eq_value_lowerExperiment hd π
    obtain ⟨a, ha⟩ := (value_upperExperiment_eq_value_lowerExperiment_iff
      (P := Experiment.revealing Ω) hd g ρ).1 (h _ _ _ _ hsame ρ fullSupport_uniform) i
    refine ⟨a, fun k hk => ha k hk ?_⟩
    rw [settleProb_revealing d, mul_one]
    exact fullSupport_uniform k
  · exact fun h X Y _ _ _ _ P Q hPQ => hPQ.transfer hd g h

/-- Equal values carry over from `d` to `g` if `𝒞_d` refines `𝒞_g`. -/
theorem SameValue.transfer_of_refines (hPQ : P ∼[d] Q) (hd : d.UniqueOptimal)
    (hg : g.UniqueOptimal) (h : ∀ i j, d.SameCell i j → g.SameCell i j) : P ∼[g] Q :=
  hPQ.transfer hd g fun i => by
    obtain ⟨a, ha⟩ := g.optimalIn_nonempty i
    exact ⟨a, fun j hj => (hg.sameCell_iff ha).1 (h i j hj)⟩

/-- **Corollary 1**, last part: if `g` has a unique optimal action for each known state too, then
the condition is that `𝒞_d` refines `𝒞_g`. -/
theorem sameValue_transfer_iff_refines (hd : d.UniqueOptimal) (hg : g.UniqueOptimal) :
    (∀ (X Y : Type u) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y), P ∼[d] Q → P ∼[g] Q) ↔
      ∀ i j, d.SameCell i j → g.SameCell i j := by
  rw [sameValue_transfer_iff hd]
  constructor
  · intro h i j hij
    obtain ⟨a, ha⟩ := h i
    exact ⟨a, ha i (d.sameCell_self i), ha j hij⟩
  · intro h i
    obtain ⟨a, ha⟩ := g.optimalIn_nonempty i
    exact ⟨a, fun j hj => (hg.sameCell_iff ha).1 (h i j hj)⟩

/-! ### Remark 1: finitely many decision problems -/

section Several

variable {K : Type*} [Fintype K] {A : K → Type*} [∀ k, TopologicalSpace (A k)]
  [∀ k, CompactSpace (A k)] [∀ k, MetrizableSpace (A k)] [∀ k, MeasurableSpace (A k)]
  [∀ k, BorelSpace (A k)] [∀ k, Nonempty (A k)] {ds : ∀ k, DecisionProblem Ω (A k)}
  [∀ k, (ds k).Continuous]

/-- **Remark 1.** Equal values in every problem on a finite list are the same as equal values in
the combined problem. -/
theorem sameValue_sum_iff (hd : ∀ k, (ds k).UniqueOptimal) (P : Experiment Ω X)
    (Q : Experiment Ω Y) :
    P ∼[DecisionProblem.sum ds] Q ↔ ∀ k, P ∼[ds k] Q := by
  constructor
  · exact fun h k => h.transfer_of_refines (DecisionProblem.uniqueOptimal_sum ds hd) (hd k)
      fun i j hij => (DecisionProblem.sameCell_sum ds).1 hij k
  · intro h π hπ
    rw [DecisionProblem.value_sum, DecisionProblem.value_sum]
    exact Finset.sum_congr rfl fun k _ => h k π hπ

end Several

/-! ### Costs of information (Example 1) -/

/-- **Example 1.** Buyers face `d` and differ in their priors, and their willingness to pay is the
value of the experiment minus a term that does not depend on it. If the cost of an experiment is
weakly increasing in the Blackwell order, then `P_d^-` is a least-cost way to preserve willingness
to pay at every prior. -/
theorem isLeast_cost_lowerExperiment_of_standardBorel (hd : d.UniqueOptimal)
    {cost : ∀ {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y],
      Experiment Ω Y → ℝ}
    (hcost : ∀ (Y Z : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
      [StandardBorelSpace Z] (Q : Experiment Ω Y) (R : Experiment Ω Z), Q ⪰ᴮ R → cost R ≤ cost Q)
    (P : Experiment Ω X) :
    IsLeast {c | ∃ (Y : Type u) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
      (Q : Experiment Ω Y), Q ∼[d] P ∧ c = cost Q} (cost (lowerExperiment d P)) := by
  constructor
  · exact ⟨_, _, inferInstance, _, fun π _ => le_antisymm ((ge_lowerExperiment hd).value_le d π)
      ((upperExperiment_ge.value_le d π).trans_eq
        (value_upperExperiment_eq_value_lowerExperiment hd π)), rfl⟩
  · rintro _ ⟨Y, _, _, Q, hQ, rfl⟩
    exact hcost _ _ _ _ (between_of_restrict_eq hd (hQ.restrict_eq hd).symm).2

/-- The same conclusion when costs are defined on all measurable signal spaces. -/
theorem isLeast_cost_lowerExperiment (hd : d.UniqueOptimal)
    {cost : ∀ {Y : Type u} [MeasurableSpace Y], Experiment Ω Y → ℝ}
    (hcost : ∀ (Y Z : Type u) [MeasurableSpace Y] [MeasurableSpace Z] (Q : Experiment Ω Y)
      (R : Experiment Ω Z), Q ⪰ᴮ R → cost R ≤ cost Q) (P : Experiment Ω X) :
    IsLeast {c | ∃ (Y : Type u) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
      (Q : Experiment Ω Y), Q ∼[d] P ∧ c = cost Q} (cost (lowerExperiment d P)) := by
  exact isLeast_cost_lowerExperiment_of_standardBorel hd
    (cost := fun {_} _ _ Q => cost Q) (fun Y Z _ _ _ _ => hcost Y Z) P

end MathEconLib.Information
