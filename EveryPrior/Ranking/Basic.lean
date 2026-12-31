/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Finite
public import EveryPrior.Ranking.Given
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Rankings at every prior

Parts (ii) and (iii) of Theorem 2. Part (i) is `rankGE_imp_binary_iff` in
`EveryPrior.Ranking.Binary`. The uniform bound on the advantage of `P` in the paragraph on strict
rankings after Theorem 2 is in `EveryPrior.Ranking.Strict`.

## Main statements

* `exists_rankGE_not_blackwellGE`: **Theorem 2(ii)**.
* `blackwellGE_of_binary`: **Theorem 2(iii) for `m ≤ 2`**.
* `exists_better_not_blackwellGE`: **Theorem 2(iii) for `m ≥ 3`**.
* `blackwellGE_of_forall_card_le_ncard`: the number of actions in (iii) is sharp.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Theorem 2.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Matrix MathEconLib.Probability
open scoped ENNReal

namespace MathEconLib.Information

open DecisionProblem (ofLoss exists_loss_ofLoss_eq)

universe u v

variable {Ω : Type u} {X Y : Type*} [Fintype Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-! ### Theorem 2(iii) -/

section PartIII

variable [Nonempty Ω] {P : Experiment Ω X} {Q : Experiment Ω Y}

/-- The number of actions in Theorem 2(iii) is sharp: if `Q` is finite and has `m` distinct vectors
`b`, then the ranking in all problems with at most `m` actions implies Blackwell's. -/
theorem blackwellGE_of_forall_card_le_ncard [StandardBorelSpace X] [Finite Y]
    [MeasurableSingletonClass Y] (h : ∀ d : CompactDecisionProblem.{u, u} Ω,
      ENat.card d.Action ≤ Q.beliefs.ncard → P ⪰[d.problem] Q) : P ⪰ᴮ Q := by
  refine blackwellGE_of_forall_card_le Q.finite_beliefs.toFinset ?_ fun d hd => h d ?_
  · rw [Set.Finite.coe_toFinset]; exact Q.signalDist_compl_beliefs
  · rwa [Set.ncard_eq_toFinset_card _ Q.finite_beliefs]

/-- **Theorem 2(iii), `m ≤ 2`.** If the finite experiment `Q` has at most two distinct vectors `b`,
then the ranking in all binary decisions implies Blackwell's. -/
theorem blackwellGE_of_binary [StandardBorelSpace X] [Finite Y] [MeasurableSingletonClass Y]
    (hm : Q.beliefs.ncard ≤ 2)
    (h : ∀ d : CompactDecisionProblem.{u, u} Ω, ENat.card d.Action ≤ 2 → P ⪰[d.problem] Q) :
    P ⪰ᴮ Q :=
  blackwellGE_of_forall_card_le_ncard fun d hd => h d (hd.trans (by exact_mod_cast hm))

omit [Nonempty Ω] in
/-- Division of all forms by a positive number. -/
private lemma MinOfForms.div {κ : Type*} {L : PosWeights Ω → ℝ} {lam : κ → Ω → ℝ}
    {p : κ → PosWeights Ω} (h : MinOfForms L lam p) {N : ℝ} (hN : 0 < N) :
    MinOfForms (fun y => L y / N) (fun k i => lam k i / N) p := by
  have hdot : ∀ k (y : Ω → ℝ), (fun i => lam k i / N) ⬝ᵥ y = lam k ⬝ᵥ y / N := fun k y => by
    simp only [dotProduct, Finset.sum_div, div_mul_eq_mul_div]
  refine ⟨fun k i => div_nonneg (h.nonneg k i) hN.le, fun i => ?_, fun y k => ?_, fun y => ?_,
    fun k j hjk => ?_⟩
  · obtain ⟨k, hk⟩ := h.exists_zero i
    exact ⟨k, by rw [hk, zero_div]⟩
  · rw [hdot]; exact div_le_div_of_nonneg_right (h.le y k) hN.le
  · obtain ⟨k, hk⟩ := h.exists_eq y
    exact ⟨k, by rw [hdot, hk]⟩
  · rw [hdot, hdot]; exact div_lt_div_of_pos_right (h.lt k j hjk) hN

omit [Nonempty Ω] in
private lemma Rigid.div {κ : Type*} {lam : κ → Ω → ℝ} (h : Rigid lam) {N : ℝ} (hN : 0 < N) :
    Rigid fun k i => lam k i / N := by
  have hdot : ∀ k (y : Ω → ℝ), (fun i => lam k i / N) ⬝ᵥ y = lam k ⬝ᵥ y / N := fun k y => by
    simp only [dotProduct, Finset.sum_div, div_mul_eq_mul_div]
  have hsub : ∀ j k, ((fun i => lam j i / N) - fun i => lam k i / N) = N⁻¹ • (lam j - lam k) :=
    fun j k => by ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  intro u hu
  obtain ⟨γ, hγ⟩ := h u fun j k q hjk he hl => by
    obtain ⟨γ, hγ⟩ := hu j k q hjk (by rw [hdot, hdot, he]) fun l h1 h2 => by
      rw [hdot, hdot]; exact div_lt_div_of_pos_right (hl l h1 h2) hN
    exact ⟨γ * N⁻¹, by rw [hγ, hsub, smul_smul]⟩
  refine ⟨γ * N, fun j k => ?_⟩
  rw [hsub, smul_smul, mul_assoc, mul_inv_cancel₀ hN.ne', mul_one, hγ]

/-- The experiment in Theorem 2(iii) admits a strict reversal at the uniform prior in a problem
with exactly as many actions as there are distinct posterior vectors. -/
theorem exists_better_uniform_reversal (hn : 3 ≤ Fintype.card Ω)
    {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (h𝒟 : 𝒟.Finite) (Q : Experiment Ω Y) [Finite Y]
    [MeasurableSingletonClass Y] (hQ : ∀ x i, Q.law i {x} ≠ 0) (hm : 3 ≤ Q.beliefs.ncard) :
    ∃ (n : ℕ) (P : Experiment Ω (Fin n)), (∀ d ∈ 𝒟, P ⪰[d.problem] Q) ∧
      (∀ g : CompactDecisionProblem.{u, v} Ω, ENat.card g.Action < Q.beliefs.ncard →
        P ⪰[g.problem] Q) ∧
      ∃ g : CompactDecisionProblem.{u, u} Ω, ENat.card g.Action = Q.beliefs.ncard ∧
        value g.problem P FinDist.uniform < value g.problem Q FinDist.uniform := by
  classical
  set B := Q.finite_beliefs.toFinset with hB
  have hBcard : Q.beliefs.ncard = B.card := Set.ncard_eq_toFinset_card _ Q.finite_beliefs
  rw [hBcard] at hm ⊢
  have hBmem : ∀ β, β ∈ B ↔ β ∈ Q.beliefs := fun β => Set.Finite.mem_toFinset _
  have hBint : ∀ β ∈ B, FullSupport β := fun β hβ =>
    Q.fullSupport_of_mem_beliefs hQ ((hBmem β).1 hβ)
  -- the vector with the largest norm is an extreme point of the convex hull
  obtain ⟨bm, hbm, hmax⟩ := B.exists_max_image (fun β => (β : Ω → ℝ) ⬝ᵥ β)
    (Finset.card_pos.1 (by omega))
  let κ : Type _ := {β // β ∈ B.erase bm}
  have hκ : Fintype.card κ + 1 = B.card := by
    rw [Fintype.card_coe, Finset.card_erase_add_one hbm]
  let b : Option κ → FinDist Ω := fun k => k.elim bm Subtype.val
  have hbB : ∀ k, b k ∈ B := fun k => by
    rcases k with _ | k
    exacts [hbm, Finset.mem_of_mem_erase k.2]
  have hinj : Function.Injective b := by
    rintro (_ | j) (_ | k) h
    · rfl
    · exact absurd (Eq.symm h) (Finset.ne_of_mem_erase k.2)
    · exact absurd h (Finset.ne_of_mem_erase j.2)
    · exact congrArg some (Subtype.ext h)
  have himage : Finset.univ.image b = B := by
    ext β
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact hbB k
    · intro hβ
      by_cases h : β = bm
      · exact ⟨none, h.symm⟩
      · exact ⟨some ⟨β, Finset.mem_erase.2 ⟨h, hβ⟩⟩, rfl⟩
  let b' : Option κ → PosWeights Ω := fun k => ⟨(b k : Ω → ℝ), hBint _ (hbB k)⟩
  obtain ⟨lam, h0, hz, hlt, hrig, hdep, hne⟩ := exists_target (κ := κ) (b := b') hn (by omega)
    (fun j k h => hinj (Subtype.ext (congrArg (fun y : PosWeights Ω => y.1) h))) (fun k =>
    (b k).2.2) (fun k => hmax _ (hbB (some k))) h𝒟
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  -- normalize the target
  have h1 : 0 < (ofLoss lam).loss fun _ => 1 := by
    obtain ⟨k, hk⟩ := exists_loss_ofLoss_eq h0 hz fun _ => 1
    rw [hk]
    have hle : 0 ≤ lam k ⬝ᵥ fun _ => 1 := Finset.sum_nonneg fun i _ => by
      simpa using h0 k i
    refine hle.lt_of_ne fun h => ?_
    have h2 : lam k = 0 := by
      ext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by simpa using h0 k i).1 h.symm i
        (Finset.mem_univ i)
      simpa using this
    obtain ⟨j, hj⟩ := exists_ne k
    have h3 := hlt j k hj.symm
    rw [h2, zero_dotProduct] at h3
    exact absurd h3 (not_lt.2 (Finset.sum_nonneg fun i _ =>
      mul_nonneg (h0 j i) ((b' j).2 i).le))
  set N := (ofLoss lam).loss fun _ => 1 with hN
  have hmin := (minOfForms_ofLoss h0 hz (p := b') hlt).div h1
  have hext := hmin.mem_extremePoints (div_self h1.ne') (hrig.div h1)
  have hnot := notMem_closure_convexHull h𝒟 hmin hext (r := B.card - 1)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_option]; omega)
    (fun i => by
      obtain ⟨k, hk⟩ := hdep i
      exact hmin.dep (k := k) (div_pos hk h1))
    (fun d hd => by
      rintro ⟨s, hs⟩
      refine hne d hd ⟨⟨fun i => N * s.1 i, fun i => mul_pos h1 (s.2 i)⟩, fun y => ?_⟩
      have h2 : (fun i => N * s.1 i * y.1 i) = N • fun i => s.1 i * y.1 i := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [h2, d.problem.loss_smul h1.le, ← hs]
      field_simp)
  let : TopologicalSpace (Option κ) := ⊥
  have : DiscreteTopology (Option κ) := ⟨rfl⟩
  let : MeasurableSpace (Option κ) := ⊤
  have : DiscreteMeasurableSpace (Option κ) := ⟨fun _ => trivial⟩
  obtain ⟨n, P, hP2, hP3⟩ := exists_better_of_notMem_closure (Q := Q) (b := b)
    (wt := fun k => (Q.signalDist {b k}).toReal)
    (fun k => ENNReal.toReal_pos ((hBmem _).1 (hbB k)) (measure_ne_top _ _))
    (fun f _ => by
      rw [Q.integral_signalDist_eq_sum f, ← hB]
      exact (Finset.sum_congr himage.symm fun _ _ => rfl).trans (Finset.sum_image hinj.injOn))
    (fun k i => (b' k).2 i) h0 hz hlt h1 hnot
  refine ⟨n, P, fun d hd => hP2 d (.inl hd), fun g hg => hP2 g (.inr ?_),
    (ofLoss lam).toCompact, ?_, hP3⟩
  · obtain ⟨h2, h3⟩ := ENat.card_lt_coe_iff.1 hg
    exact ENat.card_le_coe_iff.2 ⟨h2, by omega⟩
  · change ENat.card (Option κ) = B.card
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_option, hκ]

/-- **Theorem 2(iii), `m ≥ 3`.** Let there be three or more states and let `𝒟` be finite. Let `Q` be
a finite experiment with `m ≥ 3` distinct vectors `b` in which each signal is possible in every
state. There is a finite experiment `P` that is at least as valuable as `Q` in every problem in `𝒟`
and in every problem with fewer than `m` actions, yet `P ⪰ᴮ Q` fails. -/
theorem exists_better_not_blackwellGE (hn : 3 ≤ Fintype.card Ω)
    {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (h𝒟 : 𝒟.Finite) (Q : Experiment Ω Y) [Finite Y]
    [MeasurableSingletonClass Y] (hQ : ∀ x i, Q.law i {x} ≠ 0) (hm : 3 ≤ Q.beliefs.ncard) :
    ∃ (n : ℕ) (P : Experiment Ω (Fin n)), (∀ d ∈ 𝒟, P ⪰[d.problem] Q) ∧
      (∀ g : CompactDecisionProblem.{u, v} Ω, ENat.card g.Action < Q.beliefs.ncard →
        P ⪰[g.problem] Q) ∧ ¬ P ⪰ᴮ Q := by
  obtain ⟨n, P, hD, hsmall, g, -, hlt⟩ := exists_better_uniform_reversal hn h𝒟 Q hQ hm
  exact ⟨n, P, hD, hsmall, fun h => hlt.not_ge (h.value_le g.problem FinDist.uniform)⟩

end PartIII

/-! ### Theorem 2(ii) -/

section PartII

/-- For every `M ≥ 1` some finite experiment has `M` distinct vectors `b`, and each of its signals
is possible in every state. -/
theorem exists_experiment_ncard_beliefs [Nonempty Ω] (hn : 2 ≤ Fintype.card Ω) {M : ℕ}
    (hM : 0 < M) : ∃ Q : Experiment Ω (Fin M), (∀ x i, Q.law i {x} ≠ 0) ∧
      Q.beliefs.ncard = M := by
  classical
  obtain ⟨i₀, i₁, hi⟩ := Fintype.exists_pair_of_one_lt_card (α := Ω) (by omega)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hMn : (M : ℝ) ≠ 0 := hM'.ne'
  -- tilt the signals towards one state and away from another
  let e : Ω → ℝ := fun i => (if i = i₀ then 1 else 0) - if i = i₁ then 1 else 0
  have he0 : ∑ i, e i = 0 := by simp [e]
  have he1 : e i₀ = 1 := by simp [e, hi]
  have heabs : ∀ i, |e i| ≤ 1 := fun i => by
    simp only [e]
    split_ifs with h1 h2 <;> simp
  let t : Fin M → ℝ := fun k => (2 * (k : ℝ) + 1 - M) / M
  have htsum : ∑ k, t k = 0 := by
    have h1 : (∑ k : Fin M, (k : ℝ)) * 2 = M * (M - 1) := by
      have h2 := Finset.sum_range_id_mul_two M
      rw [Finset.sum_range] at h2
      have h3 : ((∑ k : Fin M, (k : ℕ)) * 2 : ℕ) = (M : ℝ) * ((M - 1 : ℕ) : ℝ) := by
        exact_mod_cast h2
      rw [Nat.cast_sub hM] at h3
      push_cast at h3
      exact h3
    simp only [t, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_eq_zero_iff]
    left; linarith
  have htabs : ∀ k, |t k| < 1 := fun k => by
    have h1 : (k : ℝ) + 1 ≤ M := by exact_mod_cast k.2
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    rw [abs_lt]
    constructor
    · rw [lt_div_iff₀ hM']; linarith
    · rw [div_lt_one hM']; linarith
  have htinj : Function.Injective t := fun j k h => by
    have h1 : (2 * (j : ℝ) + 1 - M) = 2 * (k : ℝ) + 1 - M := (div_left_inj₀ hMn).1 h
    have h2 : (j : ℝ) = k := by linarith
    exact Fin.ext (by exact_mod_cast h2)
  let q : Fin M → Ω → ℝ := fun k i => (1 + t k * e i) / M
  have hq : ∀ k i, 0 < q k i := fun k i => by
    refine div_pos ?_ hM'
    have h1 : |t k * e i| < 1 := by
      rw [abs_mul]
      calc |t k| * |e i| ≤ |t k| * 1 := mul_le_mul_of_nonneg_left (heabs i) (abs_nonneg _)
        _ < 1 := by rw [mul_one]; exact htabs k
    linarith [(abs_lt.1 h1).1]
  have hq1 : ∀ i, ∑ k, q k i = 1 := fun i => by
    simp only [q, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, htsum, zero_mul,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self hMn
  let Q := Experiment.ofMatrix q (fun k i => (hq k i).le) hq1
  have hlaw : ∀ (k : Fin M) i, Q.law i {k} = ENNReal.ofReal (q k i) := fun k i =>
    Experiment.law_ofMatrix_singleton _ _ k i
  have hfull : ∀ x i, Q.law i {x} ≠ 0 := fun x i => by
    exact fun h => (ENNReal.ofReal_pos.2 (hq x i)).ne' ((hlaw x i).symm.trans h)
  refine ⟨Q, hfull, ?_⟩
  have hpost : ∀ (k : Fin M) i, Q.posterior k i = q k i / ∑ j, q k j := fun k i =>
    Experiment.posterior_ofMatrix _ _ k (hfull k (Classical.arbitrary Ω)) i
  have hinj : Function.Injective Q.posterior := by
    intro (j : Fin M) (k : Fin M) h
    have h1 : ∀ k, ∑ i, q k i = Fintype.card Ω / M := fun k => by
      simp only [q, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, he0, mul_zero,
        add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have h2 : Q.posterior j i₀ = Q.posterior k i₀ := by rw [h]
    rw [hpost, hpost, h1, h1] at h2
    have h3 : (Fintype.card Ω : ℝ) / M ≠ 0 :=
      div_ne_zero (by exact_mod_cast (by omega : Fintype.card Ω ≠ 0)) hMn
    have h4 := (div_left_inj₀ h3).1 h2
    have h5 := (div_left_inj₀ hMn).1 h4
    rw [he1, mul_one, mul_one] at h5
    exact htinj (by linarith)
  rw [Q.beliefs_eq_range fun x => ⟨Classical.arbitrary Ω, hfull x _⟩, ← Set.image_univ,
    Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
  simp

/-- **Theorem 2(ii).** With three or more states, the ranking in a finite collection `𝒟` does not
imply Blackwell's, even together with the ranking in all problems with at most `K` actions. -/
theorem exists_rankGE_not_blackwellGE (hn : 3 ≤ Fintype.card Ω)
    {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (h𝒟 : 𝒟.Finite) (K : ℕ) :
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)),
      (∀ d ∈ 𝒟, P ⪰[d.problem] Q) ∧
      (∀ g : CompactDecisionProblem.{u, v} Ω, ENat.card g.Action ≤ K → P ⪰[g.problem] Q) ∧
      ¬ P ⪰ᴮ Q := by
  have : Nonempty Ω := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨Q, hQ2, hQ3⟩ :=
    exists_experiment_ncard_beliefs (Ω := Ω) (by omega) (M := K + 3) (by omega)
  obtain ⟨m, P, hP2, hP3, hP4⟩ := exists_better_not_blackwellGE hn h𝒟 Q hQ2 (by omega)
  exact ⟨m, _, P, Q, hP2, fun g hg => hP3 g (hg.trans_lt (by rw [hQ3]; exact_mod_cast (by omega))),
    hP4⟩

end PartII

end MathEconLib.Information
