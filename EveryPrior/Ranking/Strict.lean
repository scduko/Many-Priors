/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Ranking.Basic

/-!
# Strict rankings

One positive fraction of the gain from full information works for every required comparison
and every prior, including boundary priors.

## Main statements

* `exists_finite_reversal_binary_with_margin`: the strict version of Theorem 2(i).
* `exists_rankGE_not_blackwellGE_with_margin`: the strict version of Theorem 2(ii).
* `exists_better_not_blackwellGE_with_margin`: the strict version of Theorem 2(iii), for a given
  `Q`.
* `value_lt_iff_of_loss_bound`: under this bound, the ranking is strict unless some action is
  optimal in every state that the prior allows.

## Implementation notes

Start with the weak comparisons and a strict reversal. With small probability, replace the first
experiment by full information, and in (i) the second by no information. The reversal persists.
Steps 3 to 5 of Appendix B instead give more information and then withhold it with small
probability.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  the paragraph on strict rankings after Theorem 2.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace MathEconLib.Probability
open scoped ENNReal unitInterval

namespace MathEconLib.Information

universe u v

variable {Ω : Type u} {A B X Y Z : Type*} [Fintype Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B]

section

variable [Nonempty Ω] {P : Experiment Ω X} {Q : Experiment Ω Y} {d : DecisionProblem Ω A}
  [d.Continuous] {g : DecisionProblem Ω B} [g.Continuous]

/-- Under the bound, the advantage is strict exactly when the possible states have no
common optimal action. -/
theorem value_lt_iff_of_loss_bound {π : FinDist Ω} {ε : ℝ}
    (hε : 0 < ε) (h : ε * d.loss π ≤ value d P π - value d Q π) :
    value d Q π < value d P π ↔ ¬ ∃ a, ∀ i, 0 < π i → a ∈ d.optimalIn i := by
  constructor
  · rintro hlt ⟨a, ha⟩
    have hz : ∀ b : FinDist Ω, d.loss (fun i => π i * b i) = 0 := fun b =>
      d.loss_eq_zero_of_common (a := a) (y := fun i => π i * b i)
        (fun i => mul_nonneg (π.2.1 i) (b.2.1 i))
        (fun i hi => ha i (pos_of_mul_pos_left hi (b.2.1 i)))
    rw [value_eq_sub_loss_signalDist, value_eq_sub_loss_signalDist] at hlt
    simp [hz] at hlt
  · intro hno
    have hpos : 0 < d.loss π := (d.loss_nonneg (y := π) π.2.1).lt_of_ne fun he =>
      hno (d.exists_common_of_loss_eq_zero (y := π) π.2.1 he.symm)
    exact sub_pos.mp ((mul_pos hε hpos).trans_le h)

variable [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

/-- One interior posterior of positive mass suffices for full revelation to improve on
a finite experiment by a fixed fraction of the loss, uniformly over problems and priors. -/
private lemma Experiment.exists_revealing_gap (Q : Experiment Ω Y) [Finite Y]
    {β : FinDist Ω} (hβ : β ∈ Q.beliefs) (hpos : FullSupport β) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : CompactDecisionProblem.{u, v} Ω) (π : FinDist Ω),
      c * d.problem.loss π ≤ value d.problem (.revealing Ω) π - value d.problem Q π := by
  classical
  obtain ⟨i, hi⟩ := Finite.exists_min (fun j => β j)
  have hw : 0 < (Q.signalDist {β}).toReal := ENNReal.toReal_pos hβ (measure_ne_top _ _)
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  refine ⟨(Fintype.card Ω : ℝ) * ((Q.signalDist {β}).toReal * β i),
    mul_pos hn (mul_pos hw (hpos i)), fun d π => ?_⟩
  rw [value_revealing, value_eq_sub_loss_signalDist, sub_sub_cancel,
    Q.integral_signalDist_eq_sum (fun b => d.problem.loss fun j => π j * b j),
    mul_assoc (Fintype.card Ω : ℝ), mul_assoc (Q.signalDist {β}).toReal]
  refine mul_le_mul_of_nonneg_left ?_ hn.le
  have hb : β ∈ Q.finite_beliefs.toFinset := (Set.Finite.mem_toFinset _).2 hβ
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun b : FinDist Ω => (Q.signalDist {b}).toReal * d.problem.loss (fun j => π j * b j))
    (fun b _ => mul_nonneg ENNReal.toReal_nonneg (d.problem.loss_nonneg (y := fun j => π j * b j)
      fun j => mul_nonneg (π.2.1 j) (b.2.1 j))) hb)
  refine mul_le_mul_of_nonneg_left ?_ hw.le
  rw [← d.problem.loss_smul (hpos i).le]
  refine d.problem.loss_mono fun j => ?_
  change β i * π j ≤ π j * β j
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hi j) (π.2.1 j)

omit [DiscreteMeasurableSpace Ω] in
/-- A small announced lottery preserves a strict reversal at the specified prior.
The same lottery gives a uniform margin in every problem with the original weak ranking. -/
private lemma exists_mix_reversal {π : FinDist Ω} (hlt : value g P π < value g Q π)
    (T : Experiment Ω Z)
    {c : ℝ} (hc : 0 < c)
    (hT : ∀ (d : CompactDecisionProblem.{u, v} Ω) (π : FinDist Ω),
      c * d.problem.loss π ≤ value d.problem (.revealing Ω) π - value d.problem T π) :
    ∃ (t : I) (ε : ℝ), 0 < ε ∧
      (∀ d : CompactDecisionProblem.{u, v} Ω, P ⪰[d.problem] Q → ∀ π : FinDist Ω,
        ε * d.problem.loss π ≤
        value d.problem (.mix t (.revealing Ω) P) π - value d.problem (.mix t T Q) π) ∧
      value g (.mix t (.revealing Ω) P) π < value g (.mix t T Q) π := by
  have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, t * value g (.revealing Ω) π + (1 - t) * value g P π
      < t * value g T π + (1 - t) * value g Q π := by
    have hp : Continuous fun t : ℝ =>
        t * value g (.revealing Ω) π + (1 - t) * value g P π := by fun_prop
    have hq : Continuous fun t : ℝ =>
        t * value g T π + (1 - t) * value g Q π := by fun_prop
    refine nhdsWithin_le_nhds (hp.continuousAt.eventually_lt hq.continuousAt ?_)
    simpa using hlt
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  obtain ⟨s, ⟨hs, hs1⟩, hs0⟩ := ((hn.and h1).and self_mem_nhdsWithin).exists
  have hspos : 0 < s := hs0
  let t : I := ⟨s, hspos.le, hs1.le⟩
  have ht : 0 < (t : ℝ) := hspos
  refine ⟨t, (t : ℝ) * c, mul_pos ht hc, ?_, ?_⟩
  · intro d hd ρ
    rw [Experiment.value_mix, Experiment.value_mix]
    have hle := mul_le_mul_of_nonneg_left (hT d ρ) ht.le
    have hweak := mul_le_mul_of_nonneg_left (hd.value_le ρ) (sub_nonneg.mpr t.2.2)
    linarith only [hle, hweak]
  · rw [Experiment.value_mix, Experiment.value_mix]
    exact hs

end

/-- **Strict rankings in Theorem 2(i).** Reporting the optimal binary action at the prior of the
reversal preserves the reversal and can only improve the other comparisons. -/
theorem exists_finite_reversal_binary_with_margin [DecidableEq Ω]
    {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (h𝒟 : 𝒟.Finite)
    {g : DecisionProblem Ω B} [g.Continuous] (hB : ENat.card B ≤ 2) (hU : g.UniqueOptimal)
    {S : Finset Ω} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    (hcell : ∀ i j, g.SameCell i j ↔ (i ∈ S ↔ j ∈ S))
    (hne : ¬ ∃ d ∈ 𝒟, ∃ c : Ω → ℝ, (∀ i, 0 < c i) ∧ d.problem.HasBinaryLoss S c) :
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)), n ≤ 2 ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ d ∈ 𝒟, ∀ π : FinDist Ω,
          ε * d.problem.loss π ≤ value d.problem P π - value d.problem Q π) ∧
        ¬ P ⪰[g] Q := by
  have : Nonempty Ω := ⟨hS.choose⟩
  let : MeasurableSpace Ω := ⊤
  have : DiscreteMeasurableSpace Ω := ⟨fun _ => trivial⟩
  obtain ⟨m, n, P, Q, hD, hrev⟩ := exists_finite_reversal_binary h𝒟 hB hU hS hS' hcell hne
  let N : Experiment Ω Unit := .ofMatrix (fun (_ : Unit) (_ : Ω) => (1 : ℝ))
    (fun _ _ => zero_le_one) (fun _ => by simp)
  have hN : ∀ (d : CompactDecisionProblem.{u, v} Ω) (π : FinDist Ω),
      1 * d.problem.loss π ≤ value d.problem (.revealing Ω) π - value d.problem N π := by
    intro d π
    have hv : value d.problem N π = d.problem.maxScore π := by simp [N, Experiment.value_ofMatrix]
    rw [Experiment.value_revealing, hv, one_mul, DecisionProblem.loss]
  unfold RankGE at hrev
  push Not at hrev
  obtain ⟨π, hπ, hlt₀⟩ := hrev
  obtain ⟨t, ε, hε, hgap, hlt⟩ := exists_mix_reversal hlt₀ N zero_lt_one hN
  obtain ⟨δ, hδ, hv⟩ := (Experiment.mix t N Q).exists_value_map_eq g π
  obtain ⟨hfin, hcard⟩ := (ENat.card_le_coe_iff (n := 2)).1 hB
  obtain ⟨P', hP'⟩ := (Experiment.mix t (.revealing Ω) P).exists_blackwellEquiv_fin
  obtain ⟨Q', hQ'⟩ := ((Experiment.mix t N Q).map δ hδ).exists_blackwellEquiv_fin
  refine ⟨_, _, P', Q', hcard, ε, hε, fun d hd ρ => ?_, fun hr => ?_⟩
  · rw [← hP'.value_eq, ← hQ'.value_eq]
    exact (hgap d (hD d hd) ρ).trans (sub_le_sub_left
      ((BlackwellGE.of_map hδ fun _ => rfl).value_le d.problem ρ) _)
  · have h1 := hr π hπ
    rw [← hP'.value_eq, ← hQ'.value_eq, hv] at h1
    exact hlt.not_ge h1

/-- The uniform-prior reversal with exactly `m` actions survives the strict improvement. -/
theorem exists_better_uniform_reversal_with_margin (hn : 3 ≤ Fintype.card Ω)
    [Nonempty Ω] {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (h𝒟 : 𝒟.Finite)
    (Q : Experiment Ω Y) [Finite Y] [MeasurableSingletonClass Y] (hQ : ∀ x i, Q.law i {x} ≠ 0)
    (hm : 3 ≤ Q.beliefs.ncard) :
    ∃ (n : ℕ) (P : Experiment Ω (Fin n)) (ε : ℝ), 0 < ε ∧
      (∀ d ∈ 𝒟, ∀ π : FinDist Ω,
        ε * d.problem.loss π ≤ value d.problem P π - value d.problem Q π) ∧
      (∀ g : CompactDecisionProblem.{u, v} Ω, ENat.card g.Action < Q.beliefs.ncard →
        ∀ π : FinDist Ω, ε * g.problem.loss π ≤ value g.problem P π - value g.problem Q π) ∧
      ∃ g : CompactDecisionProblem.{u, u} Ω, ENat.card g.Action = Q.beliefs.ncard ∧
        value g.problem P FinDist.uniform < value g.problem Q FinDist.uniform := by
  let : MeasurableSpace Ω := ⊤
  have : DiscreteMeasurableSpace Ω := ⟨fun _ => trivial⟩
  obtain ⟨n, P, hD, hsmall, g, hg, hlt₀⟩ := exists_better_uniform_reversal hn h𝒟 Q hQ hm
  have := Q.nonempty_signal
  let x := Classical.arbitrary Y
  have hb : Q.posterior x ∈ Q.beliefs := by
    rw [Q.beliefs_eq_range fun y => ⟨Classical.arbitrary Ω, hQ y _⟩]
    exact ⟨x, rfl⟩
  obtain ⟨c, hc, hgap⟩ :=
    Q.exists_revealing_gap.{u, v} hb (Q.fullSupport_of_mem_beliefs hQ hb)
  obtain ⟨t, ε, hε, hgain, hlt⟩ := exists_mix_reversal hlt₀ Q hc hgap
  obtain ⟨P', hP'⟩ := (Experiment.mix t (.revealing Ω) P).exists_blackwellEquiv_fin
  have key : ∀ d : CompactDecisionProblem.{u, v} Ω, P ⪰[d.problem] Q → ∀ ρ : FinDist Ω,
      ε * d.problem.loss ρ ≤ value d.problem P' ρ - value d.problem Q ρ := fun d hd ρ => by
    have h1 := hgain d hd ρ
    rw [Experiment.value_mix t Q Q] at h1
    rw [← hP'.value_eq]
    linarith
  refine ⟨_, P', ε, hε, fun d hd => key d (hD d hd), fun d hd => key d (hsmall d hd),
    g, hg, ?_⟩
  rw [← hP'.value_eq]
  rw [Experiment.value_mix t Q Q] at hlt
  linarith

/-- **Strict rankings in Theorem 2(iii).** Keep the given experiment and occasionally reveal the
state in the competing experiment. -/
theorem exists_better_not_blackwellGE_with_margin (hn : 3 ≤ Fintype.card Ω)
    [Nonempty Ω] {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (h𝒟 : 𝒟.Finite)
    (Q : Experiment Ω Y) [Finite Y] [MeasurableSingletonClass Y] (hQ : ∀ x i, Q.law i {x} ≠ 0)
    (hm : 3 ≤ Q.beliefs.ncard) :
    ∃ (n : ℕ) (P : Experiment Ω (Fin n)) (ε : ℝ), 0 < ε ∧
      (∀ d ∈ 𝒟, ∀ π : FinDist Ω,
        ε * d.problem.loss π ≤ value d.problem P π - value d.problem Q π) ∧
      (∀ g : CompactDecisionProblem.{u, v} Ω, ENat.card g.Action < Q.beliefs.ncard →
        ∀ π : FinDist Ω, ε * g.problem.loss π ≤ value g.problem P π - value g.problem Q π) ∧
      ¬ P ⪰ᴮ Q := by
  obtain ⟨n, P, ε, hε, hD, hsmall, g, -, hlt⟩ :=
    exists_better_uniform_reversal_with_margin hn h𝒟 Q hQ hm
  exact ⟨n, P, ε, hε, hD, hsmall, fun h => hlt.not_ge (h.value_le g.problem FinDist.uniform)⟩

/-- **Strict rankings in Theorem 2(ii).** The same fraction works for the finite collection and for
every problem with at most the specified number of actions. -/
theorem exists_rankGE_not_blackwellGE_with_margin (hn : 3 ≤ Fintype.card Ω)
    {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (h𝒟 : 𝒟.Finite) (K : ℕ) :
    ∃ (m n : ℕ) (P : Experiment Ω (Fin m)) (Q : Experiment Ω (Fin n)) (ε : ℝ), 0 < ε ∧
      (∀ d ∈ 𝒟, ∀ π : FinDist Ω,
        ε * d.problem.loss π ≤ value d.problem P π - value d.problem Q π) ∧
      (∀ g : CompactDecisionProblem.{u, v} Ω, ENat.card g.Action ≤ K →
        ∀ π : FinDist Ω, ε * g.problem.loss π ≤ value g.problem P π - value g.problem Q π) ∧
      ¬ P ⪰ᴮ Q := by
  have : Nonempty Ω := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨Q, hQ2, hQ3⟩ :=
    exists_experiment_ncard_beliefs (Ω := Ω) (by omega) (M := K + 3) (by omega)
  obtain ⟨m, P, ε, hε, hD, hsmall, hB⟩ :=
    exists_better_not_blackwellGE_with_margin hn h𝒟 Q hQ2 (by omega)
  exact ⟨m, _, P, Q, ε, hε, hD, fun g hg =>
    hsmall g (hg.trans_lt (by rw [hQ3]; exact_mod_cast (by omega))), hB⟩

end MathEconLib.Information
