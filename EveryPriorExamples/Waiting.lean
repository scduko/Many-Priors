/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Ranking.Binary
public import EveryPriorExamples.MedicalTests

/-!
# A hospital that can wait

The hospital of Section 3.2 can also wait. Waiting pays `w i` in state `i` and is never optimal in
a known state. Suppose that it is strictly best at some belief that rules out severe illness, and
never optimal at beliefs that rule out mild illness.

## Main definitions

* `Hospital.Action`, `Hospital.treatOrWait w`: the problem with the actions treat, withhold and
  wait.

## Main statements

* `Hospital.not_approximable_treatOrWait`: the loss of the hospital is not a limit of sums of
  rescaled losses in binary decisions with nonnegative weights.
* `Hospital.exists_reversal_treatOrWait`: so some test is at least as valuable as another in every
  binary decision at every prior, but not for the hospital that can wait.
* `Hospital.sameValue_treatOrWait`: equal values, unlike rankings, carry over to that hospital.

## Implementation notes

Section 4.2 uses three beliefs at which different pairs of actions tie, and applies the reporting
rules of Example 4 to exhibit such a pair of tests. Here we obtain a pair from Proposition 1(ii) and
Hlawka's inequality for the minimum `f` of two linear forms (`hlawka_min`),
`f x + f y + f z + f (x + y + z) ≤ f (x + y) + f (y + z) + f (x + z)`.
The loss in a binary decision is such a minimum (`DecisionProblem.exists_loss_eq_min`).
Nonnegative sums and limits inherit this inequality. The loss with waiting violates it near
the belief at which all three actions are optimal.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section 4.2, after Proposition 1.
-/

@[expose] public section

open MathEconLib.Probability Filter Topology

namespace MathEconLibExamples.Information

open MathEconLib.Information

/-- Hlawka's inequality for the minimum of two linear functions with values `a₁, a₂, a₃` and
`b₁, b₂, b₃` at three points. -/
private lemma hlawka_min (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    min a₁ b₁ + min a₂ b₂ + min a₃ b₃ + min (a₁ + a₂ + a₃) (b₁ + b₂ + b₃)
      ≤ min (a₁ + a₂) (b₁ + b₂) + min (a₂ + a₃) (b₂ + b₃) + min (a₁ + a₃) (b₁ + b₃) := by
  simp only [min_def]
  split_ifs <;> linarith

namespace Hospital

/-- The actions of the hospital that can wait. -/
inductive Action
  /-- Treat the patient. -/
  | treat
  /-- Withhold treatment. -/
  | withhold
  /-- Wait. -/
  | wait
  deriving DecidableEq

namespace Action

instance : Nonempty Action := ⟨wait⟩
instance : Fintype Action := ⟨{treat, withhold, wait}, fun a => by cases a <;> simp⟩
instance : TopologicalSpace Action := ⊥
instance : DiscreteTopology Action := ⟨rfl⟩
instance : MeasurableSpace Action := ⊤
instance : DiscreteMeasurableSpace Action := ⟨fun _ => trivial⟩

end Action

/-- The hospital that can also wait, which pays `w i` in state `i`. -/
def treatOrWait (w : Fin 3 → ℝ) : DecisionProblem (Fin 3) Action where
  payoff
    | .treat, i => if i = 0 then 0 else 1
    | .withhold, i => if i = 0 then 1 else 0
    | .wait, i => w i

variable {w : Fin 3 → ℝ}

private lemma bestPayoff_treat (i : Fin 3) : treat.bestPayoff i = 1 := by
  refine le_antisymm (ciSup_le fun a => ?_) ?_
  · change (if (a = true ↔ i ≠ 0) then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  · refine le_trans (le_of_eq ?_) (treat.payoff_le_bestPayoff (decide (i ≠ 0)) i)
    change (1 : ℝ) = if (decide (i ≠ 0) = true ↔ i ≠ 0) then 1 else 0
    simp

private lemma bestPayoff_treatOrWait (h0 : ∀ i, w i < 1) (i : Fin 3) :
    (treatOrWait w).bestPayoff i = 1 := by
  refine le_antisymm (ciSup_le fun a => ?_) ?_
  · cases a with
    | wait => exact (h0 i).le
    | _ => simp only [treatOrWait]; split_ifs <;> norm_num
  · refine le_trans (le_of_eq ?_)
      ((treatOrWait w).payoff_le_bestPayoff (if i = 0 then .withhold else .treat) i)
    split_ifs with hi <;> simp [treatOrWait, hi]

private lemma score_treatOrWait_withhold (y : Fin 3 → ℝ) :
    (treatOrWait w).score y .withhold = y 0 := by
  simp [DecisionProblem.score, treatOrWait]

private lemma score_treatOrWait_treat (y : Fin 3 → ℝ) :
    (treatOrWait w).score y .treat = y 1 + y 2 := by
  simp [DecisionProblem.score, treatOrWait, Fin.sum_univ_succ]

private lemma score_treatOrWait_wait (y : Fin 3 → ℝ) :
    (treatOrWait w).score y .wait = y 0 * w 0 + y 1 * w 1 + y 2 * w 2 :=
  Fin.sum_univ_three _

/-- The loss in the decision to treat: the smaller of the probabilities of health and illness. -/
lemma loss_treat (y : Fin 3 → ℝ) : treat.loss y = min (y 0) (y 1 + y 2) := by
  rw [DecisionProblem.loss, maxScore_treat]
  simp only [bestPayoff_treat, mul_one, Fin.sum_univ_three]
  linarith [min_add_max (y 0) (y 1 + y 2)]

private lemma maxScore_treatOrWait (y : Fin 3 → ℝ) : (treatOrWait w).maxScore y
    = max (y 0) (max (y 1 + y 2) (y 0 * w 0 + y 1 * w 1 + y 2 * w 2)) := by
  refine le_antisymm ((treatOrWait w).maxScore_le fun a => ?_) (max_le ?_ (max_le ?_ ?_))
  · cases a with
    | treat =>
      rw [score_treatOrWait_treat]
      exact (le_max_left _ _).trans (le_max_right _ _)
    | withhold =>
      rw [score_treatOrWait_withhold]
      exact le_max_left _ _
    | wait =>
      rw [score_treatOrWait_wait]
      exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (score_treatOrWait_withhold y).symm.trans_le ((treatOrWait w).score_le_maxScore y _)
  · exact (score_treatOrWait_treat y).symm.trans_le ((treatOrWait w).score_le_maxScore y _)
  · exact (score_treatOrWait_wait y).symm.trans_le ((treatOrWait w).score_le_maxScore y _)

/-- The loss if the three actions have losses `t₀` (treat), `t₁` (withhold) and `t₂` (wait). -/
private lemma loss_treatOrWait_eq (h0 : ∀ i, w i < 1) {y : Fin 3 → ℝ} {t₀ t₁ t₂ : ℝ} (e0 : y 0 = t₀)
    (e1 : y 1 + y 2 = t₁) (e2 : y 0 * (1 - w 0) + y 1 * (1 - w 1) + y 2 * (1 - w 2) = t₂) :
    (treatOrWait w).loss y = min t₀ (min t₁ t₂) := by
  rw [DecisionProblem.loss, maxScore_treatOrWait]
  simp only [bestPayoff_treatOrWait h0, mul_one, Fin.sum_univ_three]
  subst e0 e1 e2
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- The loss of a hospital that can wait is not a limit of sums of rescaled losses in binary
decisions with nonnegative weights. The collection `𝒟` can contain every binary decision. -/
theorem not_approximable_treatOrWait {𝒟 : Set (CompactDecisionProblem (Fin 3))}
    (h𝒟 : ∀ d ∈ 𝒟, ENat.card d.Action ≤ 2) (h0 : ∀ i, w i < 1)
    (h1 : ∃ b : FinDist (Fin 3), b 2 = 0 ∧
      (treatOrWait w).score b .treat < (treatOrWait w).score b .wait ∧
      (treatOrWait w).score b .withhold < (treatOrWait w).score b .wait)
    (h2 : ∀ b : FinDist (Fin 3), b 1 = 0 → .wait ∉ (treatOrWait w).optimal b) :
    ¬ Approximable 𝒟 (Set.Ici 0) (treatOrWait w).loss := by
  -- the losses from waiting
  have hc1 : 1 < w 0 + w 1 := by
    obtain ⟨b, hb, ht, hf⟩ := h1
    rw [score_treatOrWait_withhold, score_treatOrWait_wait] at hf
    rw [score_treatOrWait_treat, score_treatOrWait_wait] at ht
    rw [hb] at hf ht
    have p0 : 0 ≤ b 0 := b.2.1 0
    have p1 : 0 ≤ b 1 := b.2.1 1
    have w0 := h0 0
    have w1 := h0 1
    by_contra hle
    rw [not_lt] at hle
    nlinarith [mul_nonneg p0 (sub_nonneg.2 hle), mul_nonneg p1 (sub_nonneg.2 hle),
      mul_nonneg p0 (sub_nonneg.2 w0.le), mul_nonneg p1 (sub_nonneg.2 w1.le),
      mul_nonneg p0 (sub_nonneg.2 w1.le), mul_nonneg p1 (sub_nonneg.2 w0.le)]
  have hc2 : w 0 + w 2 < 1 := by
    by_contra hle
    rw [not_lt] at hle
    let b : FinDist (Fin 3) := ⟨![1 / 2, 0, 1 / 2],
      fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩
    refine h2 b rfl fun a => ?_
    have b0 : b 0 = 1 / 2 := rfl
    have b1 : b 1 = 0 := rfl
    have b2 : b 2 = 1 / 2 := rfl
    cases a with
    | treat => rw [score_treatOrWait_treat, score_treatOrWait_wait, b0, b1, b2]; linarith
    | withhold => rw [score_treatOrWait_withhold, score_treatOrWait_wait, b0, b1, b2]; linarith
    | wait => exact le_rfl
  intro hg
  have hD : 0 < w 1 - w 2 := by linarith
  -- the point at which the three actions have losses `t₀`, `t₁` and `t₂`
  let z : ℝ → ℝ → ℝ → Fin 3 → ℝ := fun t₀ t₁ t₂ =>
    ![t₀, (t₁ * (1 - w 2) - t₂ + t₀ * (1 - w 0)) / (w 1 - w 2),
      (t₂ - t₀ * (1 - w 0) - t₁ * (1 - w 1)) / (w 1 - w 2)]
  have z0 : ∀ t₀ t₁ t₂, z t₀ t₁ t₂ 0 = t₀ := fun _ _ _ => rfl
  have z1 : ∀ t₀ t₁ t₂, z t₀ t₁ t₂ 1 = (t₁ * (1 - w 2) - t₂ + t₀ * (1 - w 0)) / (w 1 - w 2) :=
    fun _ _ _ => rfl
  have z2 : ∀ t₀ t₁ t₂, z t₀ t₁ t₂ 2 = (t₂ - t₀ * (1 - w 0) - t₁ * (1 - w 1)) / (w 1 - w 2) :=
    fun _ _ _ => rfl
  have hz : ∀ t₀ t₁ t₂, (treatOrWait w).loss (z t₀ t₁ t₂) = min t₀ (min t₁ t₂) :=
    fun t₀ t₁ t₂ => loss_treatOrWait_eq h0 (z0 _ _ _)
      (by rw [z1, z2]; field_simp; ring) (by rw [z0, z1, z2]; field_simp; ring)
  -- three points close to the one at which all losses are one
  obtain ⟨ε, hε, hp⟩ : ∃ ε : ℝ, 0 < ε ∧ (∀ i, 0 ≤ z (1 + 2 * ε) (1 - ε) (1 - ε) i) ∧
      (∀ i, 0 ≤ z (1 - ε) (1 + 2 * ε) (1 - ε) i) ∧ ∀ i, 0 ≤ z (1 - ε) (1 - ε) (1 + 2 * ε) i := by
    have h3 : ∀ f : ℝ → ℝ × ℝ × ℝ, Continuous f → f 0 = (1, 1, 1) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ z (f ε).1 (f ε).2.1 (f ε).2.2 i := by
      intro f hf hf0
      refine eventually_all.2 fun i => ?_
      have h4 : Continuous fun ε => z (f ε).1 (f ε).2.1 (f ε).2.2 i := by
        fin_cases i
        · exact hf.fst
        · exact ((((hf.snd.fst).mul_const _).sub hf.snd.snd).add (hf.fst.mul_const _)).div_const _
        · exact ((hf.snd.snd.sub (hf.fst.mul_const _)).sub (hf.snd.fst.mul_const _)).div_const _
      have h5 : 0 < z (f 0).1 (f 0).2.1 (f 0).2.2 i := by
        rw [hf0]
        fin_cases i
        · exact one_pos
        · exact div_pos (by linarith) hD
        · exact div_pos (by linarith) hD
      exact ((h4.tendsto 0).eventually_const_lt h5).filter_mono nhdsWithin_le_nhds
        |>.mono fun _ h => h.le
    have h6 := (h3 (fun ε => (1 + 2 * ε, 1 - ε, 1 - ε)) (by fun_prop) (by simp)).and
      ((h3 (fun ε => (1 - ε, 1 + 2 * ε, 1 - ε)) (by fun_prop) (by simp)).and
        (h3 (fun ε => (1 - ε, 1 - ε, 1 + 2 * ε)) (by fun_prop) (by simp)))
    obtain ⟨ε, h7, h8⟩ := (h6.and self_mem_nhdsWithin).exists
    exact ⟨ε, h8, h7⟩
  obtain ⟨p1, p2, p3⟩ := hp
  -- Hlawka's inequality fails at these points
  let x₁ := z (1 + 2 * ε) (1 - ε) (1 - ε)
  let x₂ := z (1 - ε) (1 + 2 * ε) (1 - ε)
  let x₃ := z (1 - ε) (1 - ε) (1 + 2 * ε)
  have hadd : ∀ s₀ s₁ s₂ t₀ t₁ t₂,
      z s₀ s₁ s₂ + z t₀ t₁ t₂ = z (s₀ + t₀) (s₁ + t₁) (s₂ + t₂) := fun s₀ s₁ s₂ t₀ t₁ t₂ => by
    ext i
    fin_cases i
    · rfl
    · change z s₀ s₁ s₂ 1 + z t₀ t₁ t₂ 1 = z _ _ _ 1
      rw [z1, z1, z1]
      ring
    · change z s₀ s₁ s₂ 2 + z t₀ t₁ t₂ 2 = z _ _ _ 2
      rw [z2, z2, z2]
      ring
  have h9 := hg.sum_nonneg (G := Fin 7) ![1, 1, 1, -1, -1, -1, -1]
    (y := ![x₁ + x₂, x₂ + x₃, x₁ + x₃, x₁, x₂, x₃, x₁ + x₂ + x₃]) (fun x i => by
      have a1 := p1 i
      have a2 := p2 i
      have a3 := p3 i
      fin_cases x
      exacts [add_nonneg a1 a2, add_nonneg a2 a3, add_nonneg a1 a3, a1, a2, a3,
        add_nonneg (add_nonneg a1 a2) a3]) (fun d hd s _ => by
      obtain ⟨r₁, r₂, hr⟩ := d.problem.exists_loss_eq_min (h𝒟 d hd)
      have h := hlawka_min (∑ i, s i * x₁ i * r₁ i) (∑ i, s i * x₂ i * r₁ i)
        (∑ i, s i * x₃ i * r₁ i) (∑ i, s i * x₁ i * r₂ i) (∑ i, s i * x₂ i * r₂ i)
        (∑ i, s i * x₃ i * r₂ i)
      simp only [← Finset.sum_add_distrib, ← add_mul, ← mul_add] at h
      rw [Fin.sum_univ_seven]
      simp only [hr]
      simp
      linarith)
  simp only [hadd, Fin.sum_univ_seven, Fin.isValue, Matrix.cons_val_zero, hz, one_mul,
    Matrix.cons_val_one, Matrix.cons_val, min_self, neg_mul, inf_le_right, inf_of_le_right,
    inf_le_left, le_add_neg_iff_add_le, zero_add, x₁, x₂, x₃] at h9
  have m1 : min (1 + 2 * ε + (1 - ε)) (min (1 - ε + (1 + 2 * ε)) (1 - ε + (1 - ε))) ≤ 2 - 2 * ε :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
  have m2 : min (1 - ε + (1 - ε)) (min (1 + 2 * ε + (1 - ε)) (1 - ε + (1 + 2 * ε))) ≤ 2 - 2 * ε :=
    (min_le_left _ _).trans (by linarith)
  have m3 : min (1 + 2 * ε + (1 - ε)) (min (1 - ε + (1 - ε)) (1 - ε + (1 + 2 * ε))) ≤ 2 - 2 * ε :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)
  have m4 : 1 - ε ≤ min (1 + 2 * ε) (1 - ε) := le_min (by linarith) le_rfl
  have m5 : 1 - ε ≤ min (1 - ε) (1 + 2 * ε) := le_min le_rfl (by linarith)
  have m6 : 3 ≤ min (1 + 2 * ε + (1 - ε) + (1 - ε))
      (min (1 - ε + (1 + 2 * ε) + (1 - ε)) (1 - ε + (1 - ε) + (1 + 2 * ε))) :=
    le_min (by linarith) (le_min (by linarith) (by linarith))
  linarith

/-- Treatment is optimal if the patient is ill, and withholding treatment if not. -/
private lemma mem_optimalIn_treat {a : Bool} {i : Fin 3} : a ∈ treat.optimalIn i ↔
    (a = true ↔ i ≠ 0) := by
  rw [treat.mem_optimalIn_iff, bestPayoff_treat]
  simp [treat]

/-- Two states have an optimal action in common in the decision to treat if and only if the patient
is healthy in both or in neither. -/
lemma sameCell_treat {i j : Fin 3} : treat.SameCell i j ↔ (i = 0 ↔ j = 0) := by
  refine ⟨fun ⟨a, hi, hj⟩ => not_iff_not.1 ((mem_optimalIn_treat.1 hi).symm.trans
    (mem_optimalIn_treat.1 hj)), fun h => ⟨decide (i ≠ 0), ?_, ?_⟩⟩ <;>
  simp [mem_optimalIn_treat, h]

/-- The optimal action in each known state is unique in the decision to treat. -/
lemma uniqueOptimal_treat : treat.UniqueOptimal := fun i a ha a' ha' => by
  rw [Bool.eq_iff_iff.2 ((mem_optimalIn_treat.1 ha).trans (mem_optimalIn_treat.1 ha').symm)]

/-- Equal values carry over from a hospital that cannot wait to one that can. -/
theorem sameValue_treatOrWait (h0 : ∀ i, w i < 1) {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {P : Experiment (Fin 3) X}
    {Q : Experiment (Fin 3) Y} (h : P ∼[treat] Q) : P ∼[treatOrWait w] Q := by
  refine h.transfer uniqueOptimal_treat _ fun i => ⟨if i = 0 then .withhold else .treat, ?_⟩
  intro j hj
  have hij : i = 0 ↔ j = 0 := sameCell_treat.1 hj
  refine (treatOrWait w).mem_optimalIn_iff.2 ?_
  rw [bestPayoff_treatOrWait h0]
  split_ifs with h0i
  · simp [treatOrWait, hij.1 h0i]
  · simp [treatOrWait, mt hij.2 h0i]

/-- **Section 4.2.** Some finite test `P` is at least as valuable as a finite test `Q` in every
binary decision at every prior, but not for the hospital that can wait. -/
theorem exists_reversal_treatOrWait (h0 : ∀ i, w i < 1)
    (h1 : ∃ b : FinDist (Fin 3), b 2 = 0 ∧
      (treatOrWait w).score b .treat < (treatOrWait w).score b .wait ∧
      (treatOrWait w).score b .withhold < (treatOrWait w).score b .wait)
    (h2 : ∀ b : FinDist (Fin 3), b 1 = 0 → .wait ∉ (treatOrWait w).optimal b) :
    ∃ (m n : ℕ) (P : Experiment (Fin 3) (Fin m)) (Q : Experiment (Fin 3) (Fin n)),
      (∀ d : DecisionProblem (Fin 3) Bool, P ⪰[d] Q) ∧ ¬ P ⪰[treatOrWait w] Q := by
  obtain ⟨m, n, P, Q, h, hne⟩ := exists_finite_reversal
    (𝒟 := {d : CompactDecisionProblem.{0, 0} (Fin 3) | ENat.card d.Action ≤ 2})
    (not_approximable_treatOrWait (fun _ hd => hd) h0 h1 h2)
  exact ⟨m, n, P, Q, fun d => h d.toCompact (by simp [DecisionProblem.toCompact]), hne⟩

/-- The conditions can be met: they hold if waiting pays `3/4` in every state but `S`, in which it
pays zero. -/
example : ∃ (m n : ℕ) (P : Experiment (Fin 3) (Fin m)) (Q : Experiment (Fin 3) (Fin n)),
    (∀ d : DecisionProblem (Fin 3) Bool, P ⪰[d] Q) ∧
      ¬ P ⪰[treatOrWait ![3 / 4, 3 / 4, 0]] Q := by
  refine exists_reversal_treatOrWait (fun i => by fin_cases i <;> norm_num) ?_ ?_
  · refine ⟨⟨![1 / 2, 1 / 2, 0], fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_three]⟩, rfl, ?_, ?_⟩
    · rw [score_treatOrWait_wait, score_treatOrWait_treat]
      change (1 / 2 + 0 : ℝ) < 1 / 2 * (3 / 4) + 1 / 2 * (3 / 4) + 0 * 0
      norm_num
    · rw [score_treatOrWait_wait, score_treatOrWait_withhold]
      change (1 / 2 : ℝ) < 1 / 2 * (3 / 4) + 1 / 2 * (3 / 4) + 0 * 0
      norm_num
  · intro b hb h
    have hf := h .withhold
    have ht := h .treat
    rw [score_treatOrWait_wait, hb] at hf ht
    rw [score_treatOrWait_withhold] at hf
    rw [score_treatOrWait_treat, hb] at ht
    have hs := b.2.2
    rw [Fin.sum_univ_three] at hs
    change b 0 + b 1 + b 2 = 1 at hs
    have p0 : 0 ≤ b 0 := b.2.1 0
    have p2 : 0 ≤ b 2 := b.2.1 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hf ht
    linarith

/-! ### The reporting rules of Section 4.2 -/

-- Among the three optimal binary responses at least two agree. Play that response on
-- the uninformative report and on the result common to the two pairs.
private lemma imitate_binary {Ω : Type*} [Fintype Ω] (d : DecisionProblem Ω Bool)
    (x y z : Ω → ℝ) :
    d.maxScore (x + y) + d.maxScore (y + z) + d.maxScore (x + z) ≤
      d.maxScore x + d.maxScore y + d.maxScore z + d.maxScore (x + y + z) := by
  have add (u v : Ω → ℝ) (a : Bool) : d.score (u + v) a = d.score u a + d.score v a := by
    simp only [DecisionProblem.score, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  obtain ⟨a, ha⟩ := d.exists_score_eq_maxScore (x + y)
  obtain ⟨b, hb⟩ := d.exists_score_eq_maxScore (y + z)
  obtain ⟨c, hc⟩ := d.exists_score_eq_maxScore (x + z)
  have bound (r s t u : Bool) :
      d.score x r + d.score y s + d.score z t + d.score (x + y + z) u ≤
      d.maxScore x + d.maxScore y + d.maxScore z + d.maxScore (x + y + z) :=
    add_le_add (add_le_add (add_le_add (d.score_le_maxScore x r)
      (d.score_le_maxScore y s)) (d.score_le_maxScore z t)) (d.score_le_maxScore _ u)
  rw [← ha, ← hb, ← hc]
  have pigeon : a = b ∨ a = c ∨ b = c := by cases a <;> cases b <;> cases c <;> simp
  rcases pigeon with h | h | h
  · subst b
    refine le_trans ?_ (bound c a c a)
    simp only [add]; exact le_of_eq (by ring)
  · subst c
    refine le_trans ?_ (bound a b b a)
    simp only [add]; exact le_of_eq (by ring)
  · subst c
    refine le_trans ?_ (bound a a b b)
    simp only [add]; exact le_of_eq (by ring)

namespace Waiting

-- Half the rows of the initial test. At the prior below, its three posteriors are
-- (3/4, 1/4, 0), (1/4, 3/4, 0) and (1/2, 0, 1/2), each with mass one third.
/-- Half the conditional probabilities of the first result. -/
noncomputable def xRow : Fin 3 → ℝ := ![1/4, 1/8, 0]
/-- Half the conditional probabilities of the second result. -/
noncomputable def yRow : Fin 3 → ℝ := ![1/12, 3/8, 0]
/-- Half the conditional probabilities of the third result. -/
noncomputable def zRow : Fin 3 → ℝ := ![1/6, 0, 1/2]

/-- Rows for reporting the initial result with probability one half. -/
noncomputable def partialRows : Fin 4 → Fin 3 → ℝ :=
  ![xRow, yRow, zRow, xRow + yRow + zRow]

/-- Rows for reporting a uniformly chosen result to exclude. -/
noncomputable def exclusionRows : Fin 3 → Fin 3 → ℝ :=
  ![xRow + yRow, yRow + zRow, xRow + zRow]

end Waiting

open Waiting

/-- The initial result is reported half the time. Otherwise there is no information. -/
noncomputable def partialReport : Experiment (Fin 3) (Fin 4) :=
  .ofMatrix partialRows (by
    intro x i; fin_cases x <;> fin_cases i <;> norm_num [partialRows, xRow, yRow, zRow])
    (by intro i; fin_cases i <;>
      norm_num [Fin.sum_univ_four, partialRows, xRow, yRow, zRow])

/-- The report rules out a uniformly chosen false result. -/
noncomputable def exclusionReport : Experiment (Fin 3) (Fin 3) :=
  .ofMatrix exclusionRows (by
    intro x i; fin_cases x <;> fin_cases i <;> norm_num [exclusionRows, xRow, yRow, zRow])
    (by intro i; fin_cases i <;>
      norm_num [Fin.sum_univ_three, exclusionRows, xRow, yRow, zRow])

/-- The comparison of the two reporting rules holds for every binary payoff and every prior. -/
theorem value_exclusionReport_le (d : DecisionProblem (Fin 3) Bool) (π : FinDist (Fin 3)) :
    value d exclusionReport π ≤ value d partialReport π := by
  rw [exclusionReport, partialReport, Experiment.value_ofMatrix, Experiment.value_ofMatrix]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, exclusionRows, partialRows,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, mul_add]
  exact imitate_binary d (fun i => π i * xRow i) (fun i => π i * yRow i) (fun i => π i * zRow i)

/-- The mean of the three posteriors in the example with waiting. -/
noncomputable def waitingPrior : FinDist (Fin 3) :=
  ⟨![1/2, 1/3, 1/6], by intro i; fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩

/-- With the waiting option, the two reports reverse their ranking by exactly 1/48. -/
theorem waiting_reversal :
    FullSupport waitingPrior ∧
    (∀ d : DecisionProblem (Fin 3) Bool, partialReport ⪰[d] exclusionReport) ∧
    value (treatOrWait ![3/4, 3/4, 0]) partialReport waitingPrior = 31/48 ∧
    value (treatOrWait ![3/4, 3/4, 0]) exclusionReport waitingPrior = 2/3 := by
  have hp (i : Fin 3) : waitingPrior i = (![1/2, 1/3, 1/6] : Fin 3 → ℝ) i := rfl
  refine ⟨by intro i; fin_cases i <;> norm_num [hp],
    fun d π _ => value_exclusionReport_le d π, ?_, ?_⟩
  · rw [partialReport, Experiment.value_ofMatrix, Fin.sum_univ_four]
    norm_num [maxScore_treatOrWait, partialRows, xRow, yRow, zRow, hp, max_def]
  · rw [exclusionReport, Experiment.value_ofMatrix, Fin.sum_univ_three]
    norm_num [maxScore_treatOrWait, exclusionRows, xRow, yRow, zRow, hp, max_def]

end Hospital

end MathEconLibExamples.Information
