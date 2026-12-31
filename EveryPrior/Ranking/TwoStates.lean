/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Ranking.Binary
public import EveryPrior.Ranking.Blackwell

/-!
# Two states

With two states, every decision loss is a limit of sums of binary losses.

## Main statements

* `blackwell_iff_of_card_eq_two`: the ranking in a finite collection of problems implies Blackwell's
  if and only if some problem in the collection has the loss `min {c₁ y₁, c₂ y₂}` for some positive
  `c₁` and `c₂`.

## Implementation notes

As in the paper, the piecewise linear interpolant of a loss is a sum of binary losses, weighted by
its second differences.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Remark 4.
-/

@[expose] public section

open TopologicalSpace MathEconLib.Probability

namespace MathEconLib.Information

/-! ### Piecewise linear interpolation -/

/-- The function with a kink at `j + 1` that is zero at `0` and at `M + 1`. -/
private noncomputable def tent (M : ℕ) (j : ℕ) (a : ℝ) : ℝ :=
  min ((M - j : ℝ) * a) ((j + 1 : ℝ) * (M + 1 - a))

private lemma tent_of_le {M j : ℕ} {a : ℝ} (h : a ≤ j + 1) : tent M j a = (M - j) * a :=
  min_eq_left (by nlinarith)

private lemma tent_of_ge {M j : ℕ} {a : ℝ} (h : (j + 1 : ℝ) ≤ a) :
    tent M j a = (j + 1) * (M + 1 - a) :=
  min_eq_right (by nlinarith)

/-- The tents are linear between neighboring integers. -/
private lemma tent_interpolate {M j k : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    tent M j (k + θ) = (1 - θ) * tent M j k + θ * tent M j (k + 1) := by
  rcases le_or_gt k j with h | h
  · have h2 : (k : ℝ) ≤ j := by exact_mod_cast h
    rw [tent_of_le (by linarith), tent_of_le (by linarith), tent_of_le (by linarith)]
    ring
  · have h2 : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [tent_of_ge (by linarith), tent_of_ge (by linarith), tent_of_ge (by linarith)]
    ring

private lemma tent_second_difference {M j k : ℕ} :
    tent M j ((k : ℝ) + 2) + tent M j k - 2 * tent M j (k + 1)
      = if j = k then -(M + 1 : ℝ) else 0 := by
  rcases lt_trichotomy j k with h | rfl | h
  · have h2 : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [tent_of_ge (by linarith), tent_of_ge (by linarith), tent_of_ge (by linarith),
      ite_eq_right h.ne]
    ring
  · rw [tent_of_ge (by linarith), tent_of_le (by linarith), tent_of_le (by linarith),
      ite_eq_left rfl]
    ring
  · have h2 : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [tent_of_le (by linarith), tent_of_le (by linarith), tent_of_le (by linarith),
      ite_eq_right h.ne']
    ring

/-- A sequence that is zero at `0` and `M + 1` is the sum of the tents, weighted by its second
differences. -/
private theorem sum_tent_eq (M : ℕ) (Φ : ℕ → ℝ) (h0 : Φ 0 = 0) (h1 : Φ (M + 1) = 0) {k : ℕ}
    (hk : k ≤ M + 1) :
    ∑ j : Fin M, (2 * Φ (j + 1) - Φ j - Φ (j + 2)) / (M + 1) * tent M j k = Φ k := by
  have hM : (0 : ℝ) < M + 1 := by positivity
  set Ψ : ℕ → ℝ := fun k => ∑ j : Fin M,
    (2 * Φ (j + 1) - Φ j - Φ (j + 2)) / (M + 1) * tent M j k with hΨ
  let D : ℕ → ℝ := fun k => Ψ k - Φ k
  have hD0 : D 0 = 0 := by
    have : ∀ j : ℕ, tent M j (0 : ℕ) = 0 := fun j => by
      rw [tent_of_le (by push_cast; positivity)]; simp
    simp only [D, hΨ, this, h0, mul_zero, Finset.sum_const_zero, sub_zero]
  have hDM : D (M + 1) = 0 := by
    have : ∀ j : Fin M, tent M j ((M + 1 : ℕ) : ℝ) = 0 := fun j => by
      have h2 : ((j : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast j.2
      rw [tent_of_ge (by push_cast; linarith)]; push_cast; ring
    simp only [D, hΨ, this, h1, mul_zero, Finset.sum_const_zero, sub_zero]
  have hstep : ∀ k, k < M → D (k + 2) = 2 * D (k + 1) - D k := fun k hk => by
    have h2 : Ψ (k + 2) + Ψ k - 2 * Ψ (k + 1) = -(2 * Φ (k + 1) - Φ k - Φ (k + 2)) := by
      have h3 : ∀ j : Fin M, tent M j ((k + 2 : ℕ) : ℝ) + tent M j (k : ℝ)
          - 2 * tent M j ((k + 1 : ℕ) : ℝ) = if (j : ℕ) = k then -(M + 1 : ℝ) else 0 := fun j => by
        push_cast; exact tent_second_difference
      calc _ = ∑ j : Fin M, (2 * Φ (j + 1) - Φ j - Φ (j + 2)) / (M + 1)
            * (tent M j ((k + 2 : ℕ) : ℝ) + tent M j (k : ℝ) - 2 * tent M j ((k + 1 : ℕ) : ℝ)) := by
            simp only [hΨ, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by
            simp only [h3]
            rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin M) (fun j _ hj => by
              rw [ite_eq_right fun h => hj (Fin.ext h), mul_zero]) (by simp)]
            simp only [ite_true]
            field_simp
    simp only [D]; linarith
  have hlin : ∀ k, k ≤ M → D k = k * D 1 ∧ D (k + 1) = (k + 1) * D 1 := by
    intro k
    induction k with
    | zero => intro _; simp [hD0]
    | succ k ih =>
      intro hk
      obtain ⟨h2, h3⟩ := ih (by omega)
      refine ⟨by rw [h3]; push_cast; ring, ?_⟩
      rw [hstep k (by omega), h2, h3]; push_cast; ring
  have hD1 : D 1 = 0 := by
    have := (hlin M le_rfl).2
    rw [hDM] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hM.ne'
  have hDk : D k = 0 := by
    rcases k with _ | k
    · exact hD0
    · rw [(hlin k (by omega)).2, hD1, mul_zero]
  exact sub_eq_zero.1 hDk

/-! ### Losses with two states -/

universe u v w

variable {Ω : Type u} {A B : Type*} [Fintype Ω] [DecidableEq Ω]
  [TopologicalSpace A] [CompactSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [TopologicalSpace B] [CompactSpace B] [MetrizableSpace B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B]

open DecisionProblem

omit [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B] in
/-- With two states, every loss is a limit of sums of rescaled binary losses. -/
private theorem approximable_of_card_eq_two (h2 : Fintype.card Ω = 2) {i₀ : Ω}
    {d : DecisionProblem Ω A}
    [d.Continuous] {c : Ω → ℝ} (hc : ∀ i, 0 < c i) (hd : d.HasBinaryLoss {i₀} c)
    (g : DecisionProblem Ω B) [g.Continuous] :
    Approximable {d.toCompact} (Set.Ici 0) g.loss := by
  obtain ⟨i₁, hi⟩ : ∃ i₁, i₁ ≠ i₀ :=
    haveI : Nontrivial Ω := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    exists_ne i₀
  have huniv : (Finset.univ : Finset Ω) = {i₀, i₁} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_univ, h2, Finset.card_pair hi.symm]
  have hcompl : ({i₀} : Finset Ω)ᶜ = {i₁} := by
    ext i
    have : i ∈ (Finset.univ : Finset Ω) := Finset.mem_univ i
    rw [huniv] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    simp only [Finset.mem_compl, Finset.mem_singleton]
    constructor
    · exact fun h => this.resolve_left h
    · rintro rfl; exact hi
  have hall : ∀ i, i = i₀ ∨ i = i₁ := fun i => by
    have : i ∈ (Finset.univ : Finset Ω) := Finset.mem_univ i
    rw [huniv] at this
    simpa using this
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := g.exists_loss_lipschitz
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * C / ε)
  have hN : (0 : ℝ) < M + 1 := by positivity
  -- the values of the loss at the grid points `(k, M + 1 - k)`
  let p : ℝ → Ω → ℝ := fun a i => if i = i₀ then a else M + 1 - a
  let Φ : ℕ → ℝ := fun k => g.loss (p k)
  have hp0 : ∀ a, p a i₀ = a := fun a => by simp [p]
  have hp1 : ∀ a, p a i₁ = M + 1 - a := fun a => by simp [p, hi]
  have hΦ0 : Φ 0 = 0 := by
    obtain ⟨a, ha⟩ := g.optimalIn_nonempty i₁
    refine g.loss_eq_zero_of_common (a := a) (fun i => ?_) fun i h => ?_
    · rcases hall i with rfl | rfl
      · rw [hp0]; simp
      · rw [hp1]; push_cast; linarith
    · rcases hall i with rfl | rfl
      · rw [hp0] at h; simp at h
      · exact ha
  have hΦN : Φ (M + 1) = 0 := by
    obtain ⟨a, ha⟩ := g.optimalIn_nonempty i₀
    refine g.loss_eq_zero_of_common (a := a) (fun i => ?_) fun i h => ?_
    · rcases hall i with rfl | rfl
      · rw [hp0]; positivity
      · rw [hp1]; push_cast; linarith
    · rcases hall i with rfl | rfl
      · exact ha
      · rw [hp1] at h; push_cast at h; linarith
  -- the weights are nonnegative since the loss is concave
  have hw : ∀ j : Fin M, 0 ≤ (2 * Φ (j + 1) - Φ j - Φ (j + 2)) / (M + 1 : ℝ) := fun j => by
    refine div_nonneg ?_ hN.le
    have h3 := g.loss_add_le (p (j : ℕ)) (p ((j + 2 : ℕ) : ℝ))
    have h4 : p ((j : ℕ) : ℝ) + p ((j + 2 : ℕ) : ℝ) = (2 : ℝ) • p ((j + 1 : ℕ) : ℝ) := by
      ext i
      rcases hall i with rfl | rfl
      · simp only [Pi.add_apply, Pi.smul_apply, hp0, smul_eq_mul]; push_cast; ring
      · simp only [Pi.add_apply, Pi.smul_apply, hp1, smul_eq_mul]; push_cast; ring
    rw [h4, g.loss_smul (by norm_num)] at h3
    simp only [Φ]; linarith
  have hjM : ∀ j : Fin M, ((j : ℕ) : ℝ) + 1 ≤ M := fun j => by exact_mod_cast j.2
  let s : Fin M → Ω → ℝ := fun j i => if i = i₀ then (M - j : ℝ) / c i else (j + 1 : ℝ) / c i
  have hs : ∀ j i, 0 < s j i := fun j i => by
    simp only [s]
    split_ifs
    · exact div_pos (by linarith [hjM j]) (hc i)
    · exact div_pos (by positivity) (hc i)
  let ψ : (Ω → ℝ) → ℝ := fun y => ∑ j : Fin M, (2 * Φ (j + 1) - Φ j - Φ (j + 2)) / (M + 1 : ℝ)
    * d.loss fun i => s j i * y i
  have hψ : RescaledSum {d.toCompact} (Set.Ici 0) ψ :=
    ⟨Fin M, inferInstance, _, fun _ => d.toCompact, s, hw, fun _ => rfl, hs, fun _ => rfl⟩
  have hψp : ∀ a : ℝ, 0 ≤ a → a ≤ M + 1 → ψ (p a) = ∑ j : Fin M,
      (2 * Φ (j + 1) - Φ j - Φ (j + 2)) / (M + 1 : ℝ) * tent M j a := fun a ha0 ha1 => by
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    rw [hd _ fun i => mul_nonneg (hs j i).le (by
      rcases hall i with rfl | rfl
      · rwa [hp0]
      · rw [hp1]; linarith), hcompl, Finset.sum_singleton, Finset.sum_singleton, hp0, hp1, tent]
    have := (hc i₀).ne'
    have := (hc i₁).ne'
    simp only [s, ite_true, hi, ite_false]
    congr 1 <;> field_simp
  -- compare at a point of the line `y₀ + y₁ = M + 1`
  have hclose : ∀ a : ℝ, 0 ≤ a → a ≤ M + 1 → |ψ (p a) - g.loss (p a)| ≤ 2 * C := by
    intro a ha0 ha1
    have hlip : ∀ b : ℝ, |a - b| ≤ 1 → |g.loss (p b) - g.loss (p a)| ≤ 2 * C := fun b hb => by
      refine (hC _ _).trans ?_
      have : ∑ i, |p b i - p a i| = 2 * |a - b| := by
        rw [huniv, Finset.sum_pair hi.symm, hp0, hp0, hp1, hp1, abs_sub_comm b a,
          show (M + 1 - b - (M + 1 - a) : ℝ) = a - b by ring]
        ring
      rw [this]
      nlinarith
    rcases ha1.eq_or_lt with rfl | ha1
    · have h3 := sum_tent_eq M Φ hΦ0 hΦN le_rfl
      push_cast at h3
      rw [hψp _ ha0 le_rfl, h3]
      have : g.loss (p (M + 1)) = Φ (M + 1) := by simp only [Φ]; push_cast; rfl
      rw [this, sub_self, abs_zero]; positivity
    · set k := ⌊a⌋₊ with hk
      have hk1 : (k : ℝ) ≤ a := Nat.floor_le ha0
      have hk2 : a < k + 1 := Nat.lt_floor_add_one a
      have hkM : k ≤ M := by
        have : (k : ℝ) < M + 1 := hk1.trans_lt ha1
        exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
      set θ := a - k with hθ
      have e1 : ∑ j : Fin M, (2 * Φ (j + 1) - Φ j - Φ (j + 2)) / (M + 1 : ℝ) * tent M j a
          = (1 - θ) * Φ k + θ * Φ (k + 1) := by
        have h3 := sum_tent_eq M Φ hΦ0 hΦN (k := k) (by omega)
        have h4 := sum_tent_eq M Φ hΦ0 hΦN (k := k + 1) (by omega)
        push_cast at h4
        rw [← h3, ← h4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show a = k + θ by rw [hθ]; ring, tent_interpolate (by linarith) (by linarith)]
        ring
      have e2 := hlip k (by rw [abs_le]; constructor <;> linarith)
      have e3 := hlip (k + 1) (by rw [abs_le]; constructor <;> linarith)
      have e4 : g.loss (p (k + 1)) = Φ (k + 1) := by simp only [Φ]; push_cast; rfl
      rw [e4] at e3
      rw [hψp a ha0 ha1.le, e1, show (1 - θ) * Φ k + θ * Φ (k + 1) - g.loss (p a)
        = (1 - θ) * (Φ k - g.loss (p a)) + θ * (Φ (k + 1) - g.loss (p a)) by ring]
      have hθ0 : 0 ≤ θ := by linarith
      have hθ1 : 0 ≤ 1 - θ := by linarith
      calc _ ≤ (1 - θ) * |Φ k - g.loss (p a)| + θ * |Φ (k + 1) - g.loss (p a)| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hθ0, abs_of_nonneg hθ1]
        _ ≤ (1 - θ) * (2 * C) + θ * (2 * C) :=
            add_le_add (mul_le_mul_of_nonneg_left e2 hθ1) (mul_le_mul_of_nonneg_left e3 hθ0)
        _ = 2 * C := by ring
  refine ⟨ψ, hψ, fun y hy => ?_⟩
  set σ := y i₀ + y i₁ with hσ
  have hσ0 : 0 ≤ σ := add_nonneg (hy i₀).1 (hy i₁).1
  have hσ2 : σ ≤ 2 := by linarith [(hy i₀).2, (hy i₁).2]
  rcases hσ0.eq_or_lt with h0 | hσpos
  · have hy0 : y = 0 := by
      ext i
      have := (hy i₀).1
      have := (hy i₁).1
      rcases hall i with rfl | rfl <;> simp only [Pi.zero_apply] <;> linarith
    rw [hy0, hψ.apply_zero, g.loss_zero, sub_self, abs_zero]
    exact hε.le
  · set a := y i₀ * (M + 1) / σ with ha
    have ha0 : 0 ≤ a := div_nonneg (mul_nonneg (hy i₀).1 hN.le) hσ0
    have ha1 : a ≤ M + 1 := by
      rw [ha, div_le_iff₀ hσpos, mul_comm (M + 1 : ℝ)]
      exact mul_le_mul_of_nonneg_right (by linarith [(hy i₁).1]) hN.le
    have hya : y = (σ / (M + 1)) • p a := by
      ext i
      have hσ' := hσpos.ne'
      rcases hall i with rfl | rfl
      · rw [Pi.smul_apply, hp0, smul_eq_mul, ha]; field_simp
      · rw [Pi.smul_apply, hp1, smul_eq_mul, ha]
        field_simp
        rw [hσ]; ring
    have ht : 0 ≤ σ / (M + 1) := div_nonneg hσ0 hN.le
    rw [hya, hψ.apply_smul ht, g.loss_smul ht, ← mul_sub, abs_mul, abs_of_nonneg ht]
    calc _ ≤ 2 / (M + 1) * (2 * C) :=
          mul_le_mul (div_le_div_of_nonneg_right hσ2 hN.le) (hclose a ha0 ha1) (abs_nonneg _)
            (by positivity)
      _ = 4 * C / (M + 1) := by ring
      _ ≤ ε := by
          rw [div_le_iff₀ hN]
          rw [div_lt_iff₀ hε] at hM
          nlinarith

/-- A ranking in one binary loss with strictly positive stakes is a Blackwell comparison
when there are exactly two states. The signal spaces can lie in different universes. -/
theorem blackwellGE_of_rankGE_two_states {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {P : Experiment Ω X} {Q : Experiment Ω Y}
    (h2 : Fintype.card Ω = 2) {i₀ : Ω} {d : DecisionProblem Ω A} [d.Continuous]
    {c : Ω → ℝ} (hc : ∀ i, 0 < c i) (hd : d.HasBinaryLoss {i₀} c) (h : P ⪰[d] Q) :
    P ⪰ᴮ Q := by
  have : Nonempty Ω := ⟨i₀⟩
  exact blackwellGE_iff.2 fun g => rankGE_of_approximable_nonneg
    (approximable_of_card_eq_two h2 hc hd g.problem) fun d' hd' => by
      rw [Set.mem_singleton_iff.1 hd']; exact h

/-- **Remark 4, first paragraph.** With two states, the ranking in a finite collection of problems
implies Blackwell's if and only if the collection contains a problem with loss
`min {c₁ y₁, c₂ y₂}` for some positive `c₁` and `c₂`. -/
theorem blackwell_iff_of_card_eq_two (h2 : Fintype.card Ω = 2) (i₀ : Ω)
    {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} (h𝒟 : 𝒟.Finite) :
    (∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
      (∀ d ∈ 𝒟, P ⪰[d.problem] Q) → P ⪰ᴮ Q) ↔
      ∃ d ∈ 𝒟, ∃ c : Ω → ℝ, (∀ i, 0 < c i) ∧ d.problem.HasBinaryLoss {i₀} c := by
  have : Nonempty Ω := ⟨i₀⟩
  have : Nontrivial Ω := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  constructor
  · intro h
    obtain ⟨i₁, hi⟩ := exists_ne i₀
    by_contra hcon
    obtain ⟨m, n, P, Q, h1, h2⟩ := exists_finite_reversal_binary h𝒟
      (g := label fun i => decide (i ∈ ({i₀} : Finset Ω))) (by simp) (uniqueOptimal_label _)
      ⟨i₀, Finset.mem_singleton_self _⟩ ⟨i₁, by simpa using hi⟩
      (fun i j => by rw [sameCell_label, decide_eq_decide]) hcon
    have hP := P.blackwellEquiv_map MeasurableEquiv.ulift.{0, w}.symm
    have hQ := Q.blackwellEquiv_map MeasurableEquiv.ulift.{0, w}.symm
    have hB := h _ _ _ _ fun d hd => (hP.rankGE_iff hQ d.problem).1 (h1 d hd)
    exact h2 ((hP.rankGE_iff hQ _).2 (hB.rankGE _))
  · rintro ⟨d, hd, c, hc, hdc⟩ X Y _ _ _ _ P Q h
    exact blackwellGE_of_rankGE_two_states h2 hc hdc (h d hd)

end MathEconLib.Information
