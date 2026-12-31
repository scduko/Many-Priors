/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Ranking.Blackwell
public import EveryPrior.Ranking.Fan
public import EveryPrior.Ranking.Binary

/-!
# A given second experiment

## Main statements

* `exists_better_of_notMem_closure`: for a given finite `Q` and a target loss that is not a limit of
  sums of rescaled losses, a finite experiment `P` that is at least as valuable as `Q` in the given
  problems, but not in the target problem.

## Implementation notes

We apply minimax to distributions on a finite set of beliefs. Appendix B obtains the reversal by
refining the posteriors of `Q` within the regions of optimality and occasionally withholding the
signal.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Theorem 2(iii) and Appendix B.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Matrix MathEconLib.Probability

namespace MathEconLib.Information

open DecisionProblem (ofLoss loss_ofLoss_le exists_loss_ofLoss_eq)

universe u v

variable {Ω : Type u} [Fintype Ω]

/-- A sum of rescaled losses is zero at each unit vector. -/
private lemma RescaledSum.apply_single [DecidableEq Ω]
    {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} {C : Set ℝ} {ψ : (Ω → ℝ) → ℝ}
    (h : RescaledSum 𝒟 C ψ) (i : Ω) : ψ (Pi.single i 1) = 0 := by
  obtain ⟨K, _, c, d, s, -, -, hs, h⟩ := h
  rw [h]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨a, ha⟩ := (d k).problem.optimalIn_nonempty i
  rw [(d k).problem.loss_eq_zero_of_common (a := a) (fun j => ?_) fun j hj => ?_, mul_zero]
  · by_cases hij : j = i
    · subst hij; simpa using (hs k j).le
    · simp [hij]
  · by_cases hij : j = i
    · rwa [hij]
    · simp [hij] at hj

variable [Nonempty Ω]

section Step5

variable {κ X : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
  [MeasurableSpace X] {𝒟 : Set (CompactDecisionProblem.{u, v} Ω)} {Q : Experiment Ω X}
  {b : κ → FinDist Ω} {wt : κ → ℝ} {lam : κ → Ω → ℝ}

omit [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
/-- Value if the posterior has finitely many values `b k`, with probabilities `wt k`. -/
private lemma value_eq_sum_of_points {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    (hQ : ∀ f : (Ω → ℝ) → ℝ, Continuous f →
      ∫ β : FinDist Ω, f β ∂Q.signalDist = ∑ k, wt k * f (b k))
    (d : DecisionProblem Ω A) [d.Continuous] (π : FinDist Ω) :
    value d Q π = ∑ i, π i * d.bestPayoff i
      - Fintype.card Ω * ∑ k, wt k * d.loss fun i => π i * b k i := by
  rw [value_eq_sub_loss_signalDist, hQ (fun y => d.loss fun i => π i * y i)
    (d.continuous_loss.comp (by fun_prop))]

/-- **A given experiment.** The posteriors of `Q` are the interior points `b k`, with
probabilities `wt k`, and the form `lam k` is strictly smallest at `b k`. If the
minimum of the forms is not in the closed convex hull of the rescaled losses of problems in `𝒟`,
then some finite experiment `P` is at least as valuable as `Q` in every problem in `𝒟`, but is less
valuable than `Q` in the problem with one action for each form. -/
theorem exists_better_of_notMem_closure (hwt : ∀ k, 0 < wt k)
    (hQ : ∀ f : (Ω → ℝ) → ℝ, Continuous f →
      ∫ β : FinDist Ω, f β ∂Q.signalDist = ∑ k, wt k * f (b k))
    (hb : ∀ k i, 0 < b k i) (h0 : ∀ k i, 0 ≤ lam k i) (hz : ∀ i, ∃ k, lam k i = 0)
    (hlt : ∀ k j, j ≠ k → lam k ⬝ᵥ b k < lam j ⬝ᵥ b k)
    (h1 : 0 < (ofLoss lam).loss fun _ => 1)
    (hnot : (fun y : PosWeights Ω => (ofLoss lam).loss y.1
    / (ofLoss lam).loss fun _ => 1) ∉
      closure (convexHull ℝ (rescaledClass 𝒟))) :
    ∃ (n : ℕ) (P : Experiment Ω (Fin n)), (∀ d ∈ 𝒟, P ⪰[d.problem] Q) ∧
      value (ofLoss lam) P FinDist.uniform < value (ofLoss lam) Q FinDist.uniform := by
  classical
  let : TopologicalSpace κ := ⊥
  have : DiscreteTopology κ := ⟨rfl⟩
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  set L := (ofLoss lam).loss with hL
  set N := L fun _ => 1 with hN
  have hLc : Continuous L := (ofLoss lam).continuous_loss
  -- finitely many points at which sums of rescaled losses are not close to the target
  obtain ⟨T, ε, hε, hT⟩ : ∃ (T : Finset (PosWeights Ω)) (ε : ℝ), 0 < ε ∧
      ∀ ψ, RescaledSum 𝒟 (Set.Ici 0) ψ → ∃ y ∈ T, ε ≤ |ψ y.1 - L y.1| := by
    by_contra hcon
    push Not at hcon
    refine hnot (mem_closure_convexHull_of_close (div_self h1.ne') fun T ε hε => ?_)
    obtain ⟨ψ, hψ, h⟩ := hcon T (ε * N) (mul_pos hε h1)
    refine ⟨N⁻¹ • ψ, hψ.smul (fun c hc t ht => mul_nonneg ht hc) (inv_nonneg.2 h1.le),
      fun y hy => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, ← sub_div, abs_div, abs_of_pos h1,
      div_lt_iff₀ h1]
    exact h y hy
  -- the points `y`, normalized, together with the unit vectors
  have hσ : ∀ y : PosWeights Ω, 0 < ∑ i, y.1 i := fun y =>
    Finset.sum_pos (fun i _ => y.2 i) Finset.univ_nonempty
  let pt : T ⊕ Ω → FinDist Ω := Sum.elim
    (fun y => ⟨fun i => y.1.1 i / ∑ j, y.1.1 j, fun i => div_nonneg (y.1.2 i).le (hσ y.1).le, by
      rw [← Finset.sum_div, div_self (hσ y.1).ne']⟩) FinDist.pure
  -- points on the other side of `b k`, at which the form `k` is still smallest
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧
      (∀ k y i, 0 < ((b k : Ω → ℝ) + η • ((b k : Ω → ℝ) - pt y)) i) ∧
      ∀ k y j, j ≠ k → lam k ⬝ᵥ ((b k : Ω → ℝ) + η • ((b k : Ω → ℝ) - pt y))
        < lam j ⬝ᵥ ((b k : Ω → ℝ) + η • ((b k : Ω → ℝ) - pt y)) := by
    have e1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ k y i, 0 < ((b k : Ω → ℝ) + η • ((b k : Ω → ℝ) - pt y)) i :=
      eventually_all.2 fun k => eventually_all.2 fun y =>
        eventually_pos ⟨(b k : Ω → ℝ), hb k⟩ _
    have e2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ k y j, j ≠ k →
        lam k ⬝ᵥ ((b k : Ω → ℝ) + η • ((b k : Ω → ℝ) - pt y))
          < lam j ⬝ᵥ ((b k : Ω → ℝ) + η • ((b k : Ω → ℝ) - pt y)) :=
      eventually_all.2 fun k => eventually_all.2 fun y => eventually_all.2 fun j =>
        eventually_imp_distrib_left.2 fun hjk => eventually_dotProduct_lt (hlt k j hjk) _
    obtain ⟨η, ⟨e1, e2⟩, e3⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    exact ⟨η, e3, e1, e2⟩
  let z : κ × (T ⊕ Ω) → FinDist Ω := fun t =>
    ⟨(b t.1 : Ω → ℝ) + η • ((b t.1 : Ω → ℝ) - pt t.2), fun i => (hη1 t.1 t.2 i).le, by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [show ∑ i, (b t.1) i = 1 from (b t.1).2.2, show ∑ i, (pt t.2) i = 1 from (pt t.2).2.2]
      ring⟩
  let G : Type _ := κ ⊕ (T ⊕ Ω) ⊕ (κ × (T ⊕ Ω))
  let : MeasurableSpace G := ⊤
  let x : G → FinDist Ω := Sum.elim b (Sum.elim pt z)
  by_contra hcon
  push Not at hcon
  -- constants
  obtain ⟨k₀, hk₀⟩ := Finite.exists_min wt
  have hw0 := hwt k₀
  have hwsum : ∑ k, wt k = 1 := by
    have := hQ (fun _ => 1) continuous_const
    simpa using this.symm
  set c := (1 + η) / (η * wt k₀) with hc
  have hc0 : 0 < c := by positivity
  set t₀ := 1 + ∑ y ∈ T, ∑ i, y.1 i with ht₀
  have ht₀' : 0 < t₀ := by
    have : 0 ≤ ∑ y ∈ T, ∑ i, y.1 i := Finset.sum_nonneg fun y _ => (hσ y).le
    linarith
  set ε' := ε / (c * t₀) with hε'
  have hε'0 : 0 < ε' := by positivity
  -- the difference of the expectations of `ψ`
  let D : ((Ω → ℝ) → ℝ) → FinDist G → ℝ := fun ψ p =>
    ∑ g, p g * ψ (x g) - ∑ k, wt k * ψ (b k)
  have hD : ∀ (s t : ℝ) (ψ φ : (Ω → ℝ) → ℝ) (p : FinDist G),
      D (s • ψ + t • φ) p = s * D ψ p + t * D φ p := fun s t ψ φ p => by
    simp only [D, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib, mul_left_comm s, mul_left_comm t]
    ring
  let 𝒮 : Set ((Ω → ℝ) → ℝ) := {ψ | ∃ (a : Ω → ℝ) (S : (Ω → ℝ) → ℝ),
    RescaledSum 𝒟 (Set.Ici 0) S ∧ ψ = (fun y => a ⬝ᵥ y) + S}
  have h𝒮 : ∀ ψ ∈ 𝒮, ∀ φ ∈ 𝒮, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s • ψ + t • φ ∈ 𝒮 := by
    rintro _ ⟨a, S, hS, rfl⟩ _ ⟨a', S', hS', rfl⟩ s t hs ht
    refine ⟨s • a + t • a', s • S + t • S', (hS.smul (fun c hc t ht => mul_nonneg ht hc) hs).add
      (hS'.smul (fun c hc t ht => mul_nonneg ht hc) ht), ?_⟩
    ext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_dotProduct, smul_dotProduct]
    ring
  let Y : Set (FinDist G → ℝ) := {F | ∃ ψ ∈ 𝒮, F = fun p => D ψ p - D L p + ε'}
  have hYconv : Convex ℝ Y := by
    rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨φ, hφ, rfl⟩ s t hs ht hst
    refine ⟨s • ψ + t • φ, h𝒮 ψ hψ φ hφ s t hs ht, funext fun p => ?_⟩
    rw [hD]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (ε' - D L p) * hst
  have : Nonempty G := ⟨.inl k₀⟩
  have : Nonempty (FinDist G) := ⟨FinDist.pure (.inl k₀)⟩
  obtain ⟨_, ⟨ψ, ⟨a, S, hS, rfl⟩, rfl⟩, hpos⟩ := exists_forall_pos_of_forall_exists_pos hYconv
    (by
      rintro _ ⟨ψ, -, rfl⟩
      have : ∀ ψ : (Ω → ℝ) → ℝ, Continuous fun p : FinDist G => D ψ p := fun ψ =>
        (continuous_finsetSum _ fun g _ =>
          (FinDist.continuous_apply g).mul continuous_const).sub
          continuous_const
      exact ((this _).sub (this _)).add continuous_const)
    (by
      intro p₁ p₂ t ht0 ht1
      refine ⟨⟨fun g => (1 - t) * p₁ g + t * p₂ g, fun g => add_nonneg
        (mul_nonneg (by linarith) (p₁.2.1 g)) (mul_nonneg ht0 (p₂.2.1 g)), ?_⟩, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          show ∑ g, p₁ g = 1 from p₁.2.2, show ∑ g, p₂ g = 1 from p₂.2.2]
        ring
      · rintro _ ⟨ψ, -, rfl⟩
        have : ∀ ψ : (Ω → ℝ) → ℝ, ∑ g, ((1 - t) * p₁ g + t * p₂ g) * ψ (x g)
            = (1 - t) * ∑ g, p₁ g * ψ (x g) + t * ∑ g, p₂ g * ψ (x g) := fun ψ => by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun g _ => by ring
        change ∑ g, ((1 - t) * p₁ g + t * p₂ g) * ψ (x g) - _
          - (∑ g, ((1 - t) * p₁ g + t * p₂ g) * L (x g) - _) + ε' = _
        rw [this, this]
        simp only [D]
        ring)
    (by
      -- a distribution that violates the conclusion is an experiment to which `hcon` applies
      intro p
      by_contra hno
      push Not at hno
      have hno : ∀ ψ ∈ 𝒮, D ψ p ≤ D L p - ε' := fun ψ hψ => by
        have := hno _ ⟨ψ, hψ, rfl⟩
        linarith
      have hzero : (0 : (Ω → ℝ) → ℝ) ∈ 𝒮 := ⟨0, 0, RescaledSum.zero, by ext; simp⟩
      have hcone : ∀ ψ ∈ 𝒮, D ψ p ≤ 0 := fun ψ hψ => by
        by_contra hlt'
        push Not at hlt'
        obtain ⟨t, ht⟩ := exists_nat_gt ((D L p - ε') / D ψ p)
        have h2 := hno _ (h𝒮 ψ hψ 0 hzero t 0 (Nat.cast_nonneg t) le_rfl)
        rw [hD, zero_mul, add_zero] at h2
        rw [div_lt_iff₀ hlt'] at ht
        linarith
      have hmean : ∀ i, ∑ g, p g * x g i = 1 / Fintype.card Ω := fun i => by
        have h2 : ∀ a : Ω → ℝ, D (fun y => a ⬝ᵥ y) p ≤ 0 := fun a =>
          hcone _ ⟨a, 0, RescaledSum.zero, by simp⟩
        have h3 := h2 (Pi.single i 1)
        have h4 := h2 (-Pi.single i 1)
        simp only [D, neg_dotProduct, single_one_dotProduct, mul_neg, Finset.sum_neg_distrib]
          at h3 h4
        rw [← integral_signalDist Q i, hQ (fun y => y i) (continuous_apply i)]
        linarith
      obtain ⟨P, hP⟩ :=
        (Experiment.ofPoints p p.2.1 x hmean).exists_blackwellEquiv_fin
      have hrank : ∀ d ∈ 𝒟, P ⪰[d.problem] Q := fun d hd π hπ => by
        rw [← hP.value_eq, Experiment.value_ofPoints (p := ⇑p) p.2.1 hmean,
          value_eq_sum_of_points hQ]
        have h2 := hcone (fun y => 1 * d.problem.loss fun i => π i * y i)
          ⟨0, _, RescaledSum.single hd (Set.mem_Ici.2 zero_le_one) hπ, by ext; simp⟩
        simp only [D, one_mul] at h2
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) hn.le) _
      have h2 := hcon _ P hrank
      rw [← hP.value_eq, Experiment.value_ofPoints (p := ⇑p) p.2.1 hmean,
          value_eq_sum_of_points hQ] at h2
      have h3 : ∀ y : FinDist Ω, (ofLoss lam).loss (fun i =>
          (FinDist.uniform : FinDist Ω) i * y i) = (Fintype.card Ω : ℝ)⁻¹ * L y := fun y => by
        rw [hL, ← (ofLoss lam).loss_smul (inv_nonneg.2 hn.le)]
        refine congrArg (ofLoss lam).loss (funext fun i => ?_)
        rw [FinDist.uniform_apply]; rfl
      simp only [h3, mul_left_comm _ ((Fintype.card Ω : ℝ)⁻¹), ← Finset.mul_sum] at h2
      have h4 : D L p ≤ 0 := by
        simp only [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul] at h2
        simp only [D]; linarith
      have h5 := hno 0 hzero
      have h6 : D 0 p = 0 := by simp [D]
      linarith)
  -- subtract a multiple of the sum of the coordinates, so that `ψ ≥ L` on `G`
  set A := ∑ k, wt k * (a ⬝ᵥ b k + S (b k) - L (b k)) - ε' with hA
  have hE : ∀ g, A < a ⬝ᵥ x g + S (x g) - L (x g) := fun g => by
    have h2 := hpos (FinDist.pure g)
    have h3 : ∀ φ : (Ω → ℝ) → ℝ, ∑ g', (FinDist.pure g : FinDist G) g' * φ (x g') = φ (x g) :=
      fun φ => by simp [FinDist.pure_apply]
    simp only [D] at h2
    rw [h3, h3] at h2
    simp only [Pi.add_apply] at h2
    simp only [hA, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hEb : ∀ k, a ⬝ᵥ b k + S (b k) - L (b k) - A ≤ ε' / wt k₀ := fun k => by
    have h2 : ∑ k, wt k * (a ⬝ᵥ b k + S (b k) - L (b k) - A) = ε' := by
      simp only [mul_sub _ _ A, Finset.sum_sub_distrib, ← Finset.sum_mul, hwsum, one_mul]
      linarith
    have h3 : wt k * (a ⬝ᵥ b k + S (b k) - L (b k) - A) ≤ ε' := by
      rw [← h2]
      exact Finset.single_le_sum
        (f := fun k => wt k * (a ⬝ᵥ b k + S (b k) - L (b k) - A))
        (fun k _ => mul_nonneg (hwt k).le (sub_nonneg.2 (hE (.inl k)).le)) (Finset.mem_univ k)
    rw [le_div_iff₀ hw0, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hk₀ k) (sub_nonneg.2 (hE (.inl k)).le)).trans h3
  -- the function is close to `L` at the points `pt y`
  have hEy : ∀ y, a ⬝ᵥ pt y + S (pt y) - L (pt y) - A ≤ c * ε' := fun y => by
    obtain ⟨k, hk⟩ := exists_loss_ofLoss_eq h0 hz (pt y)
    have hk' : L (pt y) = lam k ⬝ᵥ pt y := hk
    -- `(1 + η) b k = z + η y`
    have h2 : (1 + η) • (b k : Ω → ℝ) = (z (k, y) : Ω → ℝ) + η • (pt y : Ω → ℝ) := by
      change _ = ((b k : Ω → ℝ) + η • ((b k : Ω → ℝ) - pt y)) + η • (pt y : Ω → ℝ)
      rw [smul_sub, add_smul, one_smul]; abel
    have h3 : S (z (k, y)) + η * S (pt y) ≤ (1 + η) * S (b k) := by
      rw [← hS.apply_smul hη.le, ← hS.apply_smul (by positivity : 0 ≤ 1 + η), h2]
      exact hS.add_le _ _
    have h4 : a ⬝ᵥ z (k, y) + η * (a ⬝ᵥ pt y) = (1 + η) * (a ⬝ᵥ b k) := by
      have := congrArg (fun f => a ⬝ᵥ f) h2
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
      exact this.symm
    have h5 : lam k ⬝ᵥ z (k, y) + η * (lam k ⬝ᵥ pt y) = (1 + η) * (lam k ⬝ᵥ b k) := by
      have := congrArg (fun f => lam k ⬝ᵥ f) h2
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
      exact this.symm
    have h6 : L (z (k, y)) = lam k ⬝ᵥ z (k, y) := by
      obtain ⟨j, hj⟩ := exists_loss_ofLoss_eq h0 hz (z (k, y))
      by_cases hjk : j = k
      · subst hjk; exact hj
      · exact absurd (loss_ofLoss_le h0 hz (z (k, y)) k)
          (not_le.2 ((hη2 k y j hjk).trans_eq hj.symm))
    have h7 : L (b k) ≤ lam k ⬝ᵥ b k := loss_ofLoss_le h0 hz _ k
    have h8 := hE (.inr (.inr (k, y)))
    change A < a ⬝ᵥ z (k, y) + S (z (k, y)) - L (z (k, y)) at h8
    have h9 := hEb k
    have h7' : lam k ⬝ᵥ b k = L (b k) := by
      obtain ⟨j, hj⟩ := exists_loss_ofLoss_eq h0 hz (b k)
      by_cases hjk : j = k
      · subst hjk; exact hj.symm
      · exact absurd h7 (not_le.2 ((hlt k j hjk).trans_eq hj.symm))
    have h10 : η * (a ⬝ᵥ pt y + S (pt y) - L (pt y) - A) ≤ (1 + η) * (ε' / wt k₀) := by
      calc _ ≤ (1 + η) * (a ⬝ᵥ b k + S (b k) - L (b k) - A) := by
            rw [hk', ← h7']
            nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h9 (by positivity)
    calc _ = η * (a ⬝ᵥ pt y + S (pt y) - L (pt y) - A) / η := by field_simp
      _ ≤ (1 + η) * (ε' / wt k₀) / η := div_le_div_of_nonneg_right h10 hη.le
      _ = c * ε' := by rw [hc]; field_simp
  -- so its linear part is small
  have hai : ∀ i, 0 < a i - A ∧ a i - A ≤ c * ε' := fun i => by
    have hpure : ((FinDist.pure i : FinDist Ω) : Ω → ℝ) = Pi.single i 1 := by
      ext j; simp [FinDist.pure_apply, Pi.single_apply, eq_comm]
    have h2 : S (Pi.single i 1) = 0 := hS.apply_single i
    have h3 : L (Pi.single i 1) = 0 := by
      have := (RescaledSum.single (𝒟 := {(ofLoss lam).toCompact}) (C := Set.univ)
        (c := 1) rfl trivial
        (s := fun _ => 1) fun _ => one_pos).apply_single i
      simp only [one_mul] at this
      exact this
    have h4 := hE (.inr (.inl (.inr i)))
    have h5 := hEy (.inr i)
    change A < a ⬝ᵥ (FinDist.pure i : FinDist Ω) + S (FinDist.pure i : FinDist Ω)
      - L (FinDist.pure i : FinDist Ω) at h4
    change a ⬝ᵥ (FinDist.pure i : FinDist Ω) + S (FinDist.pure i : FinDist Ω)
      - L (FinDist.pure i : FinDist Ω) - A ≤ _ at h5
    rw [hpure, h2, h3, dotProduct_single_one] at h4 h5
    exact ⟨by linarith, by linarith⟩
  -- so `S` is close to `L` at all points in `T`
  obtain ⟨y, hyT, hy⟩ := hT S hS
  have h2 := hE (.inr (.inl (.inl ⟨y, hyT⟩)))
  have h3 := hEy (.inl ⟨y, hyT⟩)
  set q := pt (.inl ⟨y, hyT⟩) with hq
  change A < a ⬝ᵥ q + S q - L q at h2
  have h4 : a ⬝ᵥ q - A = ∑ i, (a i - A) * q i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show ∑ i, q i = 1 from q.2.2, mul_one]; rfl
  have h5 : 0 ≤ a ⬝ᵥ q - A := by
    rw [h4]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hai i).1.le (q.2.1 i)
  have h6 : a ⬝ᵥ q - A ≤ c * ε' := by
    rw [h4]
    calc _ ≤ ∑ i, c * ε' * q i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hai i).2 (q.2.1 i)
      _ = _ := by rw [← Finset.mul_sum, show ∑ i, q i = 1 from q.2.2, mul_one]
  have h7 : |S q - L q| ≤ c * ε' := abs_le.2 ⟨by linarith, by linarith⟩
  have h8 : y.1 = (∑ i, y.1 i) • (q : Ω → ℝ) := by
    ext i
    change y.1 i = (∑ j, y.1 j) * (y.1 i / ∑ j, y.1 j)
    rw [mul_div_cancel₀ _ (hσ y).ne']
  have h9 : ∑ i, y.1 i < t₀ := by
    have : ∑ i, y.1 i ≤ ∑ y ∈ T, ∑ i, y.1 i :=
      Finset.single_le_sum (f := fun y : PosWeights Ω => ∑ i, y.1 i) (fun y _ => (hσ y).le) hyT
    linarith
  have h10 : |S y.1 - L y.1| < ε := by
    rw [h8, hS.apply_smul (hσ y).le, hL, (ofLoss lam).loss_smul (hσ y).le, ← mul_sub, abs_mul,
      abs_of_pos (hσ y)]
    calc _ ≤ (∑ i, y.1 i) * (c * ε') := mul_le_mul_of_nonneg_left h7 (hσ y).le
      _ < t₀ * (c * ε') := mul_lt_mul_of_pos_right h9 (mul_pos hc0 hε'0)
      _ = ε := by rw [hε']; field_simp
  exact absurd hy (not_le.2 h10)

end Step5

end MathEconLib.Information
