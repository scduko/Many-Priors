/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Ranking.Limits
public import EveryPrior.Experiment.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The target loss

Let `b^m` and `b^k` for `k : κ` be finitely many distinct interior points of the simplex, with
three or more states. We construct one linear form for each of these points such that

* the form of a point is strictly smallest there,
* after subtracting the coordinate minima and normalizing at the all-ones vector, the minimum
  of the forms is an extreme point of the normalized superadditive functions, since neighboring
  forms meet in enough facets (`Rigid`), and
* the minimum is not a rescaled loss of any problem in a given finite set.

The forms for `k : κ` are a fan around a point `o` near `b^m`. They are ordered by the ratio
`w/v` of two linear forms that vanish at `o`. The form for `b^m` is `M (v - τ)` for a large `M`.

## Main statements

* `exists_target`: the construction described above.

## Implementation notes

Appendix B uses `r_k^2 v - 2 r_k w` for the first forms and `M v - 1` for the last one. Here we
choose the ratios at which consecutive forms cross. Both arguments vary the last slope.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Appendix B, Step 1.
-/

open Filter Topology Matrix MathEconLib.Probability

namespace MathEconLib.Information

open DecisionProblem (ofLoss loss_ofLoss_le exists_loss_ofLoss_eq)

variable {Ω : Type*} [Fintype Ω]

namespace Fan

/-! ### Generic choices -/

lemma eventually_add_mul_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), a + δ * b ≠ 0 := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := h.resolve_right (not_not.2 hb)
    simp [hb, ha]
  · have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≠ -a / b := by
      by_cases hc : -a / b = 0
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        rw [hc]; exact hδ.ne'
      · exact nhdsWithin_le_nhds (eventually_ne_nhds (Ne.symm hc))
    filter_upwards [h1] with δ hδ h0
    exact hδ (by field_simp; linarith)

/-- If each of finitely many linear conditions can be avoided, then all can be avoided at once. -/
lemma exists_generic (o : Ω → ℝ) {ι : Type*} [Finite ι] (x : ι → Ω → ℝ)
    (h : ∀ t, ∃ w : Ω → ℝ, w ⬝ᵥ o = 0 ∧ w ⬝ᵥ x t ≠ 0) :
    ∃ w : Ω → ℝ, w ⬝ᵥ o = 0 ∧ ∀ t, w ⬝ᵥ x t ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, ∃ w : Ω → ℝ, w ⬝ᵥ o = 0 ∧ ∀ t ∈ s, w ⬝ᵥ x t ≠ 0 by
    simpa using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s _ ih =>
    obtain ⟨w, hw, hws⟩ := ih
    obtain ⟨w', hw', hwa⟩ := h a
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ insert a s, w ⬝ᵥ x t + δ * (w' ⬝ᵥ x t) ≠ 0 := by
      rw [eventually_all_finset]
      intro t ht
      refine eventually_add_mul_ne_zero ?_
      rcases Finset.mem_insert.1 ht with rfl | ht
      exacts [.inr hwa, .inl (hws t ht)]
    obtain ⟨δ, hδ⟩ := h1.exists
    refine ⟨w + δ • w', by simp [add_dotProduct, hw, hw'], fun t ht => ?_⟩
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    exact hδ t ht

/-- With three or more states, some nonzero linear form vanishes at two given vectors. -/
lemma exists_form_vanishing (hn : 3 ≤ Fintype.card Ω) (p q : Ω → ℝ) :
    ∃ f : Ω → ℝ, f ≠ 0 ∧ f ⬝ᵥ p = 0 ∧ f ⬝ᵥ q = 0 := by
  let φ : (Ω → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun f => ![f ⬝ᵥ p, f ⬝ᵥ q]
      map_add' := fun f g => by ext i; fin_cases i <;> simp [add_dotProduct]
      map_smul' := fun t f => by ext i; fin_cases i <;> simp [smul_dotProduct] }
  have h1 : LinearMap.ker φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega)
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  have h2 : ![f ⬝ᵥ p, f ⬝ᵥ q] = 0 := hf
  exact ⟨f, hf0, by simpa using congrFun h2 0, by simpa using congrFun h2 1⟩

/-! ### Choosing `o`, `v`, `w` and `τ` -/

variable {κ : Type*}

/-- The linear forms `v` and `w`, the point `o` and the threshold `τ` used in this construction. -/
structure Frame (b : Option κ → PosWeights Ω) (o : PosWeights Ω) (v w : Ω → ℝ) (τ : ℝ) :
    Prop where
  v_o : v ⬝ᵥ o.1 = 0
  w_o : w ⬝ᵥ o.1 = 0
  tau_pos : 0 < τ
  lt_tau : v ⬝ᵥ (b none).1 < τ
  tau_lt : ∀ k, τ < v ⬝ᵥ (b (some k)).1
  tau_ne : ∀ i, v i ≠ τ
  inj : ∀ j k, j ≠ k → w ⬝ᵥ (b (some j)).1 / v ⬝ᵥ (b (some j)).1
    ≠ w ⬝ᵥ (b (some k)).1 / v ⬝ᵥ (b (some k)).1

theorem exists_frame [Finite κ] (hn : 3 ≤ Fintype.card Ω) {b : Option κ → PosWeights Ω}
    (hinj : Function.Injective b) (hsum : ∀ k, ∑ i, (b k).1 i = 1)
    (hmax : ∀ k, (b (some k)).1 ⬝ᵥ (b (some k)).1 ≤ (b none).1 ⬝ᵥ (b none).1) :
    ∃ o v w τ, Frame b o v w τ := by
  classical
  have := Fintype.ofFinite κ
  have : Nonempty Ω := Fintype.card_pos_iff.1 (by omega)
  set c := (b none).1 ⬝ᵥ (b none).1 with hc
  -- an affine function that vanishes at `b^m` and is positive at the other points
  let v₀ : Ω → ℝ := fun i => c - (b none).1 i
  have hv₀ : ∀ y : Ω → ℝ, v₀ ⬝ᵥ y = c * ∑ i, y i - (b none).1 ⬝ᵥ y := fun y => by
    simp only [v₀, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have hv₀m : v₀ ⬝ᵥ (b none).1 = 0 := by rw [hv₀, hsum, mul_one, hc, sub_self]
  have hv₀k : ∀ k, 0 < v₀ ⬝ᵥ (b (some k)).1 := fun k => by
    rw [hv₀, hsum, mul_one]
    have hne : (b none).1 - (b (some k)).1 ≠ 0 := fun h => by
      have := hinj (Subtype.ext (sub_eq_zero.1 h))
      exact absurd this (by simp)
    have h1 : 0 < ((b none).1 - (b (some k)).1) ⬝ᵥ ((b none).1 - (b (some k)).1) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        fun h => hne (dotProduct_self_eq_zero.1 h.symm)
    simp only [sub_dotProduct, dotProduct_sub] at h1
    have h2 : (b (some k)).1 ⬝ᵥ (b none).1 = (b none).1 ⬝ᵥ (b (some k)).1 := dotProduct_comm _ _
    have h3 := hmax k
    linarith
  obtain ⟨μ, hμ, hμk⟩ : ∃ μ > 0, ∀ k, μ ≤ v₀ ⬝ᵥ (b (some k)).1 := by
    rcases isEmpty_or_nonempty κ with h | h
    · exact ⟨1, one_pos, fun k => h.elim k⟩
    · obtain ⟨k₀, hk₀⟩ := Finite.exists_min fun k => v₀ ⬝ᵥ (b (some k)).1
      exact ⟨_, hv₀k k₀, hk₀⟩
  -- a point `o` close to `b^m` that is not in the span of two of the other points
  choose f hf0 hf1 hf2 using fun t : κ × κ =>
    exists_form_vanishing hn (b (some t.1)).1 (b (some t.2)).1
  obtain ⟨x, -, hx⟩ := exists_generic (0 : Ω → ℝ) f fun t =>
    ⟨f t, by simp, fun h => hf0 t (dotProduct_self_eq_zero.1 h)⟩
  have hox : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t, f t ⬝ᵥ ((b none).1 + δ • x) ≠ 0 := by
    rw [eventually_all]
    intro t
    filter_upwards [eventually_add_mul_ne_zero (a := f t ⬝ᵥ (b none).1)
      (.inr (by rw [dotProduct_comm]; exact hx t) : _ ∨ f t ⬝ᵥ x ≠ 0)] with δ hδ
    rwa [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hoρ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      |v₀ ⬝ᵥ ((b none).1 + δ • x) / ∑ i, ((b none).1 + δ • x) i| < μ / 4 := by
    have hcont : ContinuousAt (fun δ : ℝ =>
        |v₀ ⬝ᵥ ((b none).1 + δ • x) / ∑ i, ((b none).1 + δ • x) i|) 0 := by
      refine ContinuousAt.abs (ContinuousAt.div ?_ ?_ (by simp [hsum]))
      · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; fun_prop
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    refine nhdsWithin_le_nhds (hcont.eventually_lt continuousAt_const ?_)
    simp only [zero_smul, add_zero, hv₀m, zero_div, abs_zero]
    positivity
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := (hox.and hoρ |>.and (eventually_pos (b none) x)).exists
  let o : PosWeights Ω := ⟨(b none).1 + δ • x, h3⟩
  set ρ := v₀ ⬝ᵥ o.1 / ∑ i, o.1 i with hρ
  have hσ : 0 < ∑ i, o.1 i := Finset.sum_pos (fun i _ => o.2 i) Finset.univ_nonempty
  have hρ' : |ρ| < μ / 4 := h2
  obtain ⟨hρ1, hρ2⟩ := abs_lt.1 hρ'
  let v : Ω → ℝ := fun i => v₀ i - ρ
  have hv : ∀ y : Ω → ℝ, v ⬝ᵥ y = v₀ ⬝ᵥ y - ρ * ∑ i, y i := fun y => by
    simp only [v, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have hvo : v ⬝ᵥ o.1 = 0 := by rw [hv, hρ, div_mul_cancel₀ _ hσ.ne', sub_self]
  have hvk : ∀ k, 3 * μ / 4 ≤ v ⬝ᵥ (b (some k)).1 := fun k => by
    rw [hv, hsum, mul_one]; linarith [hμk k]
  obtain ⟨τ, hτ, hτv⟩ := (Set.Ioo_infinite
    (show μ / 4 < 3 * μ / 4 by linarith)).exists_notMem_finite (Set.finite_range v)
  have hvpos : ∀ k, 0 < v ⬝ᵥ (b (some k)).1 := fun k => by linarith [hvk k]
  -- a linear form that vanishes at `o` and separates the ratios
  obtain ⟨w, hwo, hw⟩ := exists_generic o.1 (ι := {t : κ × κ // t.1 ≠ t.2})
    (fun t => (v ⬝ᵥ (b (some t.1.1)).1)⁻¹ • (b (some t.1.1)).1
      - (v ⬝ᵥ (b (some t.1.2)).1)⁻¹ • (b (some t.1.2)).1) (by
    rintro ⟨⟨j, k⟩, hjk⟩
    by_contra hcon
    push Not at hcon
    have hjk' : j ≠ k := hjk
    have ho0 : o.1 ≠ 0 := fun h => by
      rw [h] at hσ; simp at hσ
    obtain ⟨γ, hγ⟩ := exists_eq_smul_of_ker ho0 fun x' hx' => by
      rw [dotProduct_comm]
      exact hcon x' (by rw [dotProduct_comm]; exact hx')
    have h4 : γ = 0 := by
      have h5 := congrArg (fun y => f (j, k) ⬝ᵥ y) hγ
      simp only [dotProduct_sub, dotProduct_smul, hf1 (j, k), hf2 (j, k), smul_eq_mul, mul_zero,
        sub_zero] at h5
      exact (mul_eq_zero.1 h5.symm).resolve_right (h1 (j, k))
    rw [h4, zero_smul, sub_eq_zero] at hγ
    have h6 : (v ⬝ᵥ (b (some j)).1)⁻¹ = (v ⬝ᵥ (b (some k)).1)⁻¹ := by
      have h7 := congrArg (fun y : Ω → ℝ => ∑ i, y i) hγ
      simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] using h7
    rw [h6] at hγ
    have h8 := smul_right_injective _ (inv_ne_zero (hvpos k).ne') hγ
    exact hjk' (Option.some_injective _ (hinj (Subtype.ext h8))))
  refine ⟨o, v, w, τ, hvo, hwo, by linarith [hτ.1], ?_, fun k => by linarith [hτ.2, hvk k],
    fun i h => hτv ⟨i, h⟩, fun j k hjk h => hw ⟨(j, k), hjk⟩ ?_⟩
  · rw [hv, hv₀m, hsum]; linarith [hτ.1]
  · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, inv_mul_eq_div,
      inv_mul_eq_div, h, sub_self]

/-! ### The fan -/

section Forms

variable [Fintype κ] {b : Option κ → PosWeights Ω} {o : PosWeights Ω} {v w : Ω → ℝ} {τ ε : ℝ}
  {r : κ → ℝ}

open Classical in
/-- The linear forms of the fan. For each `j` with a smaller ratio than `k` we add the form
`(r j + ε) v - w`, which is negative if and only if `w / v` exceeds `r j + ε` (for `v > 0`). -/
noncomputable def fan (v w : Ω → ℝ) (r : κ → ℝ) (ε : ℝ) (k : κ) : Ω → ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => r j < r k), ((r j + ε) • v - w)

open Classical in
lemma fan_dotProduct_sub (y : Ω → ℝ) {k k' : κ} (h : r k ≤ r k') :
    fan v w r ε k' ⬝ᵥ y - fan v w r ε k ⬝ᵥ y
      = ∑ j ∈ Finset.univ.filter (fun j => r k ≤ r j ∧ r j < r k'),
        ((r j + ε) * (v ⬝ᵥ y) - w ⬝ᵥ y) := by
  have h1 : ∀ k, fan v w r ε k ⬝ᵥ y = ∑ j ∈ Finset.univ.filter (fun j => r j < r k),
      ((r j + ε) * (v ⬝ᵥ y) - w ⬝ᵥ y) := fun k => by
    rw [fan, sum_dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [h1, h1, sub_eq_iff_eq_add, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_union, Finset.mem_filter_univ]
    grind
  · rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [Finset.mem_filter_univ] at hj hj'
    linarith [hj.1]

/-- Where `w / v = r k`, the form `k` is strictly smaller than the other forms of the fan. -/
lemma fan_lt (hε : 0 < ε) (hgap : ∀ j k, r j < r k → r j + ε < r k)
    (hr : Function.Injective r)
    {y : Ω → ℝ} {k j : κ} (hv : 0 < v ⬝ᵥ y) (hw : w ⬝ᵥ y = r k * (v ⬝ᵥ y)) (hjk : j ≠ k) :
    fan v w r ε k ⬝ᵥ y < fan v w r ε j ⬝ᵥ y := by
  classical
  rcases lt_or_gt_of_ne (hr.ne hjk) with h | h
  · rw [← sub_neg, fan_dotProduct_sub y h.le]
    refine Finset.sum_neg (fun l hl => ?_) ⟨j, by simp [h]⟩
    rw [hw, ← sub_mul]
    exact mul_neg_of_neg_of_pos (by linarith [hgap l k (Finset.mem_filter.1 hl).2.2]) hv
  · rw [← sub_pos, fan_dotProduct_sub y h.le]
    refine Finset.sum_pos (fun l hl => ?_) ⟨k, by simp [h]⟩
    rw [hw, ← sub_mul]
    exact mul_pos (by linarith [(Finset.mem_filter.1 hl).2.1]) hv

/-- Where `w / v = r k + ε`, the form `k` and the form `k'` with the next larger ratio are equal and
strictly smaller than the other forms of the fan. -/
lemma fan_facet (hr : Function.Injective r) {y : Ω → ℝ} {k k' : κ} (hv : 0 < v ⬝ᵥ y)
    (hw : w ⬝ᵥ y = (r k + ε) * (v ⬝ᵥ y)) (hkk' : r k < r k')
    (hnext : ∀ j, r k < r j → r k' ≤ r j) :
    fan v w r ε k ⬝ᵥ y = fan v w r ε k' ⬝ᵥ y ∧
      ∀ j, j ≠ k → j ≠ k' → fan v w r ε k ⬝ᵥ y < fan v w r ε j ⬝ᵥ y := by
  classical
  constructor
  · rw [eq_comm, ← sub_eq_zero, fan_dotProduct_sub y hkk'.le]
    refine Finset.sum_eq_zero fun l hl => ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hl).2
    have h3 : r l = r k := by
      by_contra hne
      exact absurd (hnext l (lt_of_le_of_ne h1 (Ne.symm hne))) (not_le.2 h2)
    rw [h3, hw, sub_self]
  · intro j hj hj'
    rcases lt_or_gt_of_ne (hr.ne hj) with h | h
    · rw [← sub_neg, fan_dotProduct_sub y h.le]
      refine Finset.sum_neg (fun l hl => ?_) ⟨j, by simp [h]⟩
      rw [hw, ← sub_mul]
      exact mul_neg_of_neg_of_pos (by linarith [(Finset.mem_filter.1 hl).2.2]) hv
    · have h1 : r k' < r j := lt_of_le_of_ne (hnext j h) (hr.ne hj').symm
      rw [← sub_pos, fan_dotProduct_sub y h.le]
      refine Finset.sum_pos' (fun l hl => ?_) ⟨k', by simp [h1, hkk'.le], ?_⟩
      · rw [hw, ← sub_mul]
        exact mul_nonneg (by linarith [(Finset.mem_filter.1 hl).2.1]) hv.le
      · rw [hw, ← sub_mul]
        exact mul_pos (by linarith) hv

/-- All forms: the fan, and the steep form `M (v - τ)`. -/
noncomputable def fanForms (v w : Ω → ℝ) (r : κ → ℝ) (ε τ M : ℝ) : Option κ → Ω → ℝ
  | some k => fan v w r ε k
  | none => fun i => M * (v i - τ)

lemma fanForms_none (y : Ω → ℝ) (M : ℝ) :
    fanForms v w r ε τ M none ⬝ᵥ y = M * (v ⬝ᵥ y - τ * ∑ i, y i) := by
  simp only [fanForms, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A point at which the ratio is `r k + ε`, between `b^k` and `b^k'`. -/
noncomputable def ridge (b : Option κ → PosWeights Ω) (v : Ω → ℝ) (r : κ → ℝ) (ε : ℝ)
    (k k' : κ) : Ω → ℝ :=
  ((1 - ε / (r k' - r k)) / (v ⬝ᵥ (b (some k)).1)) • (b (some k)).1
    + ((ε / (r k' - r k)) / (v ⬝ᵥ (b (some k')).1)) • (b (some k')).1

/-- The conditions on the size of `M`. -/
structure Steep (b : Option κ → PosWeights Ω) (v w : Ω → ℝ) (r : κ → ℝ) (ε τ M : ℝ) : Prop
    where
  pos : 0 < M
  at_some : ∀ k, fan v w r ε k ⬝ᵥ (b (some k)).1 < M * (v ⬝ᵥ (b (some k)).1 - τ)
  at_none : ∀ k, M * (v ⬝ᵥ (b none).1 - τ) < fan v w r ε k ⬝ᵥ (b none).1
  at_ridge : ∀ k k', r k < r k' → fan v w r ε k ⬝ᵥ ridge b v r ε k k'
    < M * (1 - τ * ∑ i, ridge b v r ε k k' i)

variable (hF : Frame b o v w τ) (hsum : ∀ k, ∑ i, (b k).1 i = 1)
  (hrdef : ∀ k, r k = w ⬝ᵥ (b (some k)).1 / v ⬝ᵥ (b (some k)).1)

include hF hrdef

omit [Fintype κ] in
lemma ridge_spec (hε : 0 < ε) (hgap : ∀ j k, r j < r k → r j + ε < r k) {k k' : κ}
    (h : r k < r k') : (∀ i, 0 < ridge b v r ε k k' i) ∧ v ⬝ᵥ ridge b v r ε k k' = 1 ∧
      w ⬝ᵥ ridge b v r ε k k' = r k + ε := by
  have hv : ∀ k, 0 < v ⬝ᵥ (b (some k)).1 := fun k => hF.tau_pos.trans (hF.tau_lt k)
  have hd : 0 < r k' - r k := sub_pos.2 h
  have h1 : 0 < ε / (r k' - r k) := div_pos hε hd
  have h2 : ε / (r k' - r k) < 1 := (div_lt_one hd).2 (by linarith [hgap k k' h])
  have hw : ∀ k, w ⬝ᵥ (b (some k)).1 = r k * (v ⬝ᵥ (b (some k)).1) := fun k => by
    rw [hrdef, div_mul_cancel₀ _ (hv k).ne']
  refine ⟨fun i => ?_, ?_, ?_⟩
  · simp only [ridge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_pos (mul_pos (div_pos (by linarith) (hv k)) ((b _).2 i))
      (mul_pos (div_pos h1 (hv k')) ((b _).2 i))
  · rw [ridge, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      div_mul_cancel₀ _ (hv k).ne', div_mul_cancel₀ _ (hv k').ne']
    ring
  · rw [ridge, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hw, hw]
    have := (hv k).ne'
    have := (hv k').ne'
    field_simp
    ring

include hsum

omit hrdef in
lemma eventually_steep (hε : 0 < ε) (hgap : ∀ j k, r j < r k → r j + ε < r k) :
    ∀ᶠ M in atTop, Steep b v w r ε τ M := by
  have key : ∀ (a c : ℝ), 0 < c → ∀ᶠ M : ℝ in atTop, a < M * c := fun a c hc =>
    (tendsto_id.atTop_mul_const hc).eventually_gt_atTop a
  have hv : ∀ k, 0 < v ⬝ᵥ (b (some k)).1 := fun k => hF.tau_pos.trans (hF.tau_lt k)
  have h1 : ∀ᶠ M : ℝ in atTop, ∀ k, fan v w r ε k ⬝ᵥ (b (some k)).1
      < M * (v ⬝ᵥ (b (some k)).1 - τ) :=
    eventually_all.2 fun k => key _ _ (sub_pos.2 (hF.tau_lt k))
  have h2 : ∀ᶠ M : ℝ in atTop, ∀ k, M * (v ⬝ᵥ (b none).1 - τ) < fan v w r ε k ⬝ᵥ (b none).1 :=
    eventually_all.2 fun k => by
      filter_upwards [key (-(fan v w r ε k ⬝ᵥ (b none).1)) _ (sub_pos.2 hF.lt_tau)] with M hM
      linarith
  have h3 : ∀ᶠ M : ℝ in atTop, ∀ k k', r k < r k' → fan v w r ε k ⬝ᵥ ridge b v r ε k k'
      < M * (1 - τ * ∑ i, ridge b v r ε k k' i) := by
    refine eventually_all.2 fun k => eventually_all.2 fun k' => eventually_imp_distrib_left.2
      fun h => key _ _ ?_
    have hd : 0 < r k' - r k := sub_pos.2 h
    have h4 : 0 < ε / (r k' - r k) := div_pos hε hd
    have h5 : ε / (r k' - r k) < 1 := (div_lt_one hd).2 (by linarith [hgap k k' h])
    have h6 : ∑ i, ridge b v r ε k k' i = (1 - ε / (r k' - r k)) / (v ⬝ᵥ (b (some k)).1)
        + (ε / (r k' - r k)) / (v ⬝ᵥ (b (some k')).1) := by
      simp only [ridge, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum, mul_one]
    have h7 : ∀ k, ∀ t : ℝ, 0 < t → τ * (t / (v ⬝ᵥ (b (some k)).1)) < t := fun k t ht => by
      rw [mul_div_assoc', div_lt_iff₀ (hv k), mul_comm]
      exact mul_lt_mul_of_pos_left (hF.tau_lt k) ht
    rw [h6, mul_add]
    linarith [h7 k _ (sub_pos.2 h5), h7 k' _ h4]
  filter_upwards [h1, h2, h3, eventually_gt_atTop 0] with M a1 a2 a3 a4 using ⟨a4, a1, a2, a3⟩

/-- Each form is strictly smallest at its point. -/
lemma fanForms_lt (hε : 0 < ε) (hgap : ∀ j k, r j < r k → r j + ε < r k) {M : ℝ}
    (hM : Steep b v w r ε τ M) (k j : Option κ) (hjk : j ≠ k) :
    fanForms v w r ε τ M k ⬝ᵥ (b k).1 < fanForms v w r ε τ M j ⬝ᵥ (b k).1 := by
  have hv : ∀ k, 0 < v ⬝ᵥ (b (some k)).1 := fun k => hF.tau_pos.trans (hF.tau_lt k)
  have hr : Function.Injective r := fun j k h => by
    by_contra hne
    exact hF.inj j k hne (by rw [← hrdef, ← hrdef, h])
  rcases k with _ | k <;> rcases j with _ | j
  · exact absurd rfl hjk
  · rw [fanForms_none, hsum, mul_one]; exact hM.at_none j
  · rw [fanForms_none, hsum, mul_one]; exact hM.at_some k
  · exact fan_lt hε hgap hr (hv k) (by rw [hrdef, div_mul_cancel₀ _ (hv k).ne'])
      fun h => hjk (by rw [h])

/-- The point at which the forms for `b^k` and `b^m` are equal and strictly smallest. -/
lemma exists_facet_none (hε : 0 < ε) (hgap : ∀ j k, r j < r k → r j + ε < r k) {M : ℝ}
    (hM : Steep b v w r ε τ M) (k : κ) :
    ∃ q : PosWeights Ω, fanForms v w r ε τ M (some k) ⬝ᵥ q.1 = fanForms v w r ε τ M none ⬝ᵥ q.1 ∧
      ∀ j, j ≠ k → fanForms v w r ε τ M (some k) ⬝ᵥ q.1
        < fanForms v w r ε τ M (some j) ⬝ᵥ q.1 := by
  have hr : Function.Injective r := fun j k h => by
    by_contra hne
    exact hF.inj j k hne (by rw [← hrdef, ← hrdef, h])
  have : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hsum none
  have hv : 0 < v ⬝ᵥ (b (some k)).1 := hF.tau_pos.trans (hF.tau_lt k)
  have hσ : 0 < ∑ i, o.1 i := Finset.sum_pos (fun i _ => o.2 i) Finset.univ_nonempty
  have hM1 := hM.at_some k
  have hMτ : 0 < M * τ := mul_pos hM.pos hF.tau_pos
  set A := fan v w r ε k ⬝ᵥ (b (some k)).1 with hA
  set V := v ⬝ᵥ (b (some k)).1 with hV
  have hD : 0 < M * V - A := by linarith
  set s := M * τ / (M * V - A) with hs
  have hs0 : 0 < s := div_pos hMτ hD
  have hs1 : s < 1 := (div_lt_one hD).2 (by linarith)
  let q : PosWeights Ω := ⟨((1 - s) / ∑ i, o.1 i) • o.1 + s • (b (some k)).1, fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_pos (mul_pos (div_pos (by linarith) hσ) (o.2 i)) (mul_pos hs0 ((b _).2 i))⟩
  have hvq : v ⬝ᵥ q.1 = s * V := by
    simp only [q, dotProduct_add, dotProduct_smul, hF.v_o, smul_eq_mul, mul_zero, zero_add, hV]
  have hwq : w ⬝ᵥ q.1 = r k * (v ⬝ᵥ q.1) := by
    rw [hvq]
    simp only [q, dotProduct_add, dotProduct_smul, hF.w_o, smul_eq_mul, mul_zero, zero_add]
    rw [hrdef, ← hV]; field_simp
  have hσq : ∑ i, q.1 i = 1 := by
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, div_mul_cancel₀ _ hσ.ne']
    ring
  have hfq : fan v w r ε k ⬝ᵥ q.1 = s * A := by
    have h1 : fan v w r ε k ⬝ᵥ o.1 = 0 := by
      rw [fan, sum_dotProduct]
      exact Finset.sum_eq_zero fun j _ => by
        rw [sub_dotProduct, smul_dotProduct, hF.v_o, hF.w_o, smul_zero, sub_zero]
    simp only [q, dotProduct_add, dotProduct_smul, h1, smul_eq_mul, mul_zero, zero_add, hA]
  refine ⟨q, ?_, fun j hj => fan_lt hε hgap hr (by rw [hvq]; exact mul_pos hs0 hv) hwq hj⟩
  rw [fanForms_none, hσq, hvq]
  change fan v w r ε k ⬝ᵥ q.1 = _
  rw [hfq, hs]
  field_simp
  ring

/-- The forms meet in enough facets: Step 2 applies. -/
theorem rigid_fanForms (hε : 0 < ε) (hgap : ∀ j k, r j < r k → r j + ε < r k) {M : ℝ}
    (hM : Steep b v w r ε τ M) : Rigid (fanForms v w r ε τ M) := by
  classical
  have hr : Function.Injective r := fun j k h => by
    by_contra hne
    exact hF.inj j k hne (by rw [← hrdef, ← hrdef, h])
  intro u hu
  set l := fanForms v w r ε τ M with hl
  choose q hq1 hq2 using exists_facet_none hF hsum hrdef hε hgap hM
  have h1 : ∀ k : κ, ∃ γ : ℝ, u (some k) - u none = γ • (l (some k) - l none) := fun k =>
    hu (some k) none (q k) (by simp) (hq1 k) fun j hj1 hj2 => by
      rcases j with _ | j
      · exact absurd rfl hj2
      · exact hq2 k j fun h => hj1 (by rw [h])
  choose γ hγ using h1
  -- neighboring forms in the fan have the same multiplier
  have hstep : ∀ k k', r k < r k' → (∀ j, r k < r j → r k' ≤ r j) → γ k = γ k' := by
    intro k k' hkk' hnext
    obtain ⟨hp1, hp2, hp3⟩ := ridge_spec hF hrdef hε hgap hkk'
    obtain ⟨h2, h3⟩ := fan_facet (v := v) (w := w) (ε := ε) hr (by rw [hp2]; exact one_pos)
      (by rw [hp2, hp3, mul_one]) hkk' hnext
    have hne : k ≠ k' := fun h => hkk'.ne (by rw [h])
    obtain ⟨β, hβ⟩ := hu (some k) (some k') ⟨_, hp1⟩ (by simpa using hne) h2 fun j hj1 hj2 => by
      rcases j with _ | j
      · rw [hl, fanForms_none, hp2]; exact hM.at_ridge k k' hkk'
      · exact h3 j (fun h => hj1 (by rw [h])) fun h => hj2 (by rw [h])
    have h4 : γ k • (l (some k) - l none) - γ k' • (l (some k') - l none)
        = β • (l (some k) - l (some k')) := by
      rw [← hγ, ← hγ, ← hβ]; abel
    have h5 : ∀ y : Ω → ℝ, γ k * (l (some k) ⬝ᵥ y - l none ⬝ᵥ y)
        - γ k' * (l (some k') ⬝ᵥ y - l none ⬝ᵥ y) = β * (l (some k) ⬝ᵥ y - l (some k') ⬝ᵥ y) :=
      fun y => by
        have := congrArg (fun f => f ⬝ᵥ y) h4
        simpa only [sub_dotProduct, smul_dotProduct, smul_eq_mul] using this
    have h6 : γ k' = β := by
      have h7 := h5 (q k).1
      have h8 := hq2 k k' hne.symm
      rw [← hq1 k, sub_self, mul_zero, zero_sub] at h7
      have h9 : (γ k' - β) * (l (some k') ⬝ᵥ (q k).1 - l (some k) ⬝ᵥ (q k).1) = 0 := by
        rw [sub_mul]; linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 h9).resolve_right (sub_pos.2 h8).ne')
    have h7 : γ k = β := by
      have h7 := h5 (q k').1
      have h8 := hq2 k' k hne
      rw [← hq1 k', sub_self, mul_zero, sub_zero] at h7
      have h9 : (γ k - β) * (l (some k) ⬝ᵥ (q k').1 - l (some k') ⬝ᵥ (q k').1) = 0 := by
        rw [sub_mul]; linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 h9).resolve_right (sub_pos.2 h8).ne')
    rw [h6, h7]
  -- hence all multipliers are equal
  have hall : ∀ k k', r k < r k' → γ k = γ k' := by
    intro k k'
    induction hN : (Finset.univ.filter fun j => r k < r j ∧ r j < r k').card
      using Nat.strong_induction_on generalizing k with
    | _ N ih =>
      intro hkk'
      obtain ⟨m, hm, hmin⟩ := (Finset.univ.filter fun j => r k < r j).exists_min_image r
        ⟨k', by simp [hkk']⟩
      simp only [Finset.mem_filter_univ] at hm hmin
      have h2 := hstep k m hm hmin
      rcases (hmin k' hkk').eq_or_lt with h | h
      · rw [h2, hr h]
      · rw [h2]
        refine ih _ ?_ m rfl h
        rw [← hN]
        refine Finset.card_lt_card ⟨fun j hj => ?_, fun hcon => ?_⟩
        · simp only [Finset.mem_filter_univ] at hj ⊢
          exact ⟨hm.trans hj.1, hj.2⟩
        · have : m ∈ Finset.univ.filter fun j => r m < r j ∧ r j < r k' :=
            hcon (by simp [hm, h])
          simp at this
  have hall' : ∀ k k', γ k = γ k' := fun k k' => by
    rcases lt_trichotomy (r k) (r k') with h | h | h
    · exact hall k k' h
    · rw [hr h]
    · exact (hall k' k h).symm
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · refine ⟨0, fun j k => ?_⟩
    rcases j with _ | j
    · rcases k with _ | k
      · simp
      · exact hκ.elim k
    · exact hκ.elim j
  · refine ⟨γ k₀, fun j k => ?_⟩
    have h2 : ∀ j, u j - u none = γ k₀ • (l j - l none) := fun j => by
      rcases j with _ | j
      · simp
      · rw [hγ, hall' j k₀]
    have h3 : u j - u k = (u j - u none) - (u k - u none) := by abel
    rw [h3, h2, h2, ← smul_sub]
    congr 1; abel

end Forms

end Fan

@[expose] public section

/-! ### The target decision problem -/

/-- The loss of a problem with given losses is a minimum of linear forms. -/
lemma minOfForms_ofLoss {κ : Type*} [Finite κ] [Nonempty κ] {lam : κ → Ω → ℝ}
    (h0 : ∀ k i, 0 ≤ lam k i) (hz : ∀ i, ∃ k, lam k i = 0) {p : κ → PosWeights Ω}
    (hp : ∀ k j, j ≠ k → lam k ⬝ᵥ (p k).1 < lam j ⬝ᵥ (p k).1) :
    MinOfForms (fun y => (ofLoss lam).loss y.1) lam p :=
  ⟨h0, hz, fun y k => loss_ofLoss_le h0 hz y.1 k,
    fun y => exists_loss_ofLoss_eq h0 hz y.1, hp⟩


/-- If the losses `L` and `L'` are rescalings of the same function, then every coefficient of `L'`
in state `i` is `ρ` times a coefficient of `L`, where `ρ` depends only on `i`. -/
private lemma exists_ratio {κ : Type*} [Finite κ] {L L' : PosWeights Ω → ℝ} {lam lam' : κ → Ω → ℝ}
    {p p' : κ → PosWeights Ω} (h : MinOfForms L lam p) (h' : MinOfForms L' lam' p')
    {φ : (Ω → ℝ) → ℝ} {s s' : PosWeights Ω} (hs : ∀ y, L y = φ fun i => s.1 i * y.1 i)
    (hs' : ∀ y, L' y = φ fun i => s'.1 i * y.1 i) (i : Ω) (k : κ) :
    ∃ j, lam' k i = s'.1 i / s.1 i * lam j i := by
  let t : Ω → ℝ := fun i => s'.1 i / s.1 i
  have ht : ∀ i, 0 < t i := fun i => div_pos (s'.2 i) (s.2 i)
  have hLL : ∀ y : PosWeights Ω, L' y = L ⟨fun i => t i * y.1 i, fun i => mul_pos (ht i) (y.2 i)⟩ :=
    fun y => by
      rw [hs, hs']
      congr 1; ext i
      simp only [t]
      have := (s.2 i).ne'
      field_simp
  have hdot : ∀ (j : κ) (y : PosWeights Ω),
      (fun i => t i * lam j i) ⬝ᵥ y.1 = lam j ⬝ᵥ fun i => t i * y.1 i := fun j y =>
    Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨j, hj⟩ := h'.exists_eq_form (C := fun j i => t i * lam j i)
    (fun y j => by rw [hdot, hLL]; exact h.le _ j)
    (fun y => by
      obtain ⟨j, hj⟩ := h.exists_eq ⟨fun i => t i * y.1 i, fun i => mul_pos (ht i) (y.2 i)⟩
      exact ⟨j, by rw [hdot, hLL, hj]⟩) k
  exact ⟨j, (congrFun hj i).symm⟩

open Fan in
/-- **Step 1 in Appendix B for part (iii).** Let there be three or more states, and let `b^m` and
`b^k` for `k : κ` be three or more distinct interior points of the simplex, where `b^m` has the
largest norm. There are nonnegative linear forms, one for each point and strictly smallest there,
to which Step 2 applies and whose minimum is not a rescaled loss of any problem in the finite set
`𝒟`. -/
theorem exists_target {κ : Type*} [Fintype κ] (hn : 3 ≤ Fintype.card Ω) (hκ : 2 ≤ Fintype.card κ)
    {b : Option κ → PosWeights Ω} (hinj : Function.Injective b) (hsum : ∀ k, ∑ i, (b k).1 i = 1)
    (hmax : ∀ k, (b (some k)).1 ⬝ᵥ (b (some k)).1 ≤ (b none).1 ⬝ᵥ (b none).1)
    {𝒟 : Set (CompactDecisionProblem Ω)} (h𝒟 : 𝒟.Finite) :
    ∃ lam : Option κ → Ω → ℝ, (∀ k i, 0 ≤ lam k i) ∧ (∀ i, ∃ k, lam k i = 0) ∧
      (∀ k j, j ≠ k → lam k ⬝ᵥ (b k).1 < lam j ⬝ᵥ (b k).1) ∧ Rigid lam ∧
      (∀ i, ∃ k, 0 < lam k i) ∧
      ∀ d ∈ 𝒟, ¬ ∃ s : PosWeights Ω, ∀ y : PosWeights Ω,
        (ofLoss lam).loss y.1 = d.problem.loss fun i => s.1 i * y.1 i := by
  classical
  obtain ⟨o, v, w, τ, hF⟩ := exists_frame hn hinj hsum hmax
  have : Nonempty Ω := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  let r : κ → ℝ := fun k => w ⬝ᵥ (b (some k)).1 / v ⬝ᵥ (b (some k)).1
  have hrdef : ∀ k, r k = w ⬝ᵥ (b (some k)).1 / v ⬝ᵥ (b (some k)).1 := fun k => rfl
  have hr : Function.Injective r := fun j k h => by
    by_contra hne
    exact hF.inj j k hne h
  -- two points in the fan, and a state in which the steep form is large
  obtain ⟨k₁, k₂, hk₁₂⟩ : ∃ k₁ k₂, r k₁ < r k₂ := by
    obtain ⟨k₁, k₂, hne⟩ := Fintype.exists_pair_of_one_lt_card (α := κ) (by omega)
    rcases lt_or_gt_of_ne (hr.ne hne) with h | h
    exacts [⟨_, _, h⟩, ⟨_, _, h⟩]
  obtain ⟨i₀, hi₀⟩ : ∃ i, τ < v i := by
    by_contra hcon
    push Not at hcon
    have h1 := hF.tau_lt k₁
    have h2 : v ⬝ᵥ (b (some k₁)).1 ≤ ∑ i, τ * (b (some k₁)).1 i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcon i) ((b _).2 i).le
    rw [← Finset.mul_sum, hsum, mul_one] at h2
    linarith
  -- the crossing points of the fan
  have hε1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j k, r j < r k → r j + ε < r k := by
    refine eventually_all.2 fun j => eventually_all.2 fun k => eventually_imp_distrib_left.2
      fun h => nhdsWithin_le_nhds ?_
    filter_upwards [eventually_lt_nhds (sub_pos.2 h)] with ε hε
    linarith
  have hε2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), fan v w r ε k₁ i₀ ≠ fan v w r ε k₂ i₀ := by
    set J := Finset.univ.filter fun j => r k₁ ≤ r j ∧ r j < r k₂ with hJ
    have h1 : ∀ ε, fan v w r ε k₂ i₀ - fan v w r ε k₁ i₀
        = (∑ j ∈ J, (r j * v i₀ - w i₀)) + ε * (J.card * v i₀) := fun ε => by
      have h2 := fan_dotProduct_sub (v := v) (w := w) (r := r) (ε := ε) (Pi.single i₀ 1) hk₁₂.le
      simp only [dotProduct_single_one] at h2
      rw [h2, ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr (by rw [hJ]) fun j _ => by ring
    have h3 : (J.card : ℝ) * v i₀ ≠ 0 := by
      have h4 : k₁ ∈ J := by simp [hJ, hk₁₂]
      exact mul_ne_zero (by exact_mod_cast (Finset.card_pos.2 ⟨_, h4⟩).ne')
        (hF.tau_pos.trans hi₀).ne'
    filter_upwards [eventually_add_mul_ne_zero (.inr h3 :
      (∑ j ∈ J, (r j * v i₀ - w i₀)) ≠ 0 ∨ _)] with ε hε h
    exact hε (by rw [← h1, h, sub_self])
  obtain ⟨ε, ⟨hgap, hε2⟩, hε0⟩ := ((hε1.and hε2).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε0
  -- the normalized forms for a given slope `M`
  let φ : ℝ → Ω → ℝ := fun M i => ⨅ k, fanForms v w r ε τ M k i
  let lam : ℝ → Option κ → Ω → ℝ := fun M k => fanForms v w r ε τ M k - φ M
  have h0 : ∀ M k i, 0 ≤ lam M k i := fun M k i =>
    sub_nonneg.2 (ciInf_le (Set.finite_range _).bddBelow k)
  have hz : ∀ M i, ∃ k, lam M k i = 0 := fun M i => by
    obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := fun k => fanForms v w r ε τ M k i)
    exact ⟨k, sub_eq_zero.2 hk⟩
  have hlt : ∀ M, Steep b v w r ε τ M → ∀ k j, j ≠ k →
      lam M k ⬝ᵥ (b k).1 < lam M j ⬝ᵥ (b k).1 := fun M hM k j hjk => by
    simp only [lam, sub_dotProduct]
    exact sub_lt_sub_right (fanForms_lt hF hsum hrdef hε hgap hM k j hjk) _
  have hrig : ∀ M, Steep b v w r ε τ M → Rigid (lam M) := fun M hM u hu => by
    have h1 : ∀ j k, lam M j - lam M k = fanForms v w r ε τ M j - fanForms v w r ε τ M k :=
      fun j k => sub_sub_sub_cancel_right _ _ _
    simp only [h1] at hu ⊢
    refine rigid_fanForms hF hsum hrdef hε hgap hM u fun j k q hjk he hs => hu j k q hjk ?_ ?_
    · simp only [lam, sub_dotProduct, he]
    · intro l hl hl'
      simp only [lam, sub_dotProduct]
      exact sub_lt_sub_right (hs l hl hl') _
  -- for large `M`, the loss depends on every state
  have hdep : ∀ᶠ M in atTop, ∀ i, ∃ k, 0 < lam M k i := by
    refine eventually_all.2 fun i => ?_
    have h1 : v i - τ ≠ 0 := sub_ne_zero.2 (hF.tau_ne i)
    filter_upwards [eventually_ne_atTop (fan v w r ε k₁ i / (v i - τ))] with M hM
    by_contra hcon
    push Not at hcon
    have h2 : ∀ k, fanForms v w r ε τ M k i = φ M i := fun k =>
      sub_eq_zero.1 (le_antisymm (hcon k) (h0 M k i))
    have h3 : M * (v i - τ) = fan v w r ε k₁ i := (h2 none).trans (h2 (some k₁)).symm
    exact hM (by rw [← h3, mul_div_cancel_right₀ _ h1])
  -- in state `i₀` the steep form is the largest and does not affect the others
  let φ₀ : ℝ := ⨅ k, fan v w r ε k i₀
  let F : κ → ℝ := fun k => fan v w r ε k i₀ - φ₀
  obtain ⟨m, hm⟩ := Finite.exists_max F
  have hFm : 0 < F m := by
    have h1 : ∀ k, 0 ≤ F k := fun k => sub_nonneg.2 (ciInf_le (Set.finite_range _).bddBelow k)
    refine (h1 m).lt_of_ne fun h => hε2 ?_
    have h2 : ∀ k, F k = 0 := fun k => le_antisymm (h ▸ hm k) (h1 k)
    exact (sub_eq_zero.1 (h2 k₁)).trans (sub_eq_zero.1 (h2 k₂)).symm
  let A : ℝ → ℝ := fun M => M * (v i₀ - τ) - φ₀
  have hlarge : ∀ᶠ M in atTop, F m < A M := by
    filter_upwards [(tendsto_id.atTop_mul_const (sub_pos.2 hi₀)).eventually_gt_atTop
      (F m + φ₀)] with M hM
    simp only [id_eq] at hM
    simp only [A]; linarith
  have hlam : ∀ M, F m < A M →
      (∀ k, lam M (some k) i₀ = F k) ∧ lam M none i₀ = A M := fun M hM => by
    have h1 : φ M i₀ = φ₀ := by
      refine le_antisymm (le_ciInf fun k => ciInf_le (Set.finite_range _).bddBelow (some k))
        (le_ciInf fun k => ?_)
      rcases k with _ | k
      · change φ₀ ≤ M * (v i₀ - τ)
        have : F m < M * (v i₀ - τ) - φ₀ := hM
        linarith
      · exact ciInf_le (Set.finite_range _).bddBelow k
    refine ⟨fun k => ?_, ?_⟩
    · change fan v w r ε k i₀ - φ M i₀ = _; rw [h1]
    · change M * (v i₀ - τ) - φ M i₀ = _; rw [h1]
  have hmin : ∀ M, Steep b v w r ε τ M →
      MinOfForms (fun y => (ofLoss (lam M)).loss y.1) (lam M) b := fun M hM =>
    minOfForms_ofLoss (h0 M) (hz M) (hlt M hM)
  -- each problem matches at most one large `M`
  have huniq : ∀ d : CompactDecisionProblem Ω, ({M | (Steep b v w r ε τ M ∧ F m < A M) ∧
      ∃ s : PosWeights Ω, ∀ y : PosWeights Ω, (ofLoss (lam M)).loss y.1
        = d.problem.loss fun i => s.1 i * y.1 i}).Subsingleton := by
    -- the ratio of the coefficients in state `i₀` is one
    have hle : ∀ M, F m < A M → ∀ j, lam M j i₀ ≤ A M := fun M hM j => by
      rcases j with _ | j
      · exact (hlam M hM).2.le
      · rw [(hlam M hM).1]; exact (hm j).trans hM.le
    have key : ∀ (M M' ρ : ℝ), F m < A M → F m < A M' → 0 < ρ →
        (∀ k, ∃ j, lam M' k i₀ = ρ * lam M j i₀) → 1 ≤ ρ := by
      intro M M' ρ hM hM' hρ h
      obtain ⟨j, hj⟩ := h (some m)
      rw [(hlam M' hM').1] at hj
      rcases j with _ | j
      · obtain ⟨j', hj'⟩ := h none
        rw [(hlam M' hM').2] at hj'
        rw [(hlam M hM).2] at hj
        have h2 := mul_le_mul_of_nonneg_left (hle M hM j') hρ.le
        linarith
      · rw [(hlam M hM).1] at hj
        have h2 := mul_le_mul_of_nonneg_left (hm j) hρ.le
        by_contra hlt'
        push Not at hlt'
        have h3 := mul_lt_mul_of_pos_right hlt' hFm
        linarith
    rintro d M ⟨⟨hM, hMA⟩, s, hs⟩ M' ⟨⟨hM', hMA'⟩, s', hs'⟩
    have h1 := exists_ratio (hmin M hM) (hmin M' hM') hs hs' i₀
    have h2 := exists_ratio (hmin M' hM') (hmin M hM) hs' hs i₀
    have h3 := key M M' _ hMA hMA' (div_pos (s'.2 i₀) (s.2 i₀)) h1
    have h4 := key M' M _ hMA' hMA (div_pos (s.2 i₀) (s'.2 i₀)) h2
    have h5 : s'.1 i₀ / s.1 i₀ = 1 := by
      rw [one_le_div (s.2 i₀)] at h3
      rw [one_le_div (s'.2 i₀)] at h4
      rw [le_antisymm h4 h3, div_self (s.2 i₀).ne']
    obtain ⟨j, hj⟩ := h1 none
    rw [h5, one_mul, (hlam M' hMA').2] at hj
    rcases j with _ | j
    · rw [(hlam M hMA).2] at hj
      have h6 : M' * (v i₀ - τ) = M * (v i₀ - τ) := by simp only [A] at hj; linarith
      exact (mul_right_cancel₀ (sub_pos.2 hi₀).ne' h6).symm
    · rw [(hlam M hMA).1] at hj
      linarith [hm j]
  -- hence some large `M` matches no problem in `𝒟`
  have hne : ∀ᶠ M in atTop, ∀ d ∈ 𝒟, M ∉ {M | (Steep b v w r ε τ M ∧ F m < A M) ∧
      ∃ s : PosWeights Ω, ∀ y : PosWeights Ω, (ofLoss (lam M)).loss y.1
        = d.problem.loss fun i => s.1 i * y.1 i} := by
    have hfin := h𝒟.biUnion fun d _ => (huniq d).finite
    filter_upwards [atTop_le_cofinite hfin.compl_mem_cofinite] with M hM d hd h
    exact hM (Set.mem_biUnion hd h)
  obtain ⟨M, ⟨⟨hM1, hM2⟩, hM3⟩, hM4⟩ := (((eventually_steep hF hsum hε hgap).and
    hdep).and hlarge |>.and hne).exists
  exact ⟨lam M, h0 M, hz M, hlt M hM1, hrig M hM1, hM2,
    fun d hd hs => hM4 d hd ⟨⟨hM1, hM3⟩, hs⟩⟩

end

end MathEconLib.Information
