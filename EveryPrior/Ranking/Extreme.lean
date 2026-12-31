/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Experiment.Loss
public import EveryPrior.ForMathlib.Milman
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Extreme losses

## Main definitions

* `PosWeights Ω`: strictly positive state weights.
* `normalized Ω`: the convex set `𝒦` of nonnegative, superadditive functions on `PosWeights Ω` that
  are homogeneous of degree one and equal one at `(1, …, 1)`. (For homogeneous functions,
  superadditive and concave are the same.)
* `MinOfForms L lam p`: `L` is the minimum of the linear forms `lam k`, and `lam k` is strictly
  smallest at `p k`.
* `Rigid lam`: the forms `lam k` are linked along their common facets.

## Main statements

* `isCompact_normalized`: `𝒦` is compact for pointwise convergence.
* `MinOfForms.mem_extremePoints`: such an `L` is an extreme point of `𝒦` if its linear pieces are
  linked rigidly.

## Implementation notes

Appendix B uses the common facets to identify a limit on the simplex. Here we use the same facets to
prove extremality. Tychonoff's theorem gives compactness for pointwise convergence.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Appendix B.
-/

@[expose] public section

open Filter Topology

namespace MathEconLib.Information

variable {Ω : Type*} [Fintype Ω]

/-- Strictly positive state weights. -/
abbrev PosWeights (Ω : Type*) : Type _ := {y : Ω → ℝ // ∀ i, 0 < y i}

/-- The weights `(1, …, 1)`. -/
def PosWeights.one : PosWeights Ω := ⟨fun _ => 1, fun _ => one_pos⟩

/-- The set `𝒦` of nonnegative, superadditive functions of positive weights that are homogeneous of
degree one and equal one at `(1, …, 1)`. -/
def normalized (Ω : Type*) : Set (PosWeights Ω → ℝ) :=
  {f | (∀ y, 0 ≤ f y) ∧ (∀ y y' z : PosWeights Ω, z.1 = y.1 + y'.1 → f y + f y' ≤ f z) ∧
    (∀ t : ℝ, 0 < t → ∀ y z : PosWeights Ω, z.1 = t • y.1 → f z = t * f y) ∧ f PosWeights.one = 1}

omit [Fintype Ω] in
private lemma isClosed_normalized : IsClosed (normalized Ω) := by
  have h1 : IsClosed {f : PosWeights Ω → ℝ | ∀ y, 0 ≤ f y} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_le continuous_const (continuous_apply y)
  have h2 : IsClosed {f : PosWeights Ω → ℝ |
      ∀ y y' z : PosWeights Ω, z.1 = y.1 + y'.1 → f y + f y' ≤ f z} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun y' => isClosed_iInter fun z =>
      isClosed_iInter fun _ =>
        isClosed_le ((continuous_apply y).add (continuous_apply y')) (continuous_apply z)
  have h3 : IsClosed {f : PosWeights Ω → ℝ | ∀ t : ℝ, 0 < t → ∀ y z : PosWeights Ω, z.1 = t • y.1 →
      f z = t * f y} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun y =>
      isClosed_iInter fun z => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply z) (continuous_const.mul (continuous_apply y))
  have h4 : IsClosed {f : PosWeights Ω → ℝ | f PosWeights.one = 1} :=
    isClosed_eq (continuous_apply _) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

omit [Fintype Ω] in
/-- The set `𝒦` is convex. -/
lemma convex_normalized : Convex ℝ (normalized Ω) := by
  rintro f ⟨hf1, hf2, hf3, hf4⟩ g ⟨hg1, hg2, hg3, hg4⟩ s t hs ht hst
  refine ⟨fun y => ?_, fun y y' z h => ?_, fun c hc y z h => ?_, ?_⟩ <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · exact add_nonneg (mul_nonneg hs (hf1 y)) (mul_nonneg ht (hg1 y))
  · nlinarith [mul_le_mul_of_nonneg_left (hf2 y y' z h) hs,
      mul_le_mul_of_nonneg_left (hg2 y y' z h) ht]
  · rw [hf3 c hc y z h, hg3 c hc y z h]; ring
  · rw [hf4, hg4]; linarith

/-- Functions in `𝒦` are bounded at every point. -/
private lemma le_of_mem_normalized {f : PosWeights Ω → ℝ} (hf : f ∈ normalized Ω)
    (y : PosWeights Ω) : f y ≤ ∑ i, y.1 i + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  set t := ∑ i, y.1 i + 1 with ht
  have hle : ∀ i, y.1 i ≤ ∑ j, y.1 j := fun i =>
    Finset.single_le_sum (fun j _ => (y.2 j).le) (Finset.mem_univ i)
  have ht0 : 0 < t := by
    have : 0 ≤ ∑ i, y.1 i := Finset.sum_nonneg fun i _ => (y.2 i).le
    linarith
  let w : PosWeights Ω := ⟨fun i => t - y.1 i, fun i => by have := hle i; simp only [ht]; linarith⟩
  let z : PosWeights Ω := ⟨fun _ => t, fun _ => ht0⟩
  have h5 := h2 y w z (by ext i; simp [w, z])
  have h6 := h3 t ht0 PosWeights.one z (by ext i; simp [z, PosWeights.one])
  rw [h4, mul_one] at h6
  linarith [h1 w]

omit [Fintype Ω] in
/-- The set `𝒦` is compact for pointwise convergence. -/
theorem isCompact_normalized [Finite Ω] : IsCompact (normalized Ω) := by
  have := Fintype.ofFinite Ω
  refine (isCompact_univ_pi fun y : PosWeights Ω =>
    isCompact_Icc (a := (0 : ℝ)) (b := ∑ i, y.1 i + 1)).of_isClosed_subset isClosed_normalized ?_
  exact fun f hf y _ => ⟨hf.1 y, le_of_mem_normalized hf y⟩

/-! ### Minima of linear forms -/

/-- `L` is the minimum of the linear forms `lam k`, which are nonnegative and zero at each unit
vector for some `k`, and `lam k` is strictly smallest at the positive weights `p k`. -/
structure MinOfForms {κ : Type*} (L : PosWeights Ω → ℝ) (lam : κ → Ω → ℝ) (p : κ → PosWeights Ω) :
    Prop where
  nonneg : ∀ k i, 0 ≤ lam k i
  exists_zero : ∀ i, ∃ k, lam k i = 0
  le : ∀ y k, L y ≤ lam k ⬝ᵥ y.1
  exists_eq : ∀ y, ∃ k, L y = lam k ⬝ᵥ y.1
  lt : ∀ k j, j ≠ k → lam k ⬝ᵥ (p k).1 < lam j ⬝ᵥ (p k).1

/-- Strict inequalities between linear forms at a point persist after a small step. -/
lemma eventually_dotProduct_lt {u v p : Ω → ℝ} (h : u ⬝ᵥ p < v ⬝ᵥ p) (x : Ω → ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), u ⬝ᵥ (p + δ • x) < v ⬝ᵥ (p + δ • x) := by
  have hc : ∀ w : Ω → ℝ, Continuous fun δ : ℝ => w ⬝ᵥ (p + δ • x) := fun w => by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; fun_prop
  refine nhdsWithin_le_nhds ((hc u).continuousAt.eventually_lt (hc v).continuousAt ?_)
  simpa using h

omit [Fintype Ω] in
/-- A small enough step in any direction keeps the weights positive. -/
lemma eventually_pos [Finite Ω] (p : PosWeights Ω) (x : Ω → ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, 0 < (p.1 + δ • x) i := by
  have := Fintype.ofFinite Ω
  rw [eventually_all]
  intro i
  have hc : Continuous fun δ : ℝ => (p.1 + δ • x) i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  exact nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds (by simpa using p.2 i)))

/-- A linear form that vanishes on the kernel of another one is proportional to it. -/
lemma exists_eq_smul_of_ker {a v : Ω → ℝ} (ha : a ≠ 0)
    (h : ∀ x : Ω → ℝ, a ⬝ᵥ x = 0 → v ⬝ᵥ x = 0) : ∃ γ : ℝ, v = γ • a := by
  classical
  have h0 : a ⬝ᵥ a ≠ 0 := fun h => ha (dotProduct_self_eq_zero.1 h)
  refine ⟨v ⬝ᵥ a / (a ⬝ᵥ a), funext fun i => ?_⟩
  have h1 := h (Pi.single i 1 - (a i / (a ⬝ᵥ a)) • a) (by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul]
    field_simp; ring)
  rw [dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul] at h1
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_one] at h1
  rw [sub_eq_zero.1 h1]; ring

/-- If a linear form is at least as large as another one near a point at which they are equal, then
they are the same. -/
private lemma eq_of_touch {u v : Ω → ℝ} {p : PosWeights Ω} (h0 : u ⬝ᵥ p.1 = v ⬝ᵥ p.1)
    (h : ∀ x : Ω → ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), v ⬝ᵥ (p.1 + δ • x) ≤ u ⬝ᵥ (p.1 + δ • x)) : u = v := by
  classical
  have key : ∀ x : Ω → ℝ, v ⬝ᵥ x ≤ u ⬝ᵥ x := fun x => by
    obtain ⟨δ, hδ, hpos⟩ := ((h x).and self_mem_nhdsWithin).exists
    have hδ0 : (0 : ℝ) < δ := hpos
    rw [dotProduct_add, dotProduct_add, h0, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, add_le_add_iff_left] at hδ
    exact le_of_mul_le_mul_left hδ hδ0
  ext i
  have h1 := key (Pi.single i 1)
  have h2 := key (Pi.single i (-1))
  simp only [dotProduct_single] at h1 h2
  linarith

namespace MinOfForms

variable {κ : Type*} {L : PosWeights Ω → ℝ} {lam : κ → Ω → ℝ} {p : κ → PosWeights Ω}

private lemma mem_normalized (h : MinOfForms L lam p) (h1 : L PosWeights.one = 1) : L ∈ normalized
    Ω := by
  refine ⟨fun y => ?_, fun y y' z hz => ?_, fun t ht y z hz => ?_, h1⟩
  · obtain ⟨k, hk⟩ := h.exists_eq y
    rw [hk]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (h.nonneg k i) (y.2 i).le
  · obtain ⟨k, hk⟩ := h.exists_eq z
    rw [hk, hz, dotProduct_add]
    exact add_le_add (h.le y k) (h.le y' k)
  · refine le_antisymm ?_ ?_
    · obtain ⟨k, hk⟩ := h.exists_eq y
      rw [hk, ← smul_eq_mul, ← dotProduct_smul, ← hz]
      exact h.le z k
    · obtain ⟨k, hk⟩ := h.exists_eq z
      rw [hk, hz, dotProduct_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h.le y k) ht.le

/-- The minimum equals the form `lam k` at the point `p k`. -/
lemma eq_at (h : MinOfForms L lam p) (k : κ) : L (p k) = lam k ⬝ᵥ (p k).1 := by
  obtain ⟨j, hj⟩ := h.exists_eq (p k)
  by_cases hjk : j = k
  · rw [hj, hjk]
  · exact absurd (h.le (p k) k) (not_le.2 (hj ▸ h.lt k j hjk))

variable [Finite κ]

/-- Close to a point at which `lam k` is strictly smallest, `L` is equal to `lam k`. -/
lemma eventually_eq (h : MinOfForms L lam p) (k : κ) (x : Ω → ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hpos : ∀ i, 0 < ((p k).1 + δ • x) i,
      L ⟨_, hpos⟩ = lam k ⬝ᵥ ((p k).1 + δ • x) := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, j ≠ k →
      lam k ⬝ᵥ ((p k).1 + δ • x) < lam j ⬝ᵥ ((p k).1 + δ • x) := by
    rw [eventually_all]
    intro j
    by_cases hj : j = k
    · simp [hj]
    · filter_upwards [eventually_dotProduct_lt (h.lt k j hj) x] with δ hδ _ using hδ
  filter_upwards [h1] with δ hδ hpos
  obtain ⟨j, hj⟩ := h.exists_eq ⟨_, hpos⟩
  by_cases hjk : j = k
  · rw [hj, hjk]
  · exact absurd (h.le ⟨_, hpos⟩ k) (not_le.2 (hj ▸ hδ j hjk))

/-- The number of linear pieces: every representation of `L` as a minimum of linear forms uses each
`lam k`. -/
lemma exists_eq_form (h : MinOfForms L lam p) {J : Type*} {C : J → Ω → ℝ}
    (hle : ∀ y j, L y ≤ C j ⬝ᵥ y.1) (hex : ∀ y, ∃ j, L y = C j ⬝ᵥ y.1) (k : κ) :
    ∃ j, C j = lam k := by
  obtain ⟨j, hj⟩ := hex (p k)
  refine ⟨j, eq_of_touch (p := p k) (by rw [← hj, h.eq_at]) fun x => ?_⟩
  filter_upwards [h.eventually_eq k x, eventually_pos (p k) x] with δ h1 h2
  rw [← h1 h2]
  exact hle ⟨_, h2⟩ j

omit [Finite κ] in
/-- The forms are distinct. -/
lemma injective (h : MinOfForms L lam p) : Function.Injective lam := fun j k hjk => by
  by_contra hne
  exact absurd (h.lt k j hne) (by rw [hjk]; exact lt_irrefl _)

omit [Finite κ] in
private lemma eq_of_forall_le (h : MinOfForms L lam p) {z : PosWeights Ω} {k : κ}
    (hk : ∀ j, lam k ⬝ᵥ z.1 ≤ lam j ⬝ᵥ z.1) : L z = lam k ⬝ᵥ z.1 := by
  obtain ⟨j, hj⟩ := h.exists_eq z
  exact le_antisymm (h.le z k) (hj ▸ hk j)

end MinOfForms

/-- The linear pieces `lam k` are linked rigidly along their common facets: if the differences of
other forms `u k` are multiples of the differences of the `lam k` across every common facet, then
the factor is the same everywhere. -/
def Rigid {κ : Type*} (lam : κ → Ω → ℝ) : Prop :=
  ∀ u : κ → Ω → ℝ, (∀ j k, ∀ q : PosWeights Ω, j ≠ k → lam j ⬝ᵥ q.1 = lam k ⬝ᵥ q.1 →
      (∀ l, l ≠ j → l ≠ k → lam j ⬝ᵥ q.1 < lam l ⬝ᵥ q.1) →
      ∃ γ : ℝ, u j - u k = γ • (lam j - lam k)) →
    ∃ γ : ℝ, ∀ j k, u j - u k = γ • (lam j - lam k)

/-- **Extremality.** A minimum of linear forms with rigidly linked pieces is an extreme
point of `𝒦`. -/
theorem MinOfForms.mem_extremePoints [Nonempty Ω] {κ : Type*} [Finite κ] {L : PosWeights Ω → ℝ}
    {lam : κ → Ω → ℝ} {p : κ → PosWeights Ω} (h : MinOfForms L lam p) (h1 : L PosWeights.one = 1)
    (hr : Rigid lam) : L ∈ (normalized Ω).extremePoints ℝ := by
  classical
  refine mem_extremePoints_iff_left.2 ⟨h.mem_normalized h1, fun f hf g hg hseg => ?_⟩
  obtain ⟨s, t, hs, ht, hst, hL⟩ := hseg
  have hL' : ∀ y, s * f y + t * g y = L y := fun y => congrFun hL y
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hf
  obtain ⟨hg1, hg2, -, -⟩ := hg
  -- `f` is additive wherever `L` is
  have hadd : ∀ k, ∀ y y' z : PosWeights Ω, z.1 = y.1 + y'.1 → L y = lam k ⬝ᵥ y.1 →
      L y' = lam k ⬝ᵥ y'.1 → L z = lam k ⬝ᵥ z.1 ∧ f z = f y + f y' := by
    intro k y y' z hz hy hy'
    have h2 : L y + L y' ≤ L z := (h.mem_normalized h1).2.1 y y' z hz
    have h3 : L z ≤ L y + L y' := by
      rw [hy, hy', ← dotProduct_add, ← hz]; exact h.le z k
    refine ⟨by rw [le_antisymm h3 h2, hy, hy', ← dotProduct_add, ← hz], ?_⟩
    have h4 := hf2 y y' z hz
    have h5 := hg2 y y' z hz
    have h6 := hL' y
    have h7 := hL' y'
    have h8 := hL' z
    refine le_antisymm ?_ h4
    have h9 := mul_le_mul_of_nonneg_left h5 ht.le
    exact le_of_mul_le_mul_left (by linarith) hs
  -- hence `f` is linear on each piece
  have hlin : ∀ k, ∃ u : Ω → ℝ, ∀ y : PosWeights Ω, L y = lam k ⬝ᵥ y.1 → f y = u ⬝ᵥ y.1 := by
    intro k
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i : Ω,
        ∃ hpos : ∀ j, 0 < ((p k).1 + δ • (Pi.single i 1 : Ω → ℝ)) j,
          L ⟨_, hpos⟩ = lam k ⬝ᵥ ((p k).1 + δ • (Pi.single i 1 : Ω → ℝ)) := by
      rw [eventually_all]
      intro i
      filter_upwards [h.eventually_eq k (Pi.single i 1), eventually_pos (p k) (Pi.single i 1)]
        with δ h2 h3 using ⟨h3, h2 h3⟩
    obtain ⟨δ, hδ, hδ0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hδ0 : (0 : ℝ) < δ := hδ0
    choose hpos ha using hδ
    let a : Ω → PosWeights Ω := fun i => ⟨(p k).1 + δ • (Pi.single i 1 : Ω → ℝ), hpos i⟩
    refine ⟨fun i => (f (a i) - f (p k)) / δ, fun y hy => ?_⟩
    have hsc : ∀ c : ℝ, 0 < c → ∀ w v : PosWeights Ω, v.1 = c • w.1 → L w = lam k ⬝ᵥ w.1 →
        L v = lam k ⬝ᵥ v.1 ∧ f v = c * f w := fun c hc w v hv hw =>
      ⟨by rw [(h.mem_normalized h1).2.2.1 c hc w v hv, hw, hv, dotProduct_smul, smul_eq_mul],
        hf3 c hc w v hv⟩
    have hc : ∀ i, 0 < y.1 i / δ := fun i => div_pos (y.2 i) hδ0
    let b : Ω → PosWeights Ω := fun i =>
      ⟨(y.1 i / δ) • (a i).1, fun j => mul_pos (hc i) ((a i).2 j)⟩
    have hb : ∀ i, L (b i) = lam k ⬝ᵥ (b i).1 ∧ f (b i) = y.1 i / δ * f (a i) := fun i =>
      hsc _ (hc i) (a i) (b i) rfl (ha i)
    have hsum : ∀ T : Finset Ω, T.Nonempty → ∀ z : PosWeights Ω, z.1 = ∑ i ∈ T, (b i).1 →
        L z = lam k ⬝ᵥ z.1 ∧ f z = ∑ i ∈ T, f (b i) := by
      intro T hT
      induction hT using Finset.Nonempty.cons_induction with
      | singleton i =>
        intro z hz
        have : z = b i := Subtype.ext (by simpa using hz)
        rw [this]; simpa using (hb i).1
      | cons i T hi hT ih =>
        intro z hz
        rw [Finset.sum_cons] at hz
        let w : PosWeights Ω := ⟨∑ i ∈ T, (b i).1, fun j => by
          rw [Finset.sum_apply]; exact Finset.sum_pos (fun i _ => (b i).2 j) hT⟩
        obtain ⟨h2, h3⟩ := ih w rfl
        obtain ⟨h4, h5⟩ := hadd k (b i) w z hz (hb i).1 h2
        exact ⟨h4, by rw [h5, h3, Finset.sum_cons]⟩
    -- compare `y + (∑ y_i / δ) p` with the sum of the `b i`
    set σ := ∑ i, y.1 i / δ with hσ
    have hσ0 : 0 < σ := Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty
    let w : PosWeights Ω := ⟨σ • (p k).1, fun j => mul_pos hσ0 ((p k).2 j)⟩
    let z : PosWeights Ω := ⟨y.1 + w.1, fun j => add_pos (y.2 j) (w.2 j)⟩
    obtain ⟨h2, h3⟩ := hsc σ hσ0 (p k) w rfl (h.eq_at k)
    obtain ⟨-, h4⟩ := hadd k y w z rfl hy h2
    have hz : z.1 = ∑ i, (b i).1 := by
      ext j
      simp only [z, w, b, a, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← hσ]
      rw [add_comm]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp; field_simp
      · intro i _ hij; simp [hij.symm]
      · simp
    obtain ⟨-, h5⟩ := hsum Finset.univ Finset.univ_nonempty z hz
    have h6 : f y = ∑ i, f (b i) - σ * f (p k) := by linarith
    rw [h6, hσ, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hb i).2]; ring
  choose u hu using hlin
  -- across a common facet the differences are proportional
  have hfacet : ∀ j k, ∀ q : PosWeights Ω, j ≠ k → lam j ⬝ᵥ q.1 = lam k ⬝ᵥ q.1 →
      (∀ l, l ≠ j → l ≠ k → lam j ⬝ᵥ q.1 < lam l ⬝ᵥ q.1) →
      ∃ γ : ℝ, u j - u k = γ • (lam j - lam k) := by
    intro j k q hjk hq hlt
    have hne : lam j - lam k ≠ 0 := sub_ne_zero.2 fun h2 => hjk (h.injective h2)
    refine exists_eq_smul_of_ker hne fun x hx => ?_
    have hx' : lam j ⬝ᵥ x = lam k ⬝ᵥ x := by rwa [sub_dotProduct, sub_eq_zero] at hx
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ l, l ≠ j → l ≠ k →
        lam j ⬝ᵥ (q.1 + δ • x) < lam l ⬝ᵥ (q.1 + δ • x) := by
      rw [eventually_all]
      intro l
      by_cases hl : l ≠ j ∧ l ≠ k
      · filter_upwards [eventually_dotProduct_lt (hlt l hl.1 hl.2) x] with δ hδ _ _ using hδ
      · exact Eventually.of_forall fun δ h2 h3 => absurd ⟨h2, h3⟩ hl
    obtain ⟨δ, ⟨hδ, hpos⟩, hδ0⟩ := ((hev.and (eventually_pos q x)).and self_mem_nhdsWithin).exists
    have hδ0 : (0 : ℝ) < δ := hδ0
    have hregion : ∀ z : PosWeights Ω, lam j ⬝ᵥ z.1 = lam k ⬝ᵥ z.1 →
        (∀ l, l ≠ j → l ≠ k → lam j ⬝ᵥ z.1 < lam l ⬝ᵥ z.1) → u j ⬝ᵥ z.1 = u k ⬝ᵥ z.1 := by
      intro z hz hz'
      have h2 : L z = lam j ⬝ᵥ z.1 := h.eq_of_forall_le fun l => by
        by_cases hl : l = j
        · rw [hl]
        by_cases hl' : l = k
        · rw [hl', hz]
        exact (hz' l hl hl').le
      rw [← hu j z h2, ← hu k z (h2.trans hz)]
    have h3 := hregion q hq hlt
    have h4 := hregion ⟨_, hpos⟩ (by simp only [dotProduct_add, dotProduct_smul, hq, hx']) hδ
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, h3, add_right_inj] at h4
    rw [sub_dotProduct, mul_left_cancel₀ hδ0.ne' h4, sub_self]
  obtain ⟨γ, hγ⟩ := hr u hfacet
  -- so `f` is a linear function plus a multiple of `L`
  obtain ⟨k₀, -⟩ := h.exists_eq PosWeights.one
  set v : Ω → ℝ := u k₀ - γ • lam k₀ with hv
  have hrep : ∀ y : PosWeights Ω, f y = v ⬝ᵥ y.1 + γ * L y := by
    intro y
    obtain ⟨k, hk⟩ := h.exists_eq y
    have h2 : u k = v + γ • lam k := by
      have := hγ k k₀
      rw [hv, sub_eq_iff_eq_add.1 this, smul_sub]; abel
    rw [hu k y hk, h2, add_dotProduct, smul_dotProduct, smul_eq_mul, hk]
  -- the linear function vanishes at every unit vector
  have hv0 : v = 0 := by
    ext i
    obtain ⟨k, hk⟩ := h.exists_zero i
    set M := ∑ j, lam k j with hM
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => h.nonneg k j
    set K := (1 / s + |γ|) * M + |∑ j, v j| with hK
    have hK0 : 0 ≤ K := by positivity
    have key : ∀ ε : ℝ, 0 < ε → |v i| ≤ ε * K := by
      intro ε hε
      let y : PosWeights Ω := ⟨Pi.single i 1 + ε • fun _ => 1, fun j => by
        have : (0 : ℝ) ≤ (Pi.single i (1 : ℝ) : Ω → ℝ) j := by
          by_cases hj : j = i <;> simp [hj]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩
      have hdot : ∀ w : Ω → ℝ, w ⬝ᵥ y.1 = w i + ε * ∑ j, w j := fun w => by
        simp only [y, dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
        simp [dotProduct]
      have h2 : L y ≤ ε * M := by
        have := h.le y k
        rwa [hdot, hk, zero_add] at this
      have h3 : 0 ≤ L y := (h.mem_normalized h1).1 y
      have h4 : f y ≤ L y / s := by
        rw [le_div_iff₀ hs]
        have := hL' y
        have := mul_nonneg ht.le (hg1 y)
        linarith
      have h5 := hrep y
      rw [hdot] at h5
      have h6 : v i = f y - γ * L y - ε * ∑ j, v j := by linarith
      rw [h6]
      calc |f y - γ * L y - ε * ∑ j, v j|
          ≤ |f y| + |γ * L y| + |ε * ∑ j, v j| := by
            refine (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
        _ ≤ L y / s + |γ| * L y + ε * |∑ j, v j| := by
            rw [abs_of_nonneg (hf1 y), abs_mul, abs_of_nonneg h3, abs_mul, abs_of_pos hε]
            linarith
        _ = (1 / s + |γ|) * L y + ε * |∑ j, v j| := by ring
        _ ≤ (1 / s + |γ|) * (ε * M) + ε * |∑ j, v j| := by gcongr
        _ = ε * K := by rw [hK]; ring
    by_contra hne
    have hpos : 0 < |v i| := abs_pos.2 hne
    have h2 := key (|v i| / (2 * (K + 1))) (by positivity)
    have h3 : |v i| / (2 * (K + 1)) * K < |v i| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hγ1 : γ = 1 := by
    have := hrep PosWeights.one
    rw [hf4, h1, hv0, zero_dotProduct] at this
    linarith
  funext y
  rw [hrep y, hv0, zero_dotProduct, hγ1]; ring

end MathEconLib.Information
