/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Types with at most `n` elements

`ENat.card α ≤ n` says that `α` is finite and has at most `n` elements.

## Main statements

* `ENat.card_le_coe_iff`, `ENat.card_lt_coe_iff`: this condition in terms of `Finite` and
  `Nat.card`.
* `ENat.exists_forall_eq_or_eq`: a nonempty type with at most two elements.
-/

public section

namespace ENat

variable {α : Type*}

/-- A type has at most `n` elements if and only if it is finite with `Nat.card α ≤ n`. -/
lemma card_le_coe_iff {n : ℕ} : card α ≤ n ↔ Finite α ∧ Nat.card α ≤ n := by
  constructor
  · intro h
    have hfin : Finite α := card_lt_top.1 (h.trans_lt (natCast_lt_top n))
    have := Fintype.ofFinite α
    rw [card_eq_coe_fintype_card, Nat.cast_le] at h
    exact ⟨hfin, by rwa [Nat.card_eq_fintype_card]⟩
  · rintro ⟨_, h⟩
    have := Fintype.ofFinite α
    rwa [card_eq_coe_fintype_card, Nat.cast_le, ← Nat.card_eq_fintype_card]

/-- A type has fewer than `n` elements if and only if it is finite with `Nat.card α < n`. -/
lemma card_lt_coe_iff {n : ℕ} : card α < n ↔ Finite α ∧ Nat.card α < n := by
  constructor
  · intro h
    obtain ⟨hfin, -⟩ := card_le_coe_iff.1 h.le
    have := Fintype.ofFinite α
    rw [card_eq_coe_fintype_card, Nat.cast_lt] at h
    exact ⟨hfin, by rwa [Nat.card_eq_fintype_card]⟩
  · rintro ⟨_, h⟩
    have := Fintype.ofFinite α
    rwa [card_eq_coe_fintype_card, Nat.cast_lt, ← Nat.card_eq_fintype_card]

/-- A nonempty type with at most two elements consists of two (possibly equal) elements. -/
lemma exists_forall_eq_or_eq [Nonempty α] (h : card α ≤ 2) :
    ∃ a₁ a₂ : α, ∀ a, a = a₁ ∨ a = a₂ := by
  obtain ⟨a₁⟩ := ‹Nonempty α›
  by_cases h1 : ∀ a, a = a₁
  · exact ⟨a₁, a₁, fun a => .inl (h1 a)⟩
  · push Not at h1
    obtain ⟨a₂, h3⟩ := h1
    refine ⟨a₁, a₂, fun a => ?_⟩
    by_contra! h4
    have : Finite α := ((card_le_coe_iff (n := 2)).1 h).1
    have := Fintype.ofFinite α
    classical
    have h5 : ({a₁, a₂, a} : Finset α).card ≤ Fintype.card α := Finset.card_le_univ _
    rw [Finset.card_eq_three.2 ⟨a₁, a₂, a, h3.symm, h4.1.symm, h4.2.symm, rfl⟩] at h5
    rw [card_eq_coe_fintype_card] at h
    have h6 : Fintype.card α ≤ 2 := by exact_mod_cast h
    omega

end ENat
