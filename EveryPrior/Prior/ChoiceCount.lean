/-
Copyright (c) 2026 Joshua S. Gans, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua S. Gans, Scott Duke Kominers
-/
module

public import EveryPrior.Prior.Choices
public import EveryPrior.Ranking.Count

/-!
# How many binary decisions identify an experiment from choices

This combines Corollary 2(i) with the equivalence of values and choice probabilities.

## Main statements

* `isLeast_card_choiceProb`: if one only observes the optimal choice probabilities at every prior,
  then `⌈log₂ n⌉` suitably chosen binary decisions are necessary and sufficient to distinguish all
  experiments.

## References

* Joshua S. Gans and Scott Duke Kominers (2026), *What a Decision Reveals About an Experiment*,
  Section S.4.1.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Information

universe u w

variable {Ω : Type u} [Fintype Ω] [Nonempty Ω]

/-- The smallest number of binary decisions, with payoffs that differ in every state, whose choice
probabilities at every prior identify every experiment is `⌈log₂ n⌉`. -/
theorem isLeast_card_choiceProb : IsLeast {k : ℕ | ∃ D : Fin k → DecisionProblem Ω Bool,
    (∀ j i, payoffGain (D j) false true i ≠ 0) ∧
      ∀ (X Y : Type w) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
        [StandardBorelSpace Y] (P : Experiment Ω X) (Q : Experiment Ω Y),
        (∀ j π, FullSupport π →
          choiceProb (D j) false true P π = choiceProb (D j) false true Q π) → P ∼ᴮ Q}
    (Nat.clog 2 (Fintype.card Ω)) := by
  have h2 : ∀ a : Bool, a = false ∨ a = true := fun a => by cases a <;> simp
  constructor
  · obtain ⟨f, hf⟩ := exists_identify_of_card_le (Ω := Ω) (k := Nat.clog 2 (Fintype.card Ω))
      (A := Bool) (by simpa using Nat.le_pow_clog one_lt_two _)
    have hη : ∀ j i, payoffGain (DecisionProblem.label (f j)) false true i ≠ 0 := fun j i => by
      change (if true = f j i then (1 : ℝ) else 0) - (if false = f j i then 1 else 0) ≠ 0
      cases f j i <;> simp
    exact ⟨fun j => DecisionProblem.label (f j), hη, fun X Y _ _ _ _ P Q h => hf X Y P Q fun j =>
      (choiceProb_eq_iff_sameValue _ h2 (hη j)).1 (h j)⟩
  · rintro k ⟨D, hη, h⟩
    exact isLeast_card_identify.2 ⟨D, fun X Y _ _ _ _ P Q hPQ =>
      h X Y P Q fun j => (choiceProb_eq_iff_sameValue _ h2 (hη j)).2 (hPQ j)⟩

end MathEconLib.Information
