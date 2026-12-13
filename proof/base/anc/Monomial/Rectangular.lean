import Mathlib.Tactic.LinearCombination
import Mathlib.Logic.Embedding.Set
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rectangular permanents as sums over injective assignments.
The general collision recurrence is the algebraic starting point for Binet--Minc. -/

namespace Monomial

open Finset
open scoped Classical

noncomputable section

variable {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]

/-- Each injection assigns the labelled rows to distinct columns. -/
def rectangularPermanent (A : α → β → R) : R :=
  ∑ f : α ↪ β, ∏ i, A i (f i)

/-- Separate the newly added row from an injective assignment of the other rows. -/
theorem rectangularPermanent_option (A : Option α → β → R) :
    rectangularPermanent A =
      ∑ f : α ↪ β, (∑ j : {j // j ∉ Set.range f}, A none j.val) *
        ∏ i, A (some i) (f i) := by
  classical
  unfold rectangularPermanent
  calc
    _ = ∑ p : (f : α ↪ β) × {j // j ∉ Set.range f},
        A none p.2.val * ∏ i, A (some i) (p.1 i) := by
      apply Fintype.sum_equiv (Function.Embedding.optionEmbeddingEquiv α β)
      intro f
      simp only [Fintype.prod_option]
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro f _
      rw [sum_mul]

/-- Multiplying a single row by a column-dependent weight inserts that weight
at the column chosen for that row. -/
theorem rectangularPermanent_update (A : α → β → R) (r : β → R) (i : α) :
    rectangularPermanent (Function.update A i (fun j => r j * A i j)) =
      ∑ f : α ↪ β, r (f i) * ∏ j, A j (f j) := by
  classical
  unfold rectangularPermanent
  apply sum_congr rfl
  intro f _
  have heq : (fun j => Function.update A i (fun k => r k * A i k) j (f j)) =
      fun j => (if j = i then r (f j) else 1) * A j (f j) := by
    funext j
    by_cases h : j = i <;> simp [h]
  rw [heq, prod_mul_distrib]
  simp

/-- The row-collision recurrence underlying Binet--Minc: all choices for a new
row, minus the choices colliding with one of the already assigned rows. -/
theorem rectangularPermanent_collision (A : α → β → R) (r : β → R) :
    rectangularPermanent (Option.elim' r A) =
      (∑ j, r j) * rectangularPermanent A -
        ∑ i, rectangularPermanent (Function.update A i (fun j => r j * A i j)) := by
  classical
  have hcompl (f : α ↪ β) :
      (∑ j : {j // j ∉ Set.range f}, r j.val) = (∑ j, r j) - ∑ i, r (f i) := by
    have hsum : (∑ j : Set.range f, r j.val) +
        (∑ j : {j // j ∉ Set.range f}, r j.val) = ∑ j, r j := by
      convert! Fintype.sum_subtype_add_sum_subtype (fun j : β => j ∈ Set.range f) r
    have hrange : (∑ j : Set.range f, r j.val) = ∑ i, r (f i) := by
      symm
      apply Fintype.sum_equiv (Equiv.ofInjective f f.injective)
      intro i
      rfl
    rw [hrange] at hsum
    linear_combination hsum
  rw [rectangularPermanent_option]
  simp only [Option.elim'_none, Option.elim'_some, hcompl, sub_mul, sum_sub_distrib,
    rectangularPermanent_update]
  rw [sum_comm]
  unfold rectangularPermanent
  simp_rw [mul_sum, sum_mul]

end

end Monomial
