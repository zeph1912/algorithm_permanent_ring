import Permanent.ClassGraph
import Monomial.BinetMinc
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Perm

/-! Terminal integer weights defined as finite sums over large-star
partitions. Their L1 bound is factorial, so the eventual elementary-label
expansion needs only polynomially many bits per integer weight. No
precomputation or algorithmic recurrence is part of these definitions. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

local instance completionDecidableEq (d : ℕ) : DecidableEq (Fin d) :=
  fun a b => Classical.propDecidable (a = b)

/-- Partitions of a finite label set of the prescribed cardinality. -/
abbrev CompletionPartition (d : ℕ) :=
  letI : DecidableEq (Fin d) := fun a b => Classical.propDecidable (a = b)
  Finpartition (univ : Finset (Fin d))

/-- Binet--Minc coefficient for a completion partition. -/
def completionCoefficient {d : ℕ} (P : CompletionPartition d) : ℤ :=
  (-1) ^ (d - P.parts.card) * ∏ B ∈ P.parts, ((B.card - 1).factorial : ℤ)

/-- Summing absolute Binet--Minc coefficients counts all permutations. -/
theorem completion_coefficient_L1 (d : ℕ) :
    ∑ P : CompletionPartition d, |completionCoefficient P| = (d.factorial : ℤ) := by
  have hcoeff : ∀ P : CompletionPartition d,
      |completionCoefficient P| = (Fintype.card (Monomial.BlockCycleData P) : ℤ) := by
    intro P
    rw [Monomial.card_blockCycleData]
    simp [completionCoefficient, abs_mul, abs_pow, Nat.cast_prod]
    positivity
  simp_rw [hcoeff]
  rw [← Nat.cast_sum, ← Fintype.card_sigma]
  have hc := Fintype.card_congr (Monomial.blockCyclesEquivPerm (α := Fin d))
  rw [hc]
  simp [Fintype.card_perm]

/-- A tuple of large-star partitions, one for each occupied right image. -/
abbrev CompletionTuple {n : ℕ} (d : Fin n → Fin (n + 1)) :=
  (j : Fin n) → CompletionPartition (d j).val

def completionStarCount {n : ℕ} {d : Fin n → Fin (n + 1)}
    (P : CompletionTuple d) : ℕ := ∑ j, (P j).parts.card


end
end Permanent
