import Permanent.ABP
import Monomial.BinetMinc

/-! Bridge from the existing checked Binet--Minc identity to the exact
row-indexed square permanent used in this paper. -/
namespace Permanent
open Finset
open scoped Classical

/-- On a finite square matrix, the injection sum is the permutation sum. -/
theorem permanent_eq_rectangular {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Fin n → R) : permanent A = Monomial.rectangularPermanent A := by
  classical
  unfold permanent Monomial.rectangularPermanent
  exact (Fintype.sum_equiv (Equiv.embeddingEquivOfFinite (Fin n))
    (fun e => ∏ i, A i (e i)) (fun σ => ∏ i, A i (σ i)) (fun _ => rfl)).symm

/-- Factorial-weighted star-forest expansion, valid over every commutative
ring, including positive characteristic and the zero ring. -/
theorem binet_minc {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Fin n → R) :
    permanent A =
      (letI : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
       ∑ P : Finpartition (univ : Finset (Fin n)),
         Monomial.binetMincCoefficient (R := R) P *
           ∏ B ∈ P.parts, ∑ j : Fin n, ∏ i ∈ B, A i j) := by
  rw [permanent_eq_rectangular]
  exact Monomial.binet_minc A

end Permanent
