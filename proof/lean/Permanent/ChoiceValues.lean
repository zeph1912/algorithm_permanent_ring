import Permanent.ChoiceReindex

/-! The scalar weights in the continuation recurrence are precisely the
specializations of the polynomial labels on the concrete class graph. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq

namespace ClassData
variable {n ℓ : ℕ} {R : Type*} [CommRing R]

def evaluate (_D : ClassData n ℓ) (A : Fin n → Fin n → R) : Poly n →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij => A ij.1 ij.2)

def choiceValue (D : ClassData n ℓ) (A : Fin n → Fin n → R) (c : D.Choice) : R :=
  D.evaluate A (D.choiceWeight c)

@[simp] theorem evaluate_C (D : ClassData n ℓ) (A : Fin n → Fin n → R) (z : ℤ) :
    D.evaluate A (MvPolynomial.C z) = (z : R) := by simp [evaluate]

@[simp] theorem evaluate_entry (D : ClassData n ℓ) (A : Fin n → Fin n → R) (i j : Fin n) :
    D.evaluate A (D.entry i.val j) = A i j := by
  simp [evaluate, entry, i.isLt]

theorem evaluate_smallWeight (D : ClassData n ℓ) (A : Fin n → Fin n → R)
    (B : Finset ℕ) (hBN : B ⊆ range n) :
    D.evaluate A (D.smallWeight B) =
      starBlockCoefficient (R := R) (rowSet n B) * ∑ j, ∏ i ∈ rowSet n B, A i j := by
  have hp (j : Fin n) : (∏ i ∈ B, D.evaluate A (D.entry i j)) =
      ∏ i ∈ rowSet n B, A i j := by
    calc
      _ = ∏ i ∈ (rowSet n B).image Fin.val, D.evaluate A (D.entry i j) := by
        rw [imageVal_rowSet n B hBN]
      _ = ∏ i ∈ rowSet n B, D.evaluate A (D.entry i.val j) :=
        prod_image (fun i _ k _ hik => Fin.val_injective hik)
      _ = _ := by simp
  unfold smallWeight
  rw [map_mul, evaluate_C]
  simp only [map_sum, map_prod]
  simp_rw [hp]
  congr 1
  simp [starBlockCoefficient, blockCoefficient, rowSet_card n B hBN]

theorem choiceValue_small (D : ClassData n ℓ) (A : Fin n → Fin n → R)
    (B : {B : Finset ℕ // B ∈ (range n).powerset.filter (fun B => B.card ≤ D.cutoff)}) :
    D.choiceValue A (.inl B) = starBlockCoefficient (R := R) (rowSet n B.val) *
      ∑ j, ∏ i ∈ rowSet n B.val, A i j :=
  D.evaluate_smallWeight A B.val (mem_powerset.mp (mem_filter.mp B.property).1)

@[simp] theorem choiceValue_mark (D : ClassData n ℓ) (A : Fin n → Fin n → R) (i j : Fin n) :
    D.choiceValue A (.inr (i, j)) = A i j := D.evaluate_entry A i j

end ClassData
end
end Permanent
