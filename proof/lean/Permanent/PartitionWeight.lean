import Permanent.PartitionRelabel
import Permanent.PartitionSplit
import Permanent.PartitionRefinement

/-! Multiplicativity of Binet--Minc weights under the exact partition
bijections, over every commutative ring and without divisions. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

variable {α R : Type*} [DecidableEq α] [CommRing R]

/-- The signed cyclic-order weight of a nonempty star block. -/
def starBlockCoefficient (B : Finset α) : R :=
  (-1) ^ (B.card - 1) * ((B.card - 1).factorial : R)

/-- The usual global sign/factorial coefficient is exactly the product
of individual star-block coefficients. -/
theorem binet_coefficient_product {S : Finset α} (P : Finpartition S) :
    Monomial.binetMincCoefficient (R := R) P =
      ∏ B ∈ P.parts, starBlockCoefficient (R := R) B := by
  unfold Monomial.binetMincCoefficient starBlockCoefficient
  rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  have hcard : (∑ B ∈ P.parts, (B.card - 1)) = S.card - P.parts.card := by
    rw [sum_tsub_distrib P.parts (fun B hB => (P.nonempty_of_mem_parts hB).card_pos),
      P.sum_card_parts]
    simp
  rw [hcard]

/-- Removing one block factors out precisely its local Binet--Minc weight. -/
theorem binet_coefficient_erase {S B : Finset α} (P : Finpartition S)
    (hB : B ∈ P.parts) :
    Monomial.binetMincCoefficient (R := R) P =
      starBlockCoefficient (R := R) B *
        Monomial.binetMincCoefficient (R := R) (erasePartitionBlock P hB) := by
  rw [binet_coefficient_product, binet_coefficient_product, erasePartitionBlock_parts]
  exact (mul_prod_erase _ _ hB).symm

/-- Binet--Minc coefficients factor across any coarse partition. -/
theorem binet_coefficient_bind {S : Finset α} (P : Finpartition S)
    (F : (A : P.parts) → Finpartition A.val) :
    Monomial.binetMincCoefficient (R := R) (bindPartitions P F) =
      ∏ A : P.parts, Monomial.binetMincCoefficient (R := R) (F A) := by
  simp_rw [binet_coefficient_product]
  exact bindPartitions_prod P F _

/-- The weighted star-forest sum splits at the next canonical block,
with exactly the edge weight used by the small-star choices. -/
theorem binet_partition_sum_split {S : Finset α} (i : α) (hi : i ∈ S)
    (w : Finset α → R) :
    (∑ P : Finpartition S, Monomial.binetMincCoefficient (R := R) P * ∏ B ∈ P.parts, w B) =
      ∑ B : {B : Finset α // B ⊆ S ∧ i ∈ B},
        (starBlockCoefficient (R := R) B.val * w B.val) *
          ∑ Q : Finpartition (S \ B.val),
            Monomial.binetMincCoefficient (R := R) Q * ∏ C ∈ Q.parts, w C := by
  simp_rw [binet_coefficient_product, ← prod_mul_distrib]
  exact partition_sum_split i hi _

end
end Permanent
