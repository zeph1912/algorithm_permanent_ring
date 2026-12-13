import Permanent.PartitionWeight
import Permanent.CompletionPolynomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
import FibreProof

/-! Exact integer-polynomial recurrence for signed large-star completions.
The recurrence uses relabeling on every remaining subset. -/
namespace Permanent.CompletionDP
open Finset Polynomial
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

def blockPolynomial (r : ℕ) (B : Finset ℕ) : Polynomial ℤ :=
  if r < B.card then Polynomial.monomial 1 (starBlockCoefficient (R := ℤ) B) else 0

theorem partition_product {S : Finset ℕ} (r : ℕ) (P : Finpartition S) :
    (∏ B ∈ P.parts, blockPolynomial r B) =
      if ∀ B ∈ P.parts, r < B.card then
        Polynomial.monomial P.parts.card (Monomial.binetMincCoefficient (R := ℤ) P) else 0 := by
  by_cases h : ∀ B ∈ P.parts, r < B.card
  · rw [ite_eq_left h]
    calc
      _ = ∏ B ∈ P.parts, Polynomial.monomial 1 (starBlockCoefficient (R := ℤ) B) := by
        apply prod_congr rfl
        intro B hB
        exact ite_eq_left (h B hB)
      _ = _ := by
        rw [prod_integer_monomials]
        simp only [sum_const,smul_eq_mul,mul_one]
        rw [← binet_coefficient_product]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨B,hB,hbad⟩ := h
    apply prod_eq_zero hB
    exact ite_eq_right (by omega)

theorem subset_product (S : Finset ℕ) (r : ℕ) :
    (∑ P : Finpartition S, ∏ B ∈ P.parts, blockPolynomial r B) =
      largeCompletionPolynomial r S.card := by
  simpa only [partition_product] using FibreProof.subset_large_polynomial S r

theorem zero (r : ℕ) : largeCompletionPolynomial r 0 = 1 := by
  let : Unique (Finpartition (∅ : Finset ℕ)) := {
    default := Finpartition.empty (Finset ℕ)
    uniq := by
      intro P
      apply Finpartition.ext
      exact Finpartition.parts_eq_empty_iff.mpr rfl }
  have hh := subset_product (∅ : Finset ℕ) r
  rw [Fintype.sum_unique] at hh
  have hp : (default : Finpartition (∅ : Finset ℕ)).parts = ∅ :=
    Finpartition.parts_eq_empty_iff.mpr rfl
  rw [hp,prod_empty,card_empty] at hh
  exact hh.symm

theorem split (S : Finset ℕ) (r i : ℕ) (hi : i ∈ S) :
    largeCompletionPolynomial r S.card =
      ∑ B : {B : Finset ℕ // B ⊆ S ∧ i ∈ B},
        blockPolynomial r B.val * largeCompletionPolynomial r (S \ B.val).card := by
  rw [← subset_product S r]
  rw [partition_sum_split i hi]
  apply sum_congr rfl
  intro B _
  rw [subset_product]

/-- Removing the distinguished last label identifies its possible blocks
    with all subsets of the remaining d labels. -/
def blockEquiv (d : ℕ) :
    {B : Finset ℕ // B ⊆ range (d+1) ∧ d ∈ B} ≃
      {C : Finset ℕ // C ∈ (range d).powerset} where
  toFun B := ⟨B.val.erase d, mem_powerset.mpr (by
    intro x hx
    obtain ⟨hne,hxB⟩ := mem_erase.mp hx
    have hxn := mem_range.mp (B.property.1 hxB)
    exact mem_range.mpr (by omega))⟩
  invFun C := ⟨insert d C.val, by
    constructor
    · intro x hx
      rcases mem_insert.mp hx with h | h
      · subst x; exact mem_range.mpr (by omega)
      · exact (range_mono (Nat.le_succ d)) ((mem_powerset.mp C.property) h)
    · exact mem_insert_self _ _⟩
  left_inv B := by apply Subtype.ext; exact insert_erase B.property.2
  right_inv C := by
    apply Subtype.ext
    apply erase_insert
    intro hd
    have := mem_range.mp ((mem_powerset.mp C.property) hd)
    omega

theorem subset_recurrence (r d : ℕ) :
    largeCompletionPolynomial r (d+1) =
      ∑ C ∈ (range d).powerset,
        if r < C.card+1 then
          Polynomial.monomial 1 ((-1:ℤ)^C.card * (C.card.factorial:ℤ)) *
            largeCompletionPolynomial r (d-C.card) else 0 := by
  have hh := split (range (d+1)) r d (mem_range.mpr (by omega))
  rw [card_range] at hh
  rw [hh]
  calc
    _ = ∑ C : {C : Finset ℕ // C ∈ (range d).powerset},
        if r < C.val.card+1 then
          Polynomial.monomial 1 ((-1:ℤ)^C.val.card * (C.val.card.factorial:ℤ)) *
            largeCompletionPolynomial r (d-C.val.card) else 0 := by
      apply Fintype.sum_equiv (blockEquiv d)
      intro B
      have hsize : B.val.card = (B.val.erase d).card+1 := by
        rw [card_erase_of_mem B.property.2]
        have hp : 0 < B.val.card := card_pos.mpr ⟨d,B.property.2⟩
        omega
      have hcomp : (range (d+1) \ B.val).card = d-(B.val.erase d).card := by
        rw [card_sdiff_of_subset B.property.1,card_range,hsize]
        omega
      change blockPolynomial r B.val * largeCompletionPolynomial r (range (d+1) \ B.val).card = _
      simp [blockPolynomial,starBlockCoefficient,blockEquiv,hsize,hcomp,ite_mul]
    _ = _ := Finset.sum_coe_sort ((range d).powerset) (fun C : Finset ℕ =>
      if r < C.card+1 then
        Polynomial.monomial 1 ((-1:ℤ)^C.card * (C.card.factorial:ℤ)) *
          largeCompletionPolynomial r (d-C.card) else 0)

theorem recurrence (r d : ℕ) :
    largeCompletionPolynomial r (d+1) =
      ∑ b ∈ range (d+1), if r < b+1 then
        (d.choose b : Polynomial ℤ) * (-1)^b * (b.factorial:Polynomial ℤ) *
          Polynomial.X * largeCompletionPolynomial r (d-b) else 0 := by
  rw [subset_recurrence]
  have hh := Finset.sum_powerset_apply_card (x := range d)
    (fun b => if r < b+1 then
      Polynomial.monomial 1 ((-1:ℤ)^b * (b.factorial:ℤ)) *
        largeCompletionPolynomial r (d-b) else 0)
  rw [card_range] at hh
  rw [hh]
  apply sum_congr rfl
  intro b _
  by_cases hb : r < b+1
  · rw [ite_eq_left hb]
    simp only [ite_eq_left hb,nsmul_eq_mul]
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp
    ring
  · simp [hb]

#print axioms zero
#print axioms recurrence

end
end Permanent.CompletionDP
