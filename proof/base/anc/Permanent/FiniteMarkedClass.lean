import Permanent.FiniteMarkedAssignment
import Permanent.MarkedClassSum

/-! The small-star continuation branch on arbitrary remaining subsets.
The generalized class sum agrees with the existing source sum and its
requirements use exactly the concrete automaton's saturated decrement. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

variable {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]

/-- Saturated requirement decrement for one selected small block. -/
def lowerRequirements {n ℓ : ℕ} (D : ClassData n ℓ)
    (a : Fin ℓ → Fin (n + 2)) (b : ℕ) : Fin ℓ → Fin (n + 2) :=
  fun s => ⟨(a s).val - if D.tests s < b then 1 else 0,
    (Nat.sub_le _ _).trans_lt (a s).isLt⟩

omit [Fintype α] in
/-- A generic filtered block count loses one exactly when the removed block qualifies. -/
theorem partition_filter_count_erase {S B : Finset α} (P : Finpartition S)
    (hB : B ∈ P.parts) (pred : Finset α → Prop) [DecidablePred pred] :
    (P.parts.filter pred).card = ((erasePartitionBlock P hB).parts.filter pred).card +
      (if pred B then 1 else 0) := by
  have he : P.parts = insert B (P.parts.erase B) := (insert_erase hB).symm
  calc
    _ = ((insert B (P.parts.erase B)).filter pred).card := congrArg (fun F : Finset (Finset α) => (F.filter pred).card) he
    _ = _ := by
      by_cases hp : pred B
      · simp only [filter_insert, hp, ite_true, erasePartitionBlock_parts]
        apply card_insert_of_notMem
        simp
      · simp only [filter_insert, hp, ite_false, erasePartitionBlock_parts, add_zero]

omit [Fintype α] in
theorem class_valid_erase_small {n ℓ : ℕ} {S B : Finset α} (D : ClassData n ℓ)
    (P : Finpartition S) (hB : B ∈ P.parts) (hsmall : B.card ≤ D.cutoff)
    (a : Fin ℓ → Fin (n + 2)) :
    ClassPartitionValid D P a ↔
      ClassPartitionValid D (erasePartitionBlock P hB) (lowerRequirements D a B.card) := by
  have hq : largeStarCount D.cutoff P = largeStarCount D.cutoff (erasePartitionBlock P hB) := by
    have hh := partition_filter_count_erase P hB (fun C => D.cutoff < C.card)
    simpa [largeStarCount, not_lt.mpr hsmall] using hh
  have hs (s : Fin ℓ) : remainingSmallCount D P s =
      remainingSmallCount D (erasePartitionBlock P hB) s + (if D.tests s < B.card then 1 else 0) := by
    have hh := partition_filter_count_erase P hB (fun C => C.card ≤ D.cutoff ∧ D.tests s < C.card)
    simpa [remainingSmallCount, hsmall] using hh
  unfold ClassPartitionValid
  simp only [hq]
  constructor
  · intro h
    refine ⟨h.1, fun s => ?_⟩
    have hh := h.2 s
    rw [hs s] at hh
    change (a s).val - (if D.tests s < B.card then 1 else 0) ≤ _
    omega
  · intro h
    refine ⟨h.1, fun s => ?_⟩
    have hh := h.2 s
    change (a s).val - (if D.tests s < B.card then 1 else 0) ≤ _ at hh
    rw [hs s]
    omega

def finiteMarkedClassSum {n ℓ : ℕ} (D : ClassData n ℓ) (S marked : Finset α)
    (pin : α → β) (a : Fin ℓ → Fin (n + 2)) (A : α → β → R) : R :=
  ∑ P : Finpartition S, if ClassPartitionValid D P a then
    Monomial.binetMincCoefficient (R := R) P * finiteMarkedAssignmentSum D.cutoff P marked pin A else 0

theorem finiteMarkedClassSum_univ {n ℓ : ℕ} (D : ClassData n ℓ)
    (marked : Finset α) (pin : α → β) (a : Fin ℓ → Fin (n + 2)) (A : α → β → R) :
    finiteMarkedClassSum D univ marked pin a A = markedClassSum D marked pin a A := by
  unfold finiteMarkedClassSum markedClassSum
  simp_rw [finiteMarkedAssignmentSum_univ]

/-- Inserting a small block multiplies the filtered continuation by its
star weight and decrements exactly the tests to which that block contributes. -/
theorem finite_marked_class_insert {n ℓ : ℕ} {S B : Finset α} (D : ClassData n ℓ)
    (hBS : B ⊆ S) (hB : B.Nonempty) (hsmall : B.card ≤ D.cutoff)
    (marked : Finset α) (hMS : marked ⊆ S) (hBM : Disjoint B marked)
    (pin : α → β) (a : Fin ℓ → Fin (n + 2)) (A : α → β → R)
    (Q : Finpartition (S \ B)) :
    (if ClassPartitionValid D (insertPartitionBlock hBS hB Q) a then
      Monomial.binetMincCoefficient (R := R) (insertPartitionBlock hBS hB Q) *
        finiteMarkedAssignmentSum D.cutoff (insertPartitionBlock hBS hB Q) marked pin A else 0) =
    (starBlockCoefficient (R := R) B * (∑ j : β, ∏ x ∈ B, A x j)) *
      (if ClassPartitionValid D Q (lowerRequirements D a B.card) then
        Monomial.binetMincCoefficient (R := R) Q *
          finiteMarkedAssignmentSum D.cutoff Q marked pin A else 0) := by
  let P := insertPartitionBlock hBS hB Q
  have hBP : B ∈ P.parts := by change B ∈ insert B Q.parts; exact mem_insert_self _ _
  have heQ : erasePartitionBlock P hBP = Q := by
    apply Finpartition.ext
    change (insert B Q.parts).erase B = Q.parts
    have hn : B ∉ Q.parts := by
      intro hBQ
      obtain ⟨i, hi⟩ := hB
      exact (mem_sdiff.mp (Q.subset hBQ hi)).2 hi
    exact erase_insert hn
  have hv := class_valid_erase_small D P hBP hsmall a
  rw [heQ] at hv
  have hc := binet_coefficient_erase (R := R) P hBP
  rw [heQ] at hc
  have ha := finite_marked_assignment_small D.cutoff P hBP marked hMS hBM pin A
  rw [heQ] at ha
  by_cases hvalid : ClassPartitionValid D Q (lowerRequirements D a B.card)
  · rw [ite_eq_left (hv.mpr hvalid), ite_eq_left hvalid, hc, ha]
    ring
  · rw [ite_eq_right (fun hh => hvalid (hv.mp hh)), ite_eq_right hvalid, mul_zero]

/-- The whole small-star branch is exactly the small-block choice sum,
including exclusion of blocks touching marks and saturated test updates. -/
theorem finite_marked_class_small_branch {n ℓ : ℕ} (D : ClassData n ℓ)
    (S marked : Finset α) (hMS : marked ⊆ S) (pin : α → β)
    (a : Fin ℓ → Fin (n + 2)) (A : α → β → R) (i : α) (hi : i ∈ S) :
    (∑ P : Finpartition S,
      if ClassPartitionValid D P a ∧ (P.part i).card ≤ D.cutoff then
        Monomial.binetMincCoefficient (R := R) P *
          finiteMarkedAssignmentSum D.cutoff P marked pin A else 0) =
      ∑ B : {B : Finset α // B ⊆ S ∧ i ∈ B},
        if B.val.card ≤ D.cutoff ∧ Disjoint B.val marked then
          (starBlockCoefficient (R := R) B.val * (∑ j : β, ∏ x ∈ B.val, A x j)) *
            finiteMarkedClassSum D (S \ B.val) marked pin (lowerRequirements D a B.val.card) A else 0 := by
  let W (P : Finpartition S) : R :=
    if ClassPartitionValid D P a ∧ (P.part i).card ≤ D.cutoff then
      Monomial.binetMincCoefficient (R := R) P *
        finiteMarkedAssignmentSum D.cutoff P marked pin A else 0
  have heq : (∑ P : Finpartition S, W P) =
      ∑ p : (B : {B : Finset α // B ⊆ S ∧ i ∈ B}) × Finpartition (S \ B.val),
        W (insertPartitionBlock p.1.property.1 ⟨i, p.1.property.2⟩ p.2) := by
    apply Fintype.sum_equiv (partitionAtLeafEquiv i hi)
    intro P
    exact congrArg W ((partitionAtLeafEquiv i hi).symm_apply_apply P).symm
  change (∑ P : Finpartition S, W P) = _
  rw [heq, Fintype.sum_sigma]
  apply sum_congr rfl
  intro B _
  have hpart (Q : Finpartition (S \ B.val)) :
      (insertPartitionBlock B.property.1 (show B.val.Nonempty from ⟨i, B.property.2⟩) Q).part i = B.val := by
    apply Finpartition.part_eq_of_mem
    · change B.val ∈ insert B.val Q.parts
      exact mem_insert_self _ _
    · exact B.property.2
  dsimp only [W]
  simp only [hpart]
  by_cases hsmall : B.val.card ≤ D.cutoff
  · simp only [hsmall, true_and, and_true]
    by_cases hBM : Disjoint B.val marked
    · rw [ite_eq_left hBM]
      simp_rw [finite_marked_class_insert D B.property.1
        (show B.val.Nonempty from ⟨i, B.property.2⟩) hsmall marked hMS hBM pin a A]
      rw [← mul_sum]
      rfl
    · rw [ite_eq_right hBM]
      apply sum_eq_zero
      intro Q _
      have hBP : B.val ∈ (insertPartitionBlock B.property.1
          (show B.val.Nonempty from ⟨i, B.property.2⟩) Q).parts := by
        change B.val ∈ insert B.val Q.parts
        exact mem_insert_self _ _
      rw [finite_marked_assignment_zero_of_small_mark D.cutoff _ hBP hsmall marked hBM pin A, mul_zero]
      split_ifs <;> rfl
  · simp [hsmall]

end
end Permanent
