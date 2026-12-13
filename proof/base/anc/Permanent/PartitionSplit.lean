import Permanent.CompletionWeights

/-! Exact canonical decomposition of a set partition at a distinguished
leaf. This supplies the small-star branch in the correctness recurrence. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

variable {α : Type*} [DecidableEq α] {S B : Finset α}

/-- Remove one whole block, without modifying any other block. -/
def erasePartitionBlock (P : Finpartition S) (hB : B ∈ P.parts) : Finpartition (S \ B) :=
  P.ofSubset (erase_subset B P.parts) (by
    rw [sup_eq_biUnion]
    ext x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hx
      obtain ⟨hCB, hCP⟩ := mem_erase.mp hC
      refine mem_sdiff.mpr ⟨P.subset hCP hxC, ?_⟩
      intro hxB
      exact hCB (P.eq_of_mem_parts hCP hB hxC hxB)
    · intro hx
      obtain ⟨hxS, hxB⟩ := mem_sdiff.mp hx
      obtain ⟨C, hC, hxC⟩ := P.exists_mem hxS
      apply mem_biUnion.mpr
      refine ⟨C, mem_erase.mpr ⟨?_, hC⟩, hxC⟩
      intro he
      exact hxB (he ▸ hxC))

@[simp] theorem erasePartitionBlock_parts (P : Finpartition S) (hB : B ∈ P.parts) :
    (erasePartitionBlock P hB).parts = P.parts.erase B := rfl

/-- Insert a specified nonempty block into a partition of its complement. -/
def insertPartitionBlock (hBS : B ⊆ S) (hB : B.Nonempty)
    (Q : Finpartition (S \ B)) : Finpartition S :=
  Q.extend (by simpa using hB.ne_empty)
    (by exact disjoint_sdiff_self_left) (by exact sdiff_union_of_subset hBS)

@[simp] theorem insertPartitionBlock_parts (hBS : B ⊆ S) (hB : B.Nonempty)
    (Q : Finpartition (S \ B)) :
    (insertPartitionBlock hBS hB Q).parts = insert B Q.parts := rfl

/-- Choosing a fixed whole block leaves an arbitrary partition of its complement. -/
def partitionContainingBlockEquiv (hBS : B ⊆ S) (hB : B.Nonempty) :
    {P : Finpartition S // B ∈ P.parts} ≃ Finpartition (S \ B) where
  toFun P := erasePartitionBlock P.val P.property
  invFun Q := ⟨insertPartitionBlock hBS hB Q, by simp⟩
  left_inv P := by
    apply Subtype.ext
    apply Finpartition.ext
    simp [P.property]
  right_inv Q := by
    apply Finpartition.ext
    have hn : B ∉ Q.parts := by
      intro hBQ
      obtain ⟨x, hx⟩ := hB
      have hh := Q.subset hBQ hx
      exact (mem_sdiff.mp hh).2 hx
    simp [hn]

/-- Partitions with equal block sets agree even when their ambient finite
sets are presented by different expressions. -/
theorem partition_hext {T : Finset α} (P : Finpartition S) (Q : Finpartition T)
    (h : P.parts = Q.parts) : HEq P Q := by
  have hST : S = T := by rw [← P.sup_parts, ← Q.sup_parts, h]
  subst T
  exact heq_of_eq (Finpartition.ext h)

/-- Only finitely many candidate blocks can contain a fixed leaf. -/
instance blocksContainingFintype (S : Finset α) (i : α) :
    Fintype {B : Finset α // B ⊆ S ∧ i ∈ B} :=
  Fintype.ofEquiv {B : Finset α // B ∈ S.powerset.filter (fun B => i ∈ B)}
    (Equiv.subtypeEquivRight (fun B => by simp))

/-- The first block in a canonical construction is the unique block
containing its least uncovered leaf. The rest is freely partitioned. -/
def partitionAtLeafEquiv (i : α) (hi : i ∈ S) :
    Finpartition S ≃
      (B : {B : Finset α // B ⊆ S ∧ i ∈ B}) × Finpartition (S \ B.val) where
  toFun P :=
    ⟨⟨P.part i, P.part_subset i, (P.mem_part_self).mpr hi⟩,
      erasePartitionBlock P ((P.part_mem).mpr hi)⟩
  invFun p := insertPartitionBlock p.1.property.1 ⟨i, p.1.property.2⟩ p.2
  left_inv P := by
    apply Finpartition.ext
    change insert (P.part i) (P.parts.erase (P.part i)) = P.parts
    exact insert_erase ((P.part_mem).mpr hi)
  right_inv p := by
    rcases p with ⟨⟨B, hBS, hiB⟩, Q⟩
    have hpart : (insertPartitionBlock hBS (show B.Nonempty from ⟨i, hiB⟩) Q).part i = B := by
      apply Finpartition.part_eq_of_mem
      · change B ∈ insert B Q.parts
        exact mem_insert_self _ _
      · exact hiB
    apply Sigma.ext
    · exact Subtype.ext hpart
    · apply partition_hext
      change (insert B Q.parts).erase
        ((insertPartitionBlock hBS (show B.Nonempty from ⟨i, hiB⟩) Q).part i) = Q.parts
      rw [hpart]
      have hn : B ∉ Q.parts := by
        intro hBQ
        exact (mem_sdiff.mp (Q.subset hBQ hiB)).2 hiB
      exact erase_insert hn

/-- A partition sum splits exactly at the block of a specified leaf. -/
theorem partition_sum_split {R : Type*} [CommRing R] (i : α) (hi : i ∈ S)
    (w : Finset α → R) :
    (∑ P : Finpartition S, ∏ B ∈ P.parts, w B) =
      ∑ B : {B : Finset α // B ⊆ S ∧ i ∈ B},
        w B.val * ∑ Q : Finpartition (S \ B.val), ∏ C ∈ Q.parts, w C := by
  calc
    _ = ∑ p : (B : {B : Finset α // B ⊆ S ∧ i ∈ B}) × Finpartition (S \ B.val),
        ∏ C ∈ (insertPartitionBlock p.1.property.1 ⟨i, p.1.property.2⟩ p.2).parts, w C := by
      apply Fintype.sum_equiv (partitionAtLeafEquiv i hi)
      intro P
      congr 1
      change P.parts = insert (P.part i) (P.parts.erase (P.part i))
      exact (insert_erase ((P.part_mem).mpr hi)).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro B _
      rw [mul_sum]
      apply sum_congr rfl
      intro Q _
      change (∏ C ∈ insert B.val Q.parts, w C) = _
      apply prod_insert
      intro hBQ
      exact (mem_sdiff.mp (Q.subset hBQ B.property.2)).2 B.property.2

end
end Permanent
