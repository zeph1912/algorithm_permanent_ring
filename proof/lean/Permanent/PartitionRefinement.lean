import Permanent.PartitionSplit

/-! A refinement is exactly an independent partition of each coarse block.
For terminal marked leaves the coarse blocks are the column fibres. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

variable {α : Type*} [DecidableEq α] {S : Finset α}

/-- Extract the fine blocks contained in one coarse block. -/
def partitionInsideBlock (P Q : Finpartition S) (href : Q ≤ P) (A : P.parts) :
    Finpartition A.val :=
  Q.ofSubset (parts := Q.parts.filter (fun B => B ⊆ A.val)) (filter_subset _ _) (by
    rw [sup_eq_biUnion]
    ext x
    constructor
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hB).2 hxB
    · intro hx
      obtain ⟨B, hBQ, hxB⟩ := Q.exists_mem (P.subset A.property hx)
      obtain ⟨C, hCP, hBC⟩ := href hBQ
      have he : C = A.val := P.eq_of_mem_parts hCP A.property (hBC hxB) hx
      apply mem_biUnion.mpr
      exact ⟨B, mem_filter.mpr ⟨hBQ, he ▸ hBC⟩, hxB⟩)

@[simp] theorem partitionInsideBlock_parts (P Q : Finpartition S)
    (href : Q ≤ P) (A : P.parts) :
    (partitionInsideBlock P Q href A).parts = Q.parts.filter (fun B => B ⊆ A.val) := rfl

/-- Juxtapose an independent fine partition of each coarse block. -/
def bindPartitions (P : Finpartition S) (F : (A : P.parts) → Finpartition A.val) : Finpartition S :=
  P.bind (fun A hA => F ⟨A, hA⟩)

theorem bindPartitions_refines (P : Finpartition S) (F : (A : P.parts) → Finpartition A.val) :
    bindPartitions P F ≤ P := by
  intro B hB
  obtain ⟨A, hAP, hBA⟩ := Finpartition.mem_bind.mp hB
  exact ⟨A, hAP, (F ⟨A, hAP⟩).subset hBA⟩

/-- Independent partitions of coarse blocks biject with all refinements. -/
def partitionRefinementEquiv (P : Finpartition S) :
    ((A : P.parts) → Finpartition A.val) ≃ {Q : Finpartition S // Q ≤ P} where
  toFun F := ⟨bindPartitions P F, bindPartitions_refines P F⟩
  invFun Q := partitionInsideBlock P Q.val Q.property
  left_inv F := by
    funext A
    apply Finpartition.ext
    change (bindPartitions P F).parts.filter (fun B => B ⊆ A.val) = (F A).parts
    ext B
    constructor
    · intro hB
      obtain ⟨hBbind, hBA⟩ := mem_filter.mp hB
      obtain ⟨C, hCP, hBC⟩ := Finpartition.mem_bind.mp hBbind
      obtain ⟨x, hxB⟩ := (F ⟨C, hCP⟩).nonempty_of_mem_parts hBC
      have he : C = A.val := P.eq_of_mem_parts hCP A.property
        ((F ⟨C, hCP⟩).subset hBC hxB) (hBA hxB)
      have he' : (⟨C, hCP⟩ : P.parts) = A := Subtype.ext he
      exact he' ▸ hBC
    · intro hBF
      exact mem_filter.mpr ⟨Finpartition.mem_bind.mpr ⟨A.val, A.property, hBF⟩,
        (F A).subset hBF⟩
  right_inv Q := by
    apply Subtype.ext
    apply Finpartition.ext
    ext B
    constructor
    · intro hB
      obtain ⟨A, hAP, hBA⟩ := Finpartition.mem_bind.mp hB
      exact (mem_filter.mp hBA).1
    · intro hBQ
      obtain ⟨A, hAP, hBA⟩ := Q.property hBQ
      exact Finpartition.mem_bind.mpr ⟨A, hAP, mem_filter.mpr ⟨hBQ, hBA⟩⟩

/-- Block counts add over the individual column-fibre partitions. -/
theorem bindPartitions_card (P : Finpartition S) (F : (A : P.parts) → Finpartition A.val) :
    (bindPartitions P F).parts.card = ∑ A : P.parts, (F A).parts.card := by
  rw [bindPartitions, Finpartition.card_bind]
  rfl

/-- Products of block weights factor over the coarse blocks. -/
theorem bindPartitions_prod {R : Type*} [CommRing R] (P : Finpartition S)
    (F : (A : P.parts) → Finpartition A.val) (w : Finset α → R) :
    (∏ B ∈ (bindPartitions P F).parts, w B) =
      ∏ A : P.parts, ∏ B ∈ (F A).parts, w B := by
  change (∏ B ∈ (univ : Finset P.parts).biUnion (fun A => (F A).parts), w B) = _
  apply prod_biUnion
  intro A _ C _ hAC
  apply Finset.disjoint_left.mpr
  intro B hBA hBC
  obtain ⟨x, hxB⟩ := (F A).nonempty_of_mem_parts hBA
  have hne : A.val ≠ C.val := fun h => hAC (Subtype.ext h)
  have hd := P.disjoint A.property C.property hne
  exact disjoint_left.mp hd ((F A).subset hBA hxB) ((F C).subset hBC hxB)

/-- A weighted sum over refinements equals independent weighted sums on
all coarse blocks. At termination these are precisely the marked fibres. -/
theorem refinement_partition_sum {R : Type*} [CommRing R]
    (P : Finpartition S) (w : Finset α → R) :
    (∑ Q : {Q : Finpartition S // Q ≤ P}, ∏ B ∈ Q.val.parts, w B) =
      ∏ A : P.parts, ∑ Q : Finpartition A.val, ∏ B ∈ Q.parts, w B := by
  rw [Fintype.prod_sum]
  symm
  apply Fintype.sum_equiv (partitionRefinementEquiv P)
  intro F
  exact (bindPartitions_prod P F w).symm

end
end Permanent
