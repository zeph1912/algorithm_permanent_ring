import Permanent.CompletionWeights

/-! Relabelling invariance for finite star partitions. The completion sum
can therefore be indexed by cardinalities instead of actual marked labels. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

/-- Equivalences of labels induce order isomorphisms of finite subsets. -/
def finsetLabelIso {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : Finset α ≃o Finset β where
  toEquiv := e.finsetCongr
  map_rel_iff' := fun {_ _} => map_subset_map

@[simp] theorem finsetLabelIso_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (B : Finset α) : finsetLabelIso e B = B.map e.toEmbedding := rfl

/-- Relabel a partition of a whole finite type. -/
def relabelPartition {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (P : Finpartition (univ : Finset α)) : Finpartition (univ : Finset β) :=
  (P.map (finsetLabelIso e)).copy (by simp only [finsetLabelIso_apply, univ_map_equiv_to_embedding])

@[simp] theorem relabelPartition_parts {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (P : Finpartition (univ : Finset α)) :
    (relabelPartition e P).parts = P.parts.map (finsetLabelIso e).toEmbedding := rfl

@[simp] theorem relabelPartition_card {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (P : Finpartition (univ : Finset α)) :
    (relabelPartition e P).parts.card = P.parts.card := by simp

/-- Relabelling is bijective, not just a map between partition sums. -/
def partitionLabelEquiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Finpartition (univ : Finset α) ≃ Finpartition (univ : Finset β) where
  toFun := relabelPartition e
  invFun := relabelPartition e.symm
  left_inv P := by
    apply Finpartition.ext
    simp only [relabelPartition_parts, map_map]
    have he : ((finsetLabelIso e).toEmbedding.trans (finsetLabelIso e.symm).toEmbedding) =
        Function.Embedding.refl (Finset α) := by
      apply Function.Embedding.ext
      intro B
      exact e.finsetCongr.left_inv B
    rw [he, map_refl]
  right_inv P := by
    apply Finpartition.ext
    simp only [relabelPartition_parts, map_map]
    have he : ((finsetLabelIso e.symm).toEmbedding.trans (finsetLabelIso e).toEmbedding) =
        Function.Embedding.refl (Finset β) := by
      apply Function.Embedding.ext
      intro B
      exact e.finsetCongr.right_inv B
    rw [he, map_refl]

/-- Factorial-weighted coefficient on an arbitrary finite label type. -/
def partitionCoefficient {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finpartition (univ : Finset α)) : ℤ :=
  (-1) ^ (Fintype.card α - P.parts.card) *
    ∏ B ∈ P.parts, ((B.card - 1).factorial : ℤ)

theorem partitionCoefficient_relabel {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (P : Finpartition (univ : Finset α)) :
    partitionCoefficient (relabelPartition e P) = partitionCoefficient P := by
  unfold partitionCoefficient
  rw [Fintype.card_congr e, relabelPartition_card]
  congr 1
  simp [finsetLabelIso]

theorem large_partition_relabel {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (r : ℕ)
    (P : Finpartition (univ : Finset α)) :
    (∀ B ∈ (relabelPartition e P).parts, r < B.card) ↔ ∀ B ∈ P.parts, r < B.card := by
  constructor
  · intro h B hB
    have hmem : finsetLabelIso e B ∈ (relabelPartition e P).parts :=
      mem_map.mpr ⟨B, hB, rfl⟩
    simpa using h _ hmem
  · intro h B hB
    obtain ⟨C, hC, rfl⟩ := mem_map.mp hB
    simpa using h C hC

/-- The large-star partition polynomial is independent of leaf names. -/
theorem large_partition_sum_relabel {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (r : ℕ) (weight : ℕ → ℤ) :
    (∑ P : Finpartition (univ : Finset α),
      if ∀ B ∈ P.parts, r < B.card then partitionCoefficient P * weight P.parts.card else 0) =
    (∑ P : Finpartition (univ : Finset β),
      if ∀ B ∈ P.parts, r < B.card then partitionCoefficient P * weight P.parts.card else 0) := by
  apply Fintype.sum_equiv (partitionLabelEquiv e)
  intro P
  change _ = if ∀ B ∈ (relabelPartition e P).parts, r < B.card then
    partitionCoefficient (relabelPartition e P) * weight (relabelPartition e P).parts.card else 0
  simp only [large_partition_relabel, partitionCoefficient_relabel, relabelPartition_card]

end
end Permanent
