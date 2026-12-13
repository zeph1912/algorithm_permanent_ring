import Permanent.FinitePin

/-! Relabelling arbitrary remaining subsets, not just full finite universes.
The mapped partition retains its exact block counts and Binet--Minc weight. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

variable {α γ R : Type*} [CommRing R]

def relabelSubsetPartition (e : α ≃ γ) {S : Finset α} (P : Finpartition S) :
    Finpartition (S.map e.toEmbedding) := P.map (finsetLabelIso e)

@[simp] theorem relabelSubsetPartition_parts (e : α ≃ γ) {S : Finset α} (P : Finpartition S) :
    (relabelSubsetPartition e P).parts = P.parts.map (finsetLabelIso e).toEmbedding := rfl

def subsetPartitionLabelEquiv (e : α ≃ γ) (S : Finset α) :
    Finpartition S ≃ Finpartition (S.map e.toEmbedding) where
  toFun := relabelSubsetPartition e
  invFun Q := (relabelSubsetPartition e.symm Q).copy (by simp [map_map])
  left_inv P := by
    apply Finpartition.ext
    simp only [Finpartition.copy_parts, relabelSubsetPartition_parts, map_map]
    have he : ((finsetLabelIso e).toEmbedding.trans (finsetLabelIso e.symm).toEmbedding) =
        Function.Embedding.refl (Finset α) := by
      apply Function.Embedding.ext
      intro B
      exact e.finsetCongr.left_inv B
    rw [he, map_refl]
  right_inv Q := by
    apply Finpartition.ext
    simp only [relabelSubsetPartition_parts, Finpartition.copy_parts, map_map]
    have he : ((finsetLabelIso e.symm).toEmbedding.trans (finsetLabelIso e).toEmbedding) =
        Function.Embedding.refl (Finset γ) := by
      apply Function.Embedding.ext
      intro B
      exact e.finsetCongr.right_inv B
    rw [he, map_refl]

/-- The block of a relabelled leaf is the relabelled original block. -/
theorem relabelSubsetPartition_part (e : α ≃ γ) {S : Finset α} (P : Finpartition S) (x : α) :
    (relabelSubsetPartition e P).part (e x) = (P.part x).map e.toEmbedding := by
  by_cases hx : x ∈ S
  · apply Finpartition.part_eq_of_mem
    · exact mem_map.mpr ⟨P.part x, (P.part_mem).mpr hx, rfl⟩
    · exact mem_map.mpr ⟨x, (P.mem_part_self).mpr hx, rfl⟩
  · have hn : e x ∉ S.map e.toEmbedding := by simpa using hx
    rw [(relabelSubsetPartition e P).part_eq_empty.mpr hn, P.part_eq_empty.mpr hx]
    simp

theorem subset_coefficient_relabel (e : α ≃ γ) {S : Finset α} (P : Finpartition S) :
    Monomial.binetMincCoefficient (R := R) (relabelSubsetPartition e P) =
      Monomial.binetMincCoefficient (R := R) P := by
  simp [Monomial.binetMincCoefficient, relabelSubsetPartition_parts, finsetLabelIso_apply]

theorem subset_class_valid_relabel {n ℓ : ℕ} (D : ClassData n ℓ) (e : α ≃ γ)
    {S : Finset α} (P : Finpartition S) (a : Fin ℓ → Fin (n + 2)) :
    ClassPartitionValid D (relabelSubsetPartition e P) a ↔ ClassPartitionValid D P a := by
  have hq : largeStarCount D.cutoff (relabelSubsetPartition e P) = largeStarCount D.cutoff P := by
    simp [largeStarCount, relabelSubsetPartition_parts, filter_map, finsetLabelIso_apply]
  have hs (s : Fin ℓ) : remainingSmallCount D (relabelSubsetPartition e P) s = remainingSmallCount D P s := by
    simp [remainingSmallCount, relabelSubsetPartition_parts, filter_map, finsetLabelIso_apply]
  simp only [ClassPartitionValid, hq, hs]

end
end Permanent
