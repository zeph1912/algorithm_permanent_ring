import Permanent.SubsetRelabel

/-! The full marked continuation is invariant under relabelling of its
remaining and marked sets. This is the soundness of forgetting marked
leaf names when two histories reach the same merged state. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

variable {α γ β R : Type*} [Fintype α] [Fintype γ] [Fintype β] [CommRing R]

omit [Fintype α] [Fintype γ] [Fintype β] in
theorem constantOnParts_relabel (e : α ≃ γ) {S : Finset α} (P : Finpartition S) (f : α → β) :
    ConstantOnParts (relabelSubsetPartition e P) (fun y => f (e.symm y)) ↔ ConstantOnParts P f := by
  constructor
  · intro h B hB x hx y hy
    have hmap : finsetLabelIso e B ∈ (relabelSubsetPartition e P).parts :=
      mem_map.mpr ⟨B, hB, rfl⟩
    have hh := h _ hmap (e x) (mem_map_of_mem e.toEmbedding hx)
      (e y) (mem_map_of_mem e.toEmbedding hy)
    simpa using hh
  · intro h B hB x hx y hy
    obtain ⟨C, hC, rfl⟩ := mem_map.mp hB
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    simpa using h C hC u hu v hv

omit [Fintype α] [Fintype γ] [Fintype β] in
theorem finite_marked_valid_relabel (e : α ≃ γ) {S : Finset α} (r : ℕ) (P : Finpartition S)
    (marked : Finset α) (pin f : α → β) :
    FiniteMarkedValid r (relabelSubsetPartition e P) (marked.map e.toEmbedding)
      (fun y => pin (e.symm y)) (fun y => f (e.symm y)) ↔ FiniteMarkedValid r P marked pin f := by
  have hpins : (∀ y ∈ marked.map e.toEmbedding, f (e.symm y) = pin (e.symm y)) ↔
      ∀ x ∈ marked, f x = pin x := by
    simp only [forall_mem_map, Equiv.symm_apply_apply, Equiv.toEmbedding_apply]
  have hlarge : (∀ y ∈ marked.map e.toEmbedding,
      r < ((relabelSubsetPartition e P).part y).card) ↔ ∀ x ∈ marked, r < (P.part x).card := by
    simp only [forall_mem_map, Equiv.toEmbedding_apply, relabelSubsetPartition_part, card_map]
  have hout : (∀ y ∉ S.map e.toEmbedding, f (e.symm y) = pin (e.symm y)) ↔
      ∀ x ∉ S, f x = pin x := by
    constructor
    · intro h x hx
      have hn : e x ∉ S.map e.toEmbedding := by simpa using hx
      simpa using h (e x) hn
    · intro h y hy
      have hn : e.symm y ∉ S := by simpa only [mem_map_equiv] using hy
      exact h _ hn
  simp only [FiniteMarkedValid, constantOnParts_relabel, hpins, hlarge, hout]

/-- Input monomials and valid assignments both transport along the same
label bijection, so the entire weighted assignment sum is preserved. -/
theorem finite_marked_assignment_relabel (e : α ≃ γ) {S : Finset α} (r : ℕ)
    (P : Finpartition S) (marked : Finset α) (pin : α → β) (A : α → β → R) :
    finiteMarkedAssignmentSum r P marked pin A =
      finiteMarkedAssignmentSum r (relabelSubsetPartition e P) (marked.map e.toEmbedding)
        (fun y => pin (e.symm y)) (fun y j => A (e.symm y) j) := by
  unfold finiteMarkedAssignmentSum
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl β))
  intro f
  change (if FiniteMarkedValid r P marked pin f then ∏ x ∈ S \ marked, A x (f x) else 0) =
    (if FiniteMarkedValid r (relabelSubsetPartition e P) (marked.map e.toEmbedding)
      (fun y => pin (e.symm y)) (fun y => f (e.symm y)) then
        ∏ y ∈ S.map e.toEmbedding \ marked.map e.toEmbedding,
          A (e.symm y) (f (e.symm y)) else 0)
  simp only [finite_marked_valid_relabel]
  by_cases hv : FiniteMarkedValid r P marked pin f
  · rw [ite_eq_left hv, ite_eq_left hv, ← Finset.map_sdiff, prod_map]
    simp
  · rw [ite_eq_right hv, ite_eq_right hv]

/-- Relabelling invariance of the full filtered continuation. -/
theorem finite_marked_class_relabel {n ℓ : ℕ} (D : ClassData n ℓ) (e : α ≃ γ)
    (S marked : Finset α) (pin : α → β) (a : Fin ℓ → Fin (654958*n + 2)) (A : α → β → R) :
    finiteMarkedClassSum D S marked pin a A =
      finiteMarkedClassSum D (S.map e.toEmbedding) (marked.map e.toEmbedding)
        (fun y => pin (e.symm y)) a (fun y j => A (e.symm y) j) := by
  unfold finiteMarkedClassSum
  apply Fintype.sum_equiv (subsetPartitionLabelEquiv e S)
  intro P
  change _ = if ClassPartitionValid D (relabelSubsetPartition e P) a then
    Monomial.binetMincCoefficient (R := R) (relabelSubsetPartition e P) *
      finiteMarkedAssignmentSum D.cutoff (relabelSubsetPartition e P) (marked.map e.toEmbedding)
        (fun y => pin (e.symm y)) (fun y j => A (e.symm y) j) else 0
  simp only [subset_class_valid_relabel, subset_coefficient_relabel]
  rw [finite_marked_assignment_relabel e D.cutoff P marked pin A]

end
end Permanent
