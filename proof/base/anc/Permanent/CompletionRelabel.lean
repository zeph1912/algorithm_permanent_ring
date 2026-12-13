import Permanent.PartitionRelabel

/-! Terminal sums on actual marked leaf sets depend only on endpoint
cardinalities. This is the invariance that makes merging histories sound. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq

/-- Partitions of each marked fibre before forgetting the actual leaf names. -/
abbrev FibrePartitions {n : ℕ} (U : Fin n → Type*) [∀ j, Fintype (U j)]
    [∀ j, DecidableEq (U j)] := (j : Fin n) → Finpartition (univ : Finset (U j))

def terminalPartitionSum {n ℓ : ℕ} (D : ClassData n ℓ) (U : Fin n → Type*)
    [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)] (a : Fin ℓ → ℕ) : ℤ :=
  ∑ P : FibrePartitions U,
    if (∀ j, ∀ B ∈ (P j).parts, D.cutoff < B.card) ∧
        (∑ j, (P j).parts.card) ≤ D.maxLarge ∧
        (∀ s, a s ≤ ∑ j, (P j).parts.card) then
      ∏ j, partitionCoefficient (P j) else 0

/-- Relabel all marked fibres independently; coincidences of centre images
are already represented by belonging to the same fibre. -/
theorem terminalPartitionSum_relabel {n ℓ : ℕ} (D : ClassData n ℓ)
    (U V : Fin n → Type*) [∀ j, Fintype (U j)] [∀ j, Fintype (V j)]
    [∀ j, DecidableEq (U j)] [∀ j, DecidableEq (V j)]
    (e : ∀ j, U j ≃ V j) (a : Fin ℓ → ℕ) :
    terminalPartitionSum D U a = terminalPartitionSum D V a := by
  unfold terminalPartitionSum
  apply Fintype.sum_equiv (Equiv.piCongrRight (fun j => partitionLabelEquiv (e j)))
  intro P
  change _ = if (∀ j, ∀ B ∈ (relabelPartition (e j) (P j)).parts, D.cutoff < B.card) ∧
      (∑ j, (relabelPartition (e j) (P j)).parts.card) ≤ D.maxLarge ∧
      (∀ s, a s ≤ ∑ j, (relabelPartition (e j) (P j)).parts.card) then
    ∏ j, partitionCoefficient (relabelPartition (e j) (P j)) else 0
  simp only [large_partition_relabel, relabelPartition_card, partitionCoefficient_relabel]

/-- On the standard cardinality labels the fibre sum is exactly the
terminal multiplier already installed on the concrete class graph. -/
theorem terminalPartitionSum_fin {n ℓ : ℕ} (D : ClassData n ℓ)
    (d : Fin n → Fin (n + 1)) (a : Fin ℓ → Fin (n + 2)) :
    terminalPartitionSum D (fun j => Fin (d j).val) (fun s => (a s).val) =
      D.completion d a := by
  unfold terminalPartitionSum ClassData.completion
  apply sum_congr rfl
  intro P _
  by_cases hv : validCompletion D d a P
  · have hl : (∀ j, ∀ B ∈ (P j).parts, D.cutoff < B.card) ∧
        (∑ j, (P j).parts.card) ≤ D.maxLarge ∧
        (∀ s, (a s).val ≤ ∑ j, (P j).parts.card) := hv
    rw [ite_eq_left hl, ite_eq_left hv]
    apply prod_congr rfl
    intro j _
    simp [partitionCoefficient, completionCoefficient]
  · have hl : ¬ ((∀ j, ∀ B ∈ (P j).parts, D.cutoff < B.card) ∧
        (∑ j, (P j).parts.card) ≤ D.maxLarge ∧
        (∀ s, (a s).val ≤ ∑ j, (P j).parts.card)) := fun hh => hv hh
    rw [ite_eq_right hl, ite_eq_right hv]

/-- The terminal multiplier is unchanged when an actual marked fibre is
replaced by any enumeration of that many abstract labels. -/
theorem terminalPartitionSum_eq_completion {n ℓ : ℕ} (D : ClassData n ℓ)
    (U : Fin n → Type*) [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
    (d : Fin n → Fin (n + 1)) (a : Fin ℓ → Fin (n + 2))
    (hcard : ∀ j, Fintype.card (U j) = (d j).val) :
    terminalPartitionSum D U (fun s => (a s).val) = D.completion d a := by
  let e (j : Fin n) : U j ≃ Fin (d j).val := Fintype.equivFinOfCardEq (hcard j)
  exact (terminalPartitionSum_relabel D U _ e _).trans (terminalPartitionSum_fin D d a)

end
end Permanent
