import Permanent.MarkedAssignment
import Permanent.ClassDecomposition

/-! The filtered Binet--Minc continuation sum on actual remaining labels.
At the source it is the required class contribution. Its marked branch
is the already checked marked-assignment identity. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

variable {α : Type*} [Fintype α]

/-- Remaining direct and deferred contributions, priced by block size. -/
def totalCharge {n ℓ : ℕ} {S : Finset α} (D : ClassData n ℓ)
    (P : Finpartition S) (s : Fin ℓ) : ℕ :=
  ∑ B ∈ P.parts, D.fee s B.card

def ClassPartitionValid {n ℓ : ℕ} {S : Finset α} (D : ClassData n ℓ)
    (P : Finpartition S) (a : Fin ℓ → Fin (654958*n + 2)) : Prop :=
  D.accepts a (totalCharge D P)

/-- The continuation sum before forgetting the concrete marked leaves. -/
def markedClassSum {n ℓ : ℕ} {β R : Type*} [Fintype β] [DecidableEq β] [CommRing R]
    (D : ClassData n ℓ) (marked : Finset α) (pin : α → β)
    (a : Fin ℓ → Fin (654958*n + 2)) (A : α → β → R) : R :=
  ∑ P : Finpartition (univ : Finset α), if ClassPartitionValid D P a then
    (Monomial.binetMincCoefficient (R := R) P) *
      markedAssignmentSum D.cutoff P marked pin A else 0

/-- The initial continuation is the desired filtered Binet--Minc sum. -/
theorem marked_class_source {n ℓ : ℕ} {β R : Type*}
    [Fintype β] [DecidableEq β] [CommRing R]
    (D : ClassData n ℓ)
    (pin : α → β) (A : α → β → R) :
    markedClassSum D ∅ pin D.initial.2.2 A =
      ∑ P : Finpartition (univ : Finset α),
        if ClassPartitionValid D P D.initial.2.2 then
          Monomial.binetMincCoefficient (R := R) P *
            ∏ B : P.parts, ∑ j : β, ∏ x : B.val, A x.val j else 0 := by
  unfold markedClassSum
  simp_rw [marked_assignment_empty]

/-- The entire large-star branch of the filtered Binet--Minc continuation
is the marked-edge sum used by the concrete automaton. -/
theorem marked_class_large_branch {n ℓ : ℕ} {β R : Type*}
    [Fintype β] [DecidableEq β] [CommRing R]
    (D : ClassData n ℓ) (marked : Finset α) (pin : α → β)
    (a : Fin ℓ → Fin (654958*n + 2)) (A : α → β → R) (i : α) (hi : i ∉ marked) :
    (∑ P : Finpartition (univ : Finset α),
      if ClassPartitionValid D P a ∧ D.cutoff < (P.part i).card then
        Monomial.binetMincCoefficient (R := R) P *
          markedAssignmentSum D.cutoff P marked pin A else 0) =
      ∑ j : β, A i j * markedClassSum D (insert i marked) (Function.update pin i j) a A := by
  unfold markedClassSum
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro P _
  by_cases hv : ClassPartitionValid D P a
  · simp only [ite_eq_left hv]
    by_cases hl : D.cutoff < (P.part i).card
    · rw [ite_eq_left ⟨hv, hl⟩, marked_assignment_step D.cutoff P marked pin A i hi hl, mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    · rw [ite_eq_right (show ¬ (ClassPartitionValid D P a ∧ D.cutoff < (P.part i).card) from
        fun hh => hl hh.2)]
      have hz (j : β) : markedAssignmentSum D.cutoff P (insert i marked)
          (Function.update pin i j) A = 0 := by
        unfold markedAssignmentSum
        apply sum_eq_zero
        intro f _
        apply ite_eq_right
        intro hh
        exact hl (hh.2.2 i (mem_insert_self _ _))
      simp_rw [hz, mul_zero]
      simp
  · simp [hv]

end
end Permanent
