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

/-- Small stars which still contribute to an earlier cutoff test. -/
def remainingSmallCount {n ℓ : ℕ} {S : Finset α} (D : ClassData n ℓ)
    (P : Finpartition S) (s : Fin ℓ) : ℕ :=
  (P.parts.filter fun B => B.card ≤ D.cutoff ∧ D.tests s < B.card).card

/-- The terminal large-star count is added to every remaining test. -/
def ClassPartitionValid {n ℓ : ℕ} {S : Finset α} (D : ClassData n ℓ)
    (P : Finpartition S) (a : Fin ℓ → Fin (n + 2)) : Prop :=
  largeStarCount D.cutoff P ≤ D.maxLarge ∧
    ∀ s, (a s).val ≤ largeStarCount D.cutoff P + remainingSmallCount D P s

theorem cutoff_star_count_split {n ℓ : ℕ} (D : ClassData n ℓ)
    (P : Finpartition (univ : Finset α)) (s : Fin ℓ) (hs : D.tests s < D.cutoff) :
    largeStarCount (D.tests s) P = largeStarCount D.cutoff P + remainingSmallCount D P s := by
  have hc := card_filter_add_card_filter_not (s := P.parts.filter (fun B => D.tests s < B.card))
    (fun B => D.cutoff < B.card)
  have he1 : (P.parts.filter (fun B => D.tests s < B.card)).filter (fun B => D.cutoff < B.card) =
      P.parts.filter (fun B => D.cutoff < B.card) := by
    rw [filter_filter]
    apply filter_congr
    intro B _
    omega
  have he2 : (P.parts.filter (fun B => D.tests s < B.card)).filter (fun B => ¬ D.cutoff < B.card) =
      P.parts.filter (fun B => B.card ≤ D.cutoff ∧ D.tests s < B.card) := by
    rw [filter_filter]
    apply filter_congr
    intro B _
    omega
  rw [he1, he2] at hc
  exact hc.symm

/-- At the source the requirement tests are exactly the stated class filter. -/
theorem class_valid_initial_iff {n ℓ : ℕ} (D : ClassData n ℓ)
    (htests : ∀ s, D.tests s < D.cutoff) (P : Finpartition (univ : Finset α)) :
    ClassPartitionValid D P D.initial.2.2 ↔
      largeStarCount D.cutoff P ≤ D.maxLarge ∧
        ∀ s, (D.threshold s).val < largeStarCount (D.tests s) P := by
  unfold ClassPartitionValid
  constructor
  · intro h
    refine ⟨h.1, fun s => ?_⟩
    have hh := h.2 s
    change (D.threshold s).val + 1 ≤ _ at hh
    rw [cutoff_star_count_split D P s (htests s)]
    omega
  · intro h
    refine ⟨h.1, fun s => ?_⟩
    have hh := h.2 s
    rw [cutoff_star_count_split D P s (htests s)] at hh
    change (D.threshold s).val + 1 ≤ _
    omega

/-- The continuation sum before forgetting the concrete marked leaves. -/
def markedClassSum {n ℓ : ℕ} {β R : Type*} [Fintype β] [DecidableEq β] [CommRing R]
    (D : ClassData n ℓ) (marked : Finset α) (pin : α → β)
    (a : Fin ℓ → Fin (n + 2)) (A : α → β → R) : R :=
  ∑ P : Finpartition (univ : Finset α), if ClassPartitionValid D P a then
    (Monomial.binetMincCoefficient (R := R) P) *
      markedAssignmentSum D.cutoff P marked pin A else 0

/-- The initial continuation is the desired filtered Binet--Minc sum. -/
theorem marked_class_source {n ℓ : ℕ} {β R : Type*}
    [Fintype β] [DecidableEq β] [CommRing R]
    (D : ClassData n ℓ) (htests : ∀ s, D.tests s < D.cutoff)
    (pin : α → β) (A : α → β → R) :
    markedClassSum D ∅ pin D.initial.2.2 A =
      ∑ P : Finpartition (univ : Finset α),
        if largeStarCount D.cutoff P ≤ D.maxLarge ∧
            (∀ s, (D.threshold s).val < largeStarCount (D.tests s) P) then
          Monomial.binetMincCoefficient (R := R) P *
            ∏ B : P.parts, ∑ j : β, ∏ x : B.val, A x.val j else 0 := by
  unfold markedClassSum
  simp_rw [marked_assignment_empty, class_valid_initial_iff D htests]

/-- The entire large-star branch of the filtered Binet--Minc continuation
is the marked-edge sum used by the concrete automaton. -/
theorem marked_class_large_branch {n ℓ : ℕ} {β R : Type*}
    [Fintype β] [DecidableEq β] [CommRing R]
    (D : ClassData n ℓ) (marked : Finset α) (pin : α → β)
    (a : Fin ℓ → Fin (n + 2)) (A : α → β → R) (i : α) (hi : i ∉ marked) :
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
