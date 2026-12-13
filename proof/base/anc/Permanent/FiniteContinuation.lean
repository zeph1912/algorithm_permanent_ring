import Permanent.FiniteMarkedClass

/-! The complete local recurrence for the filtered Binet--Minc continuation.
It consists exactly of the automaton's small-star and marked-edge choices. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

variable {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]

theorem finite_marked_class_large_branch {n ℓ : ℕ} (D : ClassData n ℓ)
    (S marked : Finset α) (pin : α → β) (a : Fin ℓ → Fin (n + 2))
    (A : α → β → R) (i : α) (hiS : i ∈ S) (hiM : i ∉ marked) :
    (∑ P : Finpartition S,
      if ClassPartitionValid D P a ∧ D.cutoff < (P.part i).card then
        Monomial.binetMincCoefficient (R := R) P *
          finiteMarkedAssignmentSum D.cutoff P marked pin A else 0) =
      ∑ j : β, A i j * finiteMarkedClassSum D S (insert i marked) (Function.update pin i j) a A := by
  unfold finiteMarkedClassSum
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro P _
  by_cases hv : ClassPartitionValid D P a
  · simp only [ite_eq_left hv]
    by_cases hl : D.cutoff < (P.part i).card
    · rw [ite_eq_left ⟨hv, hl⟩,
        finite_marked_assignment_mark D.cutoff P marked pin A i hiS hiM hl, mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    · rw [ite_eq_right (show ¬ (ClassPartitionValid D P a ∧ D.cutoff < (P.part i).card) from
        fun hh => hl hh.2)]
      have hz (j : β) : finiteMarkedAssignmentSum D.cutoff P (insert i marked)
          (Function.update pin i j) A = 0 := by
        unfold finiteMarkedAssignmentSum
        apply sum_eq_zero
        intro f _
        apply ite_eq_right
        intro hh
        exact hl (hh.2.2.1 i (mem_insert_self _ _))
      simp_rw [hz, mul_zero]
      simp
  · simp [hv]

/-- This is the full class-program recurrence, before quotienting marked
leaf names by their endpoint counts. It holds for every unmarked leaf i. -/
theorem finite_marked_class_recurrence {n ℓ : ℕ} (D : ClassData n ℓ)
    (S marked : Finset α) (hMS : marked ⊆ S) (pin : α → β)
    (a : Fin ℓ → Fin (n + 2)) (A : α → β → R)
    (i : α) (hiS : i ∈ S) (hiM : i ∉ marked) :
    finiteMarkedClassSum D S marked pin a A =
      (∑ B : {B : Finset α // B ⊆ S ∧ i ∈ B},
        if B.val.card ≤ D.cutoff ∧ Disjoint B.val marked then
          (starBlockCoefficient (R := R) B.val * (∑ j : β, ∏ x ∈ B.val, A x j)) *
            finiteMarkedClassSum D (S \ B.val) marked pin (lowerRequirements D a B.val.card) A else 0) +
      (∑ j : β, A i j * finiteMarkedClassSum D S (insert i marked) (Function.update pin i j) a A) := by
  rw [← finite_marked_class_small_branch D S marked hMS pin a A i hiS,
    ← finite_marked_class_large_branch D S marked pin a A i hiS hiM,
    ← sum_add_distrib]
  unfold finiteMarkedClassSum
  apply sum_congr rfl
  intro P _
  by_cases hv : ClassPartitionValid D P a <;>
    by_cases hs : (P.part i).card ≤ D.cutoff <;> simp [hv, hs, not_lt.mpr, Nat.lt_of_not_ge]

/-- The terminal boundary condition is the accepted sum of compatible
large-star partitions, with no remaining input-entry factors. -/
theorem finite_marked_class_terminal {n ℓ : ℕ} (D : ClassData n ℓ) (S : Finset α)
    (pin : α → β) (a : Fin ℓ → Fin (n + 2)) (A : α → β → R) :
    finiteMarkedClassSum D S S pin a A =
      ∑ P : Finpartition S,
        if (∀ B ∈ P.parts, D.cutoff < B.card) ∧ ConstantOnParts P pin ∧
            P.parts.card ≤ D.maxLarge ∧ (∀ s, (a s).val ≤ P.parts.card) then
          Monomial.binetMincCoefficient (R := R) P else 0 := by
  unfold finiteMarkedClassSum
  apply sum_congr rfl
  intro P _
  rw [finite_marked_assignment_terminal]
  by_cases hl : ∀ B ∈ P.parts, D.cutoff < B.card
  · have hq : largeStarCount D.cutoff P = P.parts.card := by
      unfold largeStarCount
      rw [filter_true_of_mem hl]
    have hs (s : Fin ℓ) : remainingSmallCount D P s = 0 := by
      unfold remainingSmallCount
      rw [filter_eq_empty_iff.mpr]
      · rfl
      · intro B hB hh
        have := hl B hB
        omega
    simp only [ClassPartitionValid, hq, hs, Nat.add_zero]
    by_cases hv : P.parts.card ≤ D.maxLarge ∧ ∀ s, (a s).val ≤ P.parts.card
    · rw [ite_eq_left hv]
      by_cases hc : ConstantOnParts P pin
      · rw [ite_eq_left ⟨hc, hl⟩, mul_one, ite_eq_left ⟨hl, hc, hv.1, hv.2⟩]
      · rw [ite_eq_right (fun hh => hc hh.1), mul_zero,
          ite_eq_right (fun hh => hc hh.2.1)]
    · rw [ite_eq_right hv, ite_eq_right (fun hh => hv hh.2.2)]
  · simp [hl]

/-- The abstract decrement in the recurrence is exactly the requirement
vector stored by a concrete small-star transition. -/
theorem smallTarget_lowerRequirements {n ℓ : ℕ} (D : ClassData n ℓ)
    (st : State n ℓ) (B : Finset ℕ) :
    (D.smallTarget st B).2.2 = lowerRequirements D st.2.2 B.card := rfl

end
end Permanent
