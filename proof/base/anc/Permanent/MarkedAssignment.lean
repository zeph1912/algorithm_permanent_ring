import Permanent.PartitionWeight

/-! The marked-edge identity on actual labelled star forests. Marking
one unused leaf in a large star factors out exactly its matrix entry;
it does not change the forest or identify distinct centre images. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

variable {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommRing R]

def MarkedAssignmentValid (r : ℕ) (P : Finpartition (univ : Finset α))
    (marked : Finset α) (pin f : α → β) : Prop :=
  Monomial.BlockConstant P f ∧ (∀ x ∈ marked, f x = pin x) ∧
    ∀ x ∈ marked, r < (P.part x).card

def markedAssignmentSum (r : ℕ) (P : Finpartition (univ : Finset α))
    (marked : Finset α) (pin : α → β) (A : α → β → R) : R :=
  ∑ f : α → β, if MarkedAssignmentValid r P marked pin f then
    ∏ x ∈ univ \ marked, A x (f x) else 0

omit [Fintype β] [DecidableEq β] in
/-- Marking a large-star leaf adds exactly the constraint on its centre image. -/
theorem marked_valid_insert_iff (r : ℕ) (P : Finpartition (univ : Finset α))
    (marked : Finset α) (pin f : α → β) (i : α) (hi : i ∉ marked)
    (hlarge : r < (P.part i).card) (j : β) :
    MarkedAssignmentValid r P (insert i marked) (Function.update pin i j) f ↔
      MarkedAssignmentValid r P marked pin f ∧ f i = j := by
  constructor
  · intro h
    refine ⟨⟨h.1, ?_, fun x hx => h.2.2 x (mem_insert_of_mem hx)⟩, ?_⟩
    · intro x hx
      have hxi : x ≠ i := fun he => hi (he ▸ hx)
      have hh := h.2.1 x (mem_insert_of_mem hx)
      simpa [Function.update_apply, hxi] using hh
    · simpa using h.2.1 i (mem_insert_self _ _)
  · rintro ⟨h, hij⟩
    refine ⟨h.1, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simpa using hij
      · have hxi : x ≠ i := fun he => hi (he ▸ hx)
        simpa [Function.update_apply, hxi] using h.2.1 x hx
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hlarge
      · exact h.2.2 x hx

omit [Fintype β] [DecidableEq β] in
/-- The input product factors out the newly marked row exactly once. -/
theorem unused_product_insert (marked : Finset α) (i : α) (hi : i ∉ marked)
    (f : α → β) (A : α → β → R) :
    (∏ x ∈ univ \ marked, A x (f x)) =
      A i (f i) * ∏ x ∈ univ \ insert i marked, A x (f x) := by
  have he : (univ \ marked : Finset α) = insert i (univ \ insert i marked) := by
    ext x
    by_cases hxi : x = i <;> simp [hxi, hi]
  rw [he, prod_insert]
  simp

/-- This is the marked-edge recurrence used by the class program, proved
on actual coloured forests before endpoint labels are forgotten. -/
theorem marked_assignment_step (r : ℕ) (P : Finpartition (univ : Finset α))
    (marked : Finset α) (pin : α → β) (A : α → β → R) (i : α) (hi : i ∉ marked)
    (hlarge : r < (P.part i).card) :
    markedAssignmentSum r P marked pin A =
      ∑ j : β, A i j * markedAssignmentSum r P (insert i marked) (Function.update pin i j) A := by
  unfold markedAssignmentSum
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  simp only [marked_valid_insert_iff r P marked pin f i hi hlarge]
  by_cases hv : MarkedAssignmentValid r P marked pin f
  · simp only [hv, true_and, ite_true]
    calc
      _ = A i (f i) * ∏ x ∈ univ \ insert i marked, A x (f x) :=
        unused_product_insert marked i hi f A
      _ = _ := by simp [mul_ite, eq_comm]
  · simp [hv]

omit [DecidableEq β] in
/-- With no marks, the assignment sum is precisely the ordinary star
homomorphism product in Binet--Minc. -/
theorem marked_assignment_empty (r : ℕ) (P : Finpartition (univ : Finset α))
    (pin : α → β) (A : α → β → R) :
    markedAssignmentSum r P ∅ pin A =
      ∏ B : P.parts, ∑ j : β, ∏ x : B.val, A x.val j := by
  have hv (f : α → β) : MarkedAssignmentValid r P ∅ pin f ↔ Monomial.BlockConstant P f := by
    simp [MarkedAssignmentValid]
  unfold markedAssignmentSum
  simp_rw [hv]
  simp only [sdiff_empty]
  rw [Monomial.sum_blockConstant]
  simp_rw [Monomial.prod_partition_assignment]
  exact (Fintype.prod_sum (fun (B : P.parts) (j : β) => ∏ x : B.val, A x.val j)).symm

omit [DecidableEq β] in
/-- At termination every row is marked. The input monomial has already
been supplied by the path, and the remaining assignment weight is one
exactly for a compatible large-star partition. -/
theorem marked_assignment_full (r : ℕ) (P : Finpartition (univ : Finset α))
    (pin : α → β) (A : α → β → R) :
    markedAssignmentSum r P univ pin A =
      if Monomial.BlockConstant P pin ∧ (∀ B ∈ P.parts, r < B.card) then 1 else 0 := by
  have hlarge : (∀ x : α, r < (P.part x).card) ↔
      ∀ B ∈ P.parts, r < B.card := by
    constructor
    · intro h B hB
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
      have he := P.part_eq_of_mem hB hx
      simpa [he] using h x
    · intro h x
      exact h _ ((P.part_mem).mpr (mem_univ x))
  unfold markedAssignmentSum
  simp only [sdiff_self]
  rw [sum_eq_single pin]
  · simp [MarkedAssignmentValid, hlarge]
  · intro f _ hne
    apply ite_eq_right
    intro hv
    have he : f = pin := funext (fun x => hv.2.1 x (mem_univ x))
    exact hne he
  · simp

end
end Permanent
