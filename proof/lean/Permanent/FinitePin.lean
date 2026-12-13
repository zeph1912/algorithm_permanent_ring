import Permanent.FiniteContinuation

/-! Pins on unmarked labels are auxiliary normalization data. They do not
affect the continuation, and therefore need not be stored in merged states. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

variable {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]

/-- Change only the forced values of absent labels. -/
def rebaseOutside (S : Finset α) (pin f : α → β) : α → β :=
  fun x => if x ∈ S then f x else pin x

omit [Fintype α] [Fintype β] in
/-- Inside the remaining subset, only pins on marked labels are relevant. -/
theorem rebaseOutside_valid {S : Finset α} (r : ℕ) (P : Finpartition S)
    (marked : Finset α) (hMS : marked ⊆ S) (pin pin' f : α → β)
    (hpin : ∀ x ∈ marked, pin x = pin' x)
    (hv : FiniteMarkedValid r P marked pin f) :
    FiniteMarkedValid r P marked pin' (rebaseOutside S pin' f) := by
  refine ⟨?_, ?_, hv.2.2.1, ?_⟩
  · intro B hB x hx y hy
    have hxS := P.subset hB hx
    have hyS := P.subset hB hy
    simpa [rebaseOutside, hxS, hyS] using hv.1 B hB x hx y hy
  · intro x hx
    have hxS := hMS hx
    simpa [rebaseOutside, hxS, hpin x hx] using hv.2.1 x hx
  · intro x hx
    simp [rebaseOutside, hx]

def pinChangeEquiv {S : Finset α} (r : ℕ) (P : Finpartition S)
    (marked : Finset α) (hMS : marked ⊆ S) (pin pin' : α → β)
    (hpin : ∀ x ∈ marked, pin x = pin' x) :
    {f : α → β // FiniteMarkedValid r P marked pin f} ≃
      {f : α → β // FiniteMarkedValid r P marked pin' f} where
  toFun f := ⟨rebaseOutside S pin' f.val, rebaseOutside_valid r P marked hMS pin pin' f.val hpin f.property⟩
  invFun f := ⟨rebaseOutside S pin f.val, rebaseOutside_valid r P marked hMS pin' pin f.val
    (fun x hx => (hpin x hx).symm) f.property⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · simp [rebaseOutside, hx]
    · simpa [rebaseOutside, hx] using (f.property.2.2.2 x hx).symm
  right_inv f := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · simp [rebaseOutside, hx]
    · simpa [rebaseOutside, hx] using (f.property.2.2.2 x hx).symm

/-- The weighted assignment sum ignores all pins outside the marked set. -/
theorem finite_marked_assignment_pin_congr {S : Finset α} (r : ℕ) (P : Finpartition S)
    (marked : Finset α) (hMS : marked ⊆ S) (pin pin' : α → β)
    (hpin : ∀ x ∈ marked, pin x = pin' x) (A : α → β → R) :
    finiteMarkedAssignmentSum r P marked pin A = finiteMarkedAssignmentSum r P marked pin' A := by
  rw [finiteMarkedAssignmentSum_subtype, finiteMarkedAssignmentSum_subtype]
  apply Fintype.sum_equiv (pinChangeEquiv r P marked hMS pin pin' hpin)
  intro f
  apply prod_congr rfl
  intro x hx
  have hxS := (mem_sdiff.mp hx).1
  simp [pinChangeEquiv, rebaseOutside, hxS]

/-- The entire class continuation consequently depends only on marked pins. -/
theorem finite_marked_class_pin_congr {n ℓ : ℕ} (D : ClassData n ℓ)
    (S marked : Finset α) (hMS : marked ⊆ S) (pin pin' : α → β)
    (hpin : ∀ x ∈ marked, pin x = pin' x)
    (a : Fin ℓ → Fin (654958*n + 2)) (A : α → β → R) :
    finiteMarkedClassSum D S marked pin a A = finiteMarkedClassSum D S marked pin' a A := by
  unfold finiteMarkedClassSum
  apply sum_congr rfl
  intro P _
  rw [finite_marked_assignment_pin_congr D.cutoff P marked hMS pin pin' hpin A]

/-- Matrix entries on marked or absent labels are irrelevant: their input
factors have already been supplied by the construction path. -/
theorem finite_marked_assignment_entry_congr {S : Finset α} (r : ℕ) (P : Finpartition S)
    (marked : Finset α) (pin : α → β) (A A' : α → β → R)
    (hA : ∀ x ∈ S \ marked, ∀ j, A x j = A' x j) :
    finiteMarkedAssignmentSum r P marked pin A = finiteMarkedAssignmentSum r P marked pin A' := by
  unfold finiteMarkedAssignmentSum
  apply sum_congr rfl
  intro f _
  by_cases hv : FiniteMarkedValid r P marked pin f
  · rw [ite_eq_left hv, ite_eq_left hv]
    exact prod_congr rfl (fun x hx => hA x hx (f x))
  · rw [ite_eq_right hv, ite_eq_right hv]

theorem finite_marked_class_entry_congr {n ℓ : ℕ} (D : ClassData n ℓ)
    (S marked : Finset α) (pin : α → β) (a : Fin ℓ → Fin (654958*n + 2))
    (A A' : α → β → R) (hA : ∀ x ∈ S \ marked, ∀ j, A x j = A' x j) :
    finiteMarkedClassSum D S marked pin a A = finiteMarkedClassSum D S marked pin a A' := by
  unfold finiteMarkedClassSum
  apply sum_congr rfl
  intro P _
  rw [finite_marked_assignment_entry_congr D.cutoff P marked pin A A' hA]

end
end Permanent
