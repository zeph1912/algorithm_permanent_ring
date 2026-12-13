import Permanent.ClassAutomaton
import Permanent.BinetMinc
import Permanent.CompletionWeights

/-! Exact disjoint assignment to the first passing cutoff, or to the
residual class. This is an algebraic identity over arbitrary commutative
rings and does not assume anything about evaluation algorithms. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq

/-- A forest belongs to the first cutoff whose bound it meets. -/
def FirstPassing {ℓ : ℕ} (passes : Fin ℓ → Prop) (i : Fin ℓ) : Prop :=
  passes i ∧ ∀ j < i, ¬ passes j

def ResidualClass {ℓ : ℕ} (passes : Fin ℓ → Prop) : Prop := ∀ i, ¬ passes i

theorem firstPassing_unique {ℓ : ℕ} {passes : Fin ℓ → Prop} {i j : Fin ℓ}
    (hi : FirstPassing passes i) (hj : FirstPassing passes j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (hj.2 i hij hi.1)
  · exact hij
  · exact False.elim (hi.2 j hij hj.1)

theorem firstPassing_exists {ℓ : ℕ} (passes : Fin ℓ → Prop)
    (h : ∃ i, passes i) : ∃ i, FirstPassing passes i := by
  let F := (univ : Finset (Fin ℓ)).filter passes
  have hF : F.Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  refine ⟨F.min' hF, (mem_filter.mp (F.min'_mem hF)).2, ?_⟩
  intro j hj hp
  have hle := F.min'_le j (mem_filter.mpr ⟨mem_univ _, hp⟩)
  exact (not_lt_of_ge hle) hj

/-- Every term occurs in exactly one class, even if there are no cutoffs. -/
theorem class_indicator_sum {ℓ : ℕ} (passes : Fin ℓ → Prop)
    {R : Type*} [CommRing R] (w : R) :
    (∑ i : Fin ℓ, if FirstPassing passes i then w else 0) +
      (if ResidualClass passes then w else 0) = w := by
  by_cases h : ∃ i, passes i
  · obtain ⟨i, hi⟩ := firstPassing_exists passes h
    have hn : ¬ ResidualClass passes := fun hr => hr i hi.1
    rw [ite_eq_right hn, add_zero, sum_eq_single i]
    · exact ite_eq_left hi
    · intro j _ hji
      exact ite_eq_right (fun hj => hji (firstPassing_unique hj hi))
    · simp
  · have hr : ResidualClass passes := by simpa [ResidualClass] using h
    have he : ∀ i, ¬ FirstPassing passes i := fun i hi => hr i hi.1
    simp [he, hr]

/-- A disjoint decomposition of a finite weighted sum into all early
classes and the residual class. -/
theorem disjoint_class_sum {α R : Type*} [Fintype α] [CommRing R]
    {ℓ : ℕ} (passes : α → Fin ℓ → Prop) (w : α → R) :
    (∑ a, w a) =
      (∑ i : Fin ℓ, ∑ a, if FirstPassing (passes a) i then w a else 0) +
      (∑ a, if ResidualClass (passes a) then w a else 0) := by
  rw [sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  exact (class_indicator_sum (passes a) (w a)).symm

/-- Number of blocks above a cutoff. -/
def largeStarCount {α : Type*} [DecidableEq α] {S : Finset α}
    (r : ℕ) (P : Finpartition S) : ℕ :=
  (P.parts.filter fun B => r < B.card).card

/-- The full Binet--Minc contribution of one star forest. -/
def starForestWeight {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Fin n → R) (P : CompletionPartition n) : R :=
  Monomial.binetMincCoefficient (R := R) P *
    ∏ B ∈ P.parts, ∑ j : Fin n, ∏ i ∈ B, A i j

/-- The permanent is exactly the sum of the disjoint early and residual
Binet--Minc classes used by the actual class data below. -/
theorem permanent_class_decomposition {n ℓ : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Fin n → R) (cutoffs : Fin ℓ → ℕ)
    (H : Fin ℓ → Fin (n + 1)) :
    permanent A =
      (∑ j : Fin ℓ, ∑ P : CompletionPartition n,
        if FirstPassing (fun s => largeStarCount (cutoffs s) P ≤ (H s).val) j then
          starForestWeight A P else 0) +
      (∑ P : CompletionPartition n,
        if ResidualClass (fun s => largeStarCount (cutoffs s) P ≤ (H s).val) then
          starForestWeight A P else 0) := by
  have hbinet : permanent A = ∑ P : CompletionPartition n, starForestWeight A P :=
    binet_minc A
  rw [hbinet]
  exact disjoint_class_sum _ _

namespace ClassData
/-- Data for an early class uses exactly the earlier cutoff tests. -/
def earlyData {n ℓ : ℕ} (cutoffs : Fin ℓ → ℕ) (H : Fin ℓ → Fin (n + 1))
    (i : Fin ℓ) : ClassData n i.val where
  cutoff := cutoffs i
  tests := fun j => cutoffs ⟨j.val, j.isLt.trans i.isLt⟩
  threshold := fun j => H ⟨j.val, j.isLt.trans i.isLt⟩
  maxLarge := (H i).val

/-- Data for the residual class uses all earlier tests and the disjointness cap. -/
def residualData {n ℓ : ℕ} (cutoffs : Fin ℓ → ℕ) (H : Fin ℓ → Fin (n + 1))
    (R : ℕ) : ClassData n ℓ where
  cutoff := R
  tests := cutoffs
  threshold := H
  maxLarge := n / (R + 1)
end ClassData

end
end Permanent
