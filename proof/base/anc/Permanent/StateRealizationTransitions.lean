import Permanent.StateContinuation

/-! Transport the representative-row realizations along the concrete
stored-state transitions. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq

namespace MarkedRealization
variable {α β : Type*} [Fintype α] [Fintype β]
    {C C' : Finset α} {d d' : β → ℕ}

/-- Change only equal labels in the type of a realization. Its actual
marked set and pin function remain definitionally unchanged. -/
def transport (T : MarkedRealization C d) (hC : C = C') (hd : d = d') :
    MarkedRealization C' d' where
  marked := T.marked
  pin := T.pin
  subset := hC ▸ T.subset
  fibre_card := by intro j; rw [← congrFun hd j]; exact T.fibre_card j

omit [Fintype β] in
theorem transport_ground (T : MarkedRealization C d) (hC : C = C') (hd : d = d') :
    (T.transport hC hd).ground = T.ground := by simp [ground, transport, hC]
end MarkedRealization

def rowSet (n : ℕ) (S : Finset ℕ) : Finset (Fin n) := univ.filter fun i => i.val ∈ S

@[simp] theorem mem_rowSet (n : ℕ) (S : Finset ℕ) (i : Fin n) :
    i ∈ rowSet n S ↔ i.val ∈ S := by simp [rowSet]

theorem rowSet_card (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range n) : (rowSet n S).card = S.card :=
  coveredRows_card (n := n) (ℓ := 0) (fun _ => 0, (S, fun _ => 0)) hS

theorem coveredRows_small {n ℓ : ℕ} (D : ClassData n ℓ) (st : State n ℓ) (B : Finset ℕ) :
    coveredRows (D.smallTarget st B) = coveredRows st ∪ rowSet n B := by
  ext i
  simp [coveredRows, rowSet, ClassData.smallTarget]

theorem coveredRows_mark {n ℓ : ℕ} (D : ClassData n ℓ) (st : State n ℓ) (i j : Fin n) :
    coveredRows (D.markedTarget st i j) = insert i (coveredRows st) := by
  ext k
  simp [coveredRows, ClassData.markedTarget, Fin.ext_iff]

theorem endpointValues_mark {n ℓ : ℕ} (D : ClassData n ℓ) (st : State n ℓ)
    (i j : Fin n) (hj : (st.1 j).val < n) :
    (fun k => ((D.markedTarget st i j).1 k).val) =
      MarkedRealization.incrementEndpoint (fun k => (st.1 k).val) j := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [ClassData.markedTarget, MarkedRealization.incrementEndpoint,
      min_eq_right (by omega : (st.1 j).val + 1 ≤ n)]
  · simp [ClassData.markedTarget, MarkedRealization.incrementEndpoint, hk]

/-- Reuse the same representatives when a small star is covered. -/
def smallStateRealization {n ℓ : ℕ} (D : ClassData n ℓ) (st : State n ℓ)
    (T : StateRealization st) (B : Finset ℕ) : StateRealization (D.smallTarget st B) :=
  (T.coverBlock (rowSet n B)).transport (coveredRows_small D st B).symm rfl

/-- Move the newly covered row into its selected endpoint fibre. -/
def markedStateRealization {n ℓ : ℕ} (D : ClassData n ℓ) (st : State n ℓ)
    (T : StateRealization st) (i j : Fin n) (hi : i.val ∉ st.2.1) (hj : (st.1 j).val < n) :
    StateRealization (D.markedTarget st i j) :=
  (T.markRow i (by simpa using hi) j).transport (coveredRows_mark D st i j).symm
    (endpointValues_mark D st i j hj).symm

theorem smallStateRealization_ground {n ℓ : ℕ} (D : ClassData n ℓ) (st : State n ℓ)
    (T : StateRealization st) (B : Finset ℕ) (hB : Disjoint B st.2.1) :
    (smallStateRealization D st T B).ground = T.ground \ rowSet n B := by
  change (univ \ coveredRows (D.smallTarget st B)) ∪ T.marked = T.ground \ rowSet n B
  rw [coveredRows_small]
  change (T.coverBlock (rowSet n B)).ground = T.ground \ rowSet n B
  apply MarkedRealization.coverBlock_ground
  apply disjoint_left.mpr
  intro i hiB hiS
  exact disjoint_left.mp hB ((mem_rowSet n B i).mp hiB) ((mem_coveredRows st i).mp hiS)

theorem markedStateRealization_ground {n ℓ : ℕ} (D : ClassData n ℓ) (st : State n ℓ)
    (T : StateRealization st) (i j : Fin n) (hi : i.val ∉ st.2.1) (hj : (st.1 j).val < n) :
    (markedStateRealization D st T i j hi hj).ground = T.ground := by
  change (univ \ coveredRows (D.markedTarget st i j)) ∪ insert i T.marked = T.ground
  rw [coveredRows_mark]
  exact T.markRow_ground i (by simpa using hi) j

/-- The stored-state suffix after a small choice is the complementary
continuation in the checked local recurrence. -/
theorem stateContinuation_small {n ℓ : ℕ} {R : Type*} [CommRing R]
    (D : ClassData n ℓ) (st : State n ℓ) (T : StateRealization st) (B : Finset ℕ)
    (hBN : B ⊆ range n) (hBS : Disjoint B st.2.1) (A : Fin n → Fin n → R) :
    stateContinuation D (D.smallTarget st B) A =
      finiteMarkedClassSum D (T.ground \ rowSet n B) T.marked T.pin
        (lowerRequirements D st.2.2 (rowSet n B).card) A := by
  rw [stateContinuation_eq_realization D _ (smallStateRealization D st T B) A,
    smallStateRealization_ground D st T B hBS]
  change finiteMarkedClassSum D _ T.marked T.pin (D.smallTarget st B).2.2 A = _
  rw [smallTarget_lowerRequirements, rowSet_card n B hBN]

theorem stateContinuation_mark {n ℓ : ℕ} {R : Type*} [CommRing R]
    (D : ClassData n ℓ) (st : State n ℓ) (T : StateRealization st)
    (i j : Fin n) (hi : i.val ∉ st.2.1) (hj : (st.1 j).val < n) (A : Fin n → Fin n → R) :
    stateContinuation D (D.markedTarget st i j) A =
      finiteMarkedClassSum D T.ground (insert i T.marked) (Function.update T.pin i j) st.2.2 A := by
  rw [stateContinuation_eq_realization D _ (markedStateRealization D st T i j hi hj) A,
    markedStateRealization_ground]
  rfl

end
end Permanent
