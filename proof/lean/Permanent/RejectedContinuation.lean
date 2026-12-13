import Permanent.StateChoiceRecurrence

/-! Rejected labels have zero continuation. These are algebraic zero
identities on the accepted forest sum, so pruning does not depend on
accidental cancellation or on any values of the input matrix. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

/-- Distinct marked centre images require distinct large-star blocks. -/
theorem marked_images_le_large {α β : Type*} [Fintype α] [Fintype β]
    {S : Finset α} (r : ℕ) (P : Finpartition S) (marked : Finset α)
    (hMS : marked ⊆ S) (pin f : α → β) (hv : FiniteMarkedValid r P marked pin f) :
    (marked.image pin).card ≤ largeStarCount r P := by
  let row (j : marked.image pin) : α := Classical.choose (mem_image.mp j.property)
  have hrow (j : marked.image pin) : row j ∈ marked ∧ pin (row j) = j.val :=
    Classical.choose_spec (mem_image.mp j.property)
  let block (j : marked.image pin) : (P.parts.filter fun B => r < B.card) :=
    ⟨P.part (row j), mem_filter.mpr ⟨(P.part_mem).mpr (hMS (hrow j).1), hv.2.2.1 _ (hrow j).1⟩⟩
  have hinj : Function.Injective block := by
    intro j k he
    have heB : P.part (row j) = P.part (row k) := congrArg Subtype.val he
    have hx : row j ∈ P.part (row j) := (P.mem_part_self).mpr (hMS (hrow j).1)
    have hy : row k ∈ P.part (row j) := by rw [heB]; exact (P.mem_part_self).mpr (hMS (hrow k).1)
    have hc := hv.1 _ ((P.part_mem).mpr (hMS (hrow j).1)) _ hx _ hy
    apply Subtype.ext
    calc
      j.val = pin (row j) := (hrow j).2.symm
      _ = f (row j) := (hv.2.1 _ (hrow j).1).symm
      _ = f (row k) := hc
      _ = pin (row k) := hv.2.1 _ (hrow k).1
      _ = k.val := (hrow k).2
  have hh := Fintype.card_le_of_injective block hinj
  rw [Fintype.card_coe (marked.image pin),
    Fintype.card_coe (P.parts.filter (fun B => r < B.card))] at hh
  exact hh

theorem marked_fibre_count_le_large {α β : Type*} [Fintype α] [Fintype β]
    {S : Finset α} (r : ℕ) (P : Finpartition S) (marked : Finset α)
    (hMS : marked ⊆ S) (pin f : α → β) (hv : FiniteMarkedValid r P marked pin f) :
    Nat.card {j : β // ∃ x ∈ marked, pin x = j} ≤ largeStarCount r P := by
  rw [Nat.card_eq_fintype_card]
  let e : {j : β // ∃ x ∈ marked, pin x = j} ≃ (marked.image pin) :=
    Equiv.subtypeEquivRight (fun j => mem_image.symm)
  calc
    _ = Fintype.card (marked.image pin) := Fintype.card_congr e
    _ = (marked.image pin).card := Fintype.card_coe _
    _ ≤ _ := marked_images_le_large r P marked hMS pin f hv

theorem MarkedRealization.fibre_nonempty_iff {α β : Type*} [Fintype α] [Fintype β]
    {covered : Finset α} {d : β → ℕ} (T : MarkedRealization covered d) (j : β) :
    (∃ x ∈ T.marked, T.pin x = j) ↔ 0 < d j := by
  rw [← T.fibre_card j]
  constructor
  · rintro ⟨x, hx, he⟩
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, he⟩⟩
  · intro h
    obtain ⟨x, hx⟩ := card_pos.mp h
    exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

/-- The realization's occupied image set is precisely the stored support. -/
theorem realization_pin_image {n ℓ : ℕ} (st : State n ℓ) (T : StateRealization st) :
    T.marked.image T.pin = endpointSupport st.1 := by
  ext j
  constructor
  · intro hj
    obtain ⟨x, hx, he⟩ := mem_image.mp hj
    have hpos := (T.fibre_nonempty_iff j).mp ⟨x, hx, he⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro hz
    have hv := congrArg Fin.val hz
    change (st.1 j).val = 0 at hv
    omega
  · intro hj
    have hn := (mem_filter.mp hj).2
    have hpos : 0 < (st.1 j).val := by
      by_contra h
      apply hn
      apply Fin.ext
      change (st.1 j).val = 0
      omega
    obtain ⟨x, hx, he⟩ := (T.fibre_nonempty_iff j).mpr hpos
    exact mem_image.mpr ⟨x, hx, he⟩

theorem realization_support_card {n ℓ : ℕ} (st : State n ℓ) (T : StateRealization st) :
    (endpointSupport st.1).card = Nat.card {j : Fin n // ∃ x ∈ T.marked, T.pin x = j} := by
  let e : (endpointSupport st.1) ≃ {j : Fin n // ∃ x ∈ T.marked, T.pin x = j} :=
    Equiv.subtypeEquivRight (fun j => by rw [← realization_pin_image st T, mem_image])
  exact (Nat.card_eq_fintype_card.trans (Fintype.card_coe _)).symm.trans (Nat.card_congr e)

attribute [local instance] completionDecidableEq
/-- The fee test deletes only labels whose accepted completion sum is zero. -/
theorem stateContinuation_zero_of_budget {n ℓ : ℕ} {R : Type*} [CommRing R]
    (D : ClassData n ℓ) (st : State n ℓ) (A : Fin n → Fin n → R)
    (hbad : ¬ D.keep st) : stateContinuation D st A = 0 := by
  by_cases hr : Nonempty (StateRealization st)
  · let T := Classical.choice hr
    rw [stateContinuation_eq_realization D st T A]
    unfold finiteMarkedClassSum
    apply sum_eq_zero
    intro P _
    by_cases hc : ClassPartitionValid D P st.2.2
    · rw [ite_eq_left hc]
      have hz : finiteMarkedAssignmentSum D.cutoff P T.marked T.pin A = 0 := by
        unfold finiteMarkedAssignmentSum
        apply sum_eq_zero
        intro f _
        apply ite_eq_right
        intro hv
        have hh := marked_fibre_count_le_large D.cutoff P T.marked T.marked_subset_ground T.pin f hv
        rw [← realization_support_card st T] at hh
        have hcharge : D.late D.idx * largeStarCount D.cutoff P ≤ totalCharge D P D.idx := by
          unfold largeStarCount totalCharge
          calc
            _ = ∑ _B ∈ P.parts.filter (fun B => D.cutoff < B.card), D.late D.idx := by
              simp [Nat.mul_comm]
            _ = ∑ B ∈ P.parts.filter (fun B => D.cutoff < B.card), D.fee D.idx B.card :=
              sum_congr rfl (fun B hB => (D.tailFee D.idx _ (mem_filter.mp hB).2).symm)
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
        exact hbad ((Nat.add_le_add_left ((Nat.mul_le_mul_left _ hh).trans hcharge) _).trans hc.1)
      rw [hz, mul_zero]
    · exact ite_eq_right hc
  · simp [stateContinuation, hr]

end
end Permanent
