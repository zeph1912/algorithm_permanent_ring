import Permanent.ChoiceValues

/-! The continuation recurrence in exactly the choice indexing of the
concrete merged-state graph, with its actual specialized edge weights. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq

variable {n ℓ : ℕ} {R : Type*} [CommRing R]

/-- A block in the remaining forest avoids marks precisely when it is
made entirely of uncovered input rows. -/
theorem block_unused_iff (st : State n ℓ) (T : StateRealization st) (B : Finset (Fin n)) :
    (B ⊆ T.ground ∧ Disjoint B T.marked) ↔ B ⊆ univ \ coveredRows st := by
  constructor
  · rintro ⟨hBG, hBM⟩ x hx
    have hh : x ∈ T.ground \ T.marked :=
      mem_sdiff.mpr ⟨hBG hx, fun hm => disjoint_left.mp hBM hx hm⟩
    exact T.ground_unmarked ▸ hh
  · intro hBU
    constructor
    · intro x hx
      exact mem_union_left _ (hBU hx)
    · apply disjoint_left.mpr
      intro x hxB hxM
      exact (mem_sdiff.mp (hBU hxB)).2 (T.subset hxM)

private theorem realized_small_sum (D : ClassData n ℓ) (st : State n ℓ)
    (T : StateRealization st) (A : Fin n → Fin n → R) (i : Fin n) :
    (∑ B : {B : Finset (Fin n) // B ⊆ T.ground ∧ i ∈ B},
      if B.val.card ≤ D.cutoff ∧ Disjoint B.val T.marked then
        (starBlockCoefficient (R := R) B.val * (∑ j : Fin n, ∏ x ∈ B.val, A x j)) *
          finiteMarkedClassSum D (T.ground \ B.val) T.marked T.pin
            (lowerRequirements D st.2.2 B.val.card) A else 0) =
      ∑ B : {B : Finset (Fin n) // B.card ≤ D.cutoff},
        if i ∈ B.val ∧ B.val ⊆ univ \ coveredRows st then
          (starBlockCoefficient (R := R) B.val * (∑ j : Fin n, ∏ x ∈ B.val, A x j)) *
            stateContinuation D (D.smallTarget st (B.val.image Fin.val)) A else 0 := by
  rw [sum_subtype_indicator
    (fun B : Finset (Fin n) => B ⊆ T.ground ∧ i ∈ B)
    (fun B => B.card ≤ D.cutoff ∧ Disjoint B T.marked)
    (fun B => (starBlockCoefficient (R := R) B * (∑ j : Fin n, ∏ x ∈ B, A x j)) *
      finiteMarkedClassSum D (T.ground \ B) T.marked T.pin (lowerRequirements D st.2.2 B.card) A),
    sum_subtype_indicator (fun B : Finset (Fin n) => B.card ≤ D.cutoff)
      (fun B => i ∈ B ∧ B ⊆ univ \ coveredRows st)
      (fun B => (starBlockCoefficient (R := R) B * (∑ j : Fin n, ∏ x ∈ B, A x j)) *
        stateContinuation D (D.smallTarget st (B.image Fin.val)) A)]
  apply sum_congr rfl
  intro B _
  have hp : ((B ⊆ T.ground ∧ i ∈ B) ∧ B.card ≤ D.cutoff ∧ Disjoint B T.marked) ↔
      B.card ≤ D.cutoff ∧ i ∈ B ∧ B ⊆ univ \ coveredRows st := by
    constructor
    · rintro ⟨⟨hBG, hiB⟩, hs, hBM⟩
      exact ⟨hs, hiB, (block_unused_iff st T B).mp ⟨hBG, hBM⟩⟩
    · rintro ⟨hs, hiB, hBU⟩
      obtain ⟨hBG, hBM⟩ := (block_unused_iff st T B).mpr hBU
      exact ⟨⟨hBG, hiB⟩, hs, hBM⟩
  by_cases hgood : B.card ≤ D.cutoff ∧ i ∈ B ∧ B ⊆ univ \ coveredRows st
  · rw [ite_eq_left (hp.mpr hgood), ite_eq_left hgood]
    have hBN : B.image Fin.val ⊆ range n := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr j.isLt
    have hBS : Disjoint (B.image Fin.val) st.2.1 := by
      apply disjoint_left.mpr
      intro k hkB hkS
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hkB
      exact (mem_sdiff.mp (hgood.2.2 hj)).2 ((mem_coveredRows st j).mpr hkS)
    have he := stateContinuation_small D st T (B.image Fin.val) hBN hBS A
    simp only [rowSet_imageVal] at he
    rw [he]
  · rw [ite_eq_right hgood, ite_eq_right (fun hh => hgood (hp.mp hh))]

private theorem small_sum_reindex (D : ClassData n ℓ) (st : State n ℓ)
    (A : Fin n → Fin n → R) (i : Fin n) (hi : i.val ∉ st.2.1)
    (hleast : ∀ k < i.val, k ∈ st.2.1) :
    (∑ B : {B : Finset (Fin n) // B.card ≤ D.cutoff},
      if i ∈ B.val ∧ B.val ⊆ univ \ coveredRows st then
        (starBlockCoefficient (R := R) B.val * (∑ j : Fin n, ∏ x ∈ B.val, A x j)) *
          stateContinuation D (D.smallTarget st (B.val.image Fin.val)) A else 0) =
      ∑ B : {B : Finset ℕ // B ∈ (range n).powerset.filter (fun B => B.card ≤ D.cutoff)},
        if D.Enabled st (.inl B) then
          D.choiceValue A (.inl B) * stateContinuation D (D.smallTarget st B.val) A else 0 := by
  apply Fintype.sum_equiv (smallRowChoiceEquiv D)
  intro B
  have hpred := enabled_small_iff D st i hi hleast ((smallRowChoiceEquiv D) B)
  have hweight := D.choiceValue_small A ((smallRowChoiceEquiv D) B)
  have hrow : rowSet n ((smallRowChoiceEquiv D) B).val = B.val := rowSet_imageVal B.val
  rw [hrow] at hpred hweight
  change _ = if D.Enabled st (.inl ((smallRowChoiceEquiv D) B)) then
    D.choiceValue A (.inl ((smallRowChoiceEquiv D) B)) *
      stateContinuation D (D.smallTarget st (B.val.image Fin.val)) A else 0
  by_cases h : i ∈ B.val ∧ B.val ⊆ univ \ coveredRows st
  · rw [ite_eq_left h, ite_eq_left (hpred.mpr h), hweight]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (hpred.mp hh))]

private theorem mark_sum_reindex (D : ClassData n ℓ) (st : State n ℓ) (T : StateRealization st)
    (A : Fin n → Fin n → R) (hSN : st.2.1 ⊆ range n) (i : Fin n)
    (hi : i.val ∉ st.2.1) (hleast : ∀ k < i.val, k ∈ st.2.1) :
    (∑ j : Fin n, A i j * stateContinuation D (D.markedTarget st i j) A) =
      ∑ p : Fin n × Fin n, if D.Enabled st (.inr p) then
        D.choiceValue A (.inr p) * stateContinuation D (D.markedTarget st p.1 p.2) A else 0 := by
  rw [Fintype.sum_prod_type]
  symm
  rw [sum_eq_single i]
  · apply sum_congr rfl
    intro j _
    rw [ite_eq_left ((enabled_mark_iff D st i hi hleast i j).mpr
      ⟨rfl, endpoint_lt_of_unused st T hSN i hi j⟩), D.choiceValue_mark]
  · intro k _ hki
    apply sum_eq_zero
    intro j _
    exact ite_eq_right (fun h => hki ((enabled_mark_iff D st i hi hleast k j).mp h).1)
  · simp

/-- Exact local vertex recurrence of the stored-state continuation,
indexed by every enabled choice in the actual graph. -/
theorem stateContinuation_choice_recurrence (D : ClassData n ℓ) (st : State n ℓ)
    (T : StateRealization st) (A : Fin n → Fin n → R) (hSN : st.2.1 ⊆ range n)
    (i : Fin n) (hi : i.val ∉ st.2.1) (hleast : ∀ k < i.val, k ∈ st.2.1) :
    stateContinuation D st A = ∑ c : D.Choice, if D.Enabled st c then
      D.choiceValue A c * stateContinuation D (D.target st c) A else 0 := by
  have hiM : i ∉ T.marked := fun hm => hi ((mem_coveredRows st i).mp (T.subset hm))
  have hiG : i ∈ T.ground := mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,
    fun hs => hi ((mem_coveredRows st i).mp hs)⟩)
  rw [stateContinuation_eq_realization D st T A,
    finite_marked_class_recurrence D T.ground T.marked T.marked_subset_ground T.pin st.2.2 A i hiG hiM,
    Fintype.sum_sum_type]
  congr 1
  · exact (realized_small_sum D st T A i).trans (small_sum_reindex D st A i hi hleast)
  · calc
      _ = ∑ j : Fin n, A i j * stateContinuation D (D.markedTarget st i j) A := by
        apply sum_congr rfl
        intro j _
        rw [stateContinuation_mark D st T i j hi (endpoint_lt_of_unused st T hSN i hi j) A]
      _ = _ := mark_sum_reindex D st T A hSN i hi hleast

end
end Permanent
