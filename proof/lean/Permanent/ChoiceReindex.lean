import Permanent.StateRealizationTransitions

/-! Reindex the finite-leaf continuation choices by the natural row sets
and marked row/column pairs used in the concrete merged-state graph. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq

@[simp] theorem rowSet_imageVal {n : ℕ} (B : Finset (Fin n)) :
    rowSet n (B.image Fin.val) = B := by
  ext i
  rw [mem_rowSet, mem_image]
  constructor
  · rintro ⟨j, hj, he⟩
    exact Fin.val_injective he ▸ hj
  · intro hi
    exact ⟨i, hi, rfl⟩

theorem imageVal_rowSet (n : ℕ) (B : Finset ℕ) (hBN : B ⊆ range n) :
    (rowSet n B).image Fin.val = B := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact (mem_rowSet n B j).mp hj
  · intro hi
    have hin := mem_range.mp (hBN hi)
    exact mem_image.mpr ⟨⟨i, hin⟩, (mem_rowSet n B ⟨i, hin⟩).mpr hi, rfl⟩

def smallRowChoiceEquiv {n ℓ : ℕ} (D : ClassData n ℓ) :
    {B : Finset (Fin n) // B.card ≤ D.cutoff} ≃
      {B : Finset ℕ // B ∈ (range n).powerset.filter (fun B => B.card ≤ D.cutoff)} where
  toFun B := ⟨B.val.image Fin.val, mem_filter.mpr ⟨mem_powerset.mpr (by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr j.isLt), by
      simpa [card_image_of_injective _ Fin.val_injective] using B.property⟩⟩
  invFun B := ⟨rowSet n B.val, by
    rw [rowSet_card n B.val (mem_powerset.mp (mem_filter.mp B.property).1)]
    exact (mem_filter.mp B.property).2⟩
  left_inv B := Subtype.ext (rowSet_imageVal B.val)
  right_inv B := Subtype.ext (imageVal_rowSet n B.val (mem_powerset.mp (mem_filter.mp B.property).1))

/-- All canonically enabled choices select the same least uncovered row. -/
theorem canonical_selected_row {n ℓ : ℕ} (st : State n ℓ) (i : Fin n)
    (hi : i.val ∉ st.2.1) (hleast : ∀ k < i.val, k ∈ st.2.1)
    {B : Finset ℕ} (h : CanonicalStep st.2.1 B) : i.val ∈ B := by
  obtain ⟨hd, k, hk, hprefix⟩ := h
  have hki : k = i.val := by
    have h1 : i.val ≤ k := by
      by_contra hh
      exact disjoint_left.mp hd (hleast k (by omega)) hk
    have h2 : k ≤ i.val := by
      by_contra hh
      exact hi (hprefix i.val (by omega))
    omega
  exact hki ▸ hk

/-- Enabled small choices are precisely bounded subsets of the unused
rows containing the selected leaf. -/
theorem enabled_small_iff {n ℓ : ℕ} (D : ClassData n ℓ) (st : State n ℓ)
    (i : Fin n) (hi : i.val ∉ st.2.1) (hleast : ∀ k < i.val, k ∈ st.2.1)
    (B : {B : Finset ℕ // B ∈ (range n).powerset.filter (fun B => B.card ≤ D.cutoff)}) :
    D.Enabled st (.inl B) ↔
      i ∈ rowSet n B.val ∧ rowSet n B.val ⊆ univ \ coveredRows st := by
  constructor
  · intro h
    refine ⟨(mem_rowSet n B.val i).mpr (canonical_selected_row st i hi hleast h), ?_⟩
    intro j hj
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hjS
    exact disjoint_left.mp h.1 ((mem_coveredRows st j).mp hjS) ((mem_rowSet n B.val j).mp hj)
  · rintro ⟨hiB, hsub⟩
    refine ⟨?_, i.val, (mem_rowSet n B.val i).mp hiB, hleast⟩
    apply disjoint_left.mpr
    intro k hkS hkB
    have hin := mem_range.mp (mem_powerset.mp (mem_filter.mp B.property).1 hkB)
    have hx := hsub ((mem_rowSet n B.val ⟨k, hin⟩).mpr hkB)
    exact (mem_sdiff.mp hx).2 ((mem_coveredRows st ⟨k, hin⟩).mpr hkS)

theorem enabled_mark_iff {n ℓ : ℕ} (D : ClassData n ℓ) (st : State n ℓ)
    (i : Fin n) (hi : i.val ∉ st.2.1) (hleast : ∀ k < i.val, k ∈ st.2.1)
    (k j : Fin n) : D.Enabled st (.inr (k, j)) ↔ k = i ∧ (st.1 j).val < n := by
  constructor
  · intro h
    have hh := canonical_selected_row st i hi hleast h.1
    have hv : i.val = k.val := mem_singleton.mp hh
    exact ⟨(Fin.ext hv).symm, h.2⟩
  · rintro ⟨hki, hj⟩
    subst k
    refine ⟨⟨disjoint_singleton_right.mpr hi, i.val, mem_singleton_self _, hleast⟩, hj⟩

/-- At a realizable nonterminal state the bounded endpoint increment never
saturates, so every selected centre image is a legal marked edge. -/
theorem endpoint_lt_of_unused {n ℓ : ℕ} (st : State n ℓ) (T : StateRealization st)
    (hSN : st.2.1 ⊆ range n) (i : Fin n) (hi : i.val ∉ st.2.1) (j : Fin n) :
    (st.1 j).val < n := by
  have hcard : st.2.1.card < n := by
    have hne : st.2.1 ≠ range n := by intro he; exact hi (he ▸ mem_range.mpr i.isLt)
    simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSN, hne⟩)
  have ht := T.total_le_covered
  rw [coveredRows_card st hSN] at ht
  have hj : (st.1 j).val ≤ ∑ k, (st.1 k).val := single_le_sum (f := fun k : Fin n => (st.1 k).val) (fun k _ => Nat.zero_le _) (mem_univ j)
  omega

/-- Move a finite sum's subtype restriction into its indicator. -/
theorem sum_subtype_indicator {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (p q : ι → Prop) [DecidablePred p] [DecidablePred q] [Fintype {x : ι // p x}] (w : ι → R) :
    (∑ x : {x : ι // p x}, if q x.val then w x.val else 0) =
      ∑ x : ι, if p x ∧ q x then w x else 0 := by
  have he := sum_subtype (p := p) (F := inferInstance) (univ.filter p) (fun x => by simp)
    (fun x => if q x then w x else 0)
  rw [← he, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq]

end
end Permanent
