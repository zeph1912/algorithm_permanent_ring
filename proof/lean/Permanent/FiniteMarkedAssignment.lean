import Permanent.MarkedAssignment

/-! Marked assignment sums on arbitrary remaining subsets of a fixed finite
label universe. Labels outside the subset are fixed to pin; this prevents
spurious multiplicities when a small block is deleted, and specializes
exactly to the previously checked full-universe continuation. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

variable {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]

/-- Constancy within actual partition blocks, with no condition on absent labels. -/
def ConstantOnParts {S : Finset α} (P : Finpartition S) (f : α → β) : Prop :=
  ∀ B ∈ P.parts, ∀ x ∈ B, ∀ y ∈ B, f x = f y

omit [Fintype β] in
theorem constantOnParts_univ (P : Finpartition (univ : Finset α)) (f : α → β) :
    ConstantOnParts P f ↔ Monomial.BlockConstant P f := by
  constructor
  · intro h x y hxy
    apply h (P.part x) ((P.part_mem).mpr (mem_univ x)) x ((P.mem_part_self).mpr (mem_univ x)) y
    rw [hxy]
    exact (P.mem_part_self).mpr (mem_univ y)
  · intro h B hB x hx y hy
    apply h
    rw [P.part_eq_of_mem hB hx, P.part_eq_of_mem hB hy]

def FiniteMarkedValid {S : Finset α} (r : ℕ) (P : Finpartition S)
    (marked : Finset α) (pin f : α → β) : Prop :=
  ConstantOnParts P f ∧ (∀ x ∈ marked, f x = pin x) ∧
    (∀ x ∈ marked, r < (P.part x).card) ∧ ∀ x ∉ S, f x = pin x

def finiteMarkedAssignmentSum {S : Finset α} (r : ℕ) (P : Finpartition S)
    (marked : Finset α) (pin : α → β) (A : α → β → R) : R :=
  ∑ f : α → β, if FiniteMarkedValid r P marked pin f then
    ∏ x ∈ S \ marked, A x (f x) else 0

/-- Generalizing to a finite remaining subset changes nothing at the source. -/
theorem finiteMarkedAssignmentSum_univ (r : ℕ) (P : Finpartition (univ : Finset α))
    (marked : Finset α) (pin : α → β) (A : α → β → R) :
    finiteMarkedAssignmentSum r P marked pin A = markedAssignmentSum r P marked pin A := by
  unfold finiteMarkedAssignmentSum markedAssignmentSum
  apply sum_congr rfl
  intro f _
  have hv : FiniteMarkedValid r P marked pin f ↔ MarkedAssignmentValid r P marked pin f := by
    simp [FiniteMarkedValid, MarkedAssignmentValid, constantOnParts_univ]
  simp only [hv]

omit [Fintype α] in
/-- Removing a whole different block preserves the part of every remaining leaf. -/
theorem erasePartitionBlock_part {S B : Finset α} (P : Finpartition S) (hB : B ∈ P.parts)
    (x : α) (hxS : x ∈ S) (hxB : x ∉ B) :
    (erasePartitionBlock P hB).part x = P.part x := by
  have hpart := (P.part_mem).mpr hxS
  have hne : P.part x ≠ B := by
    intro he
    exact hxB (he ▸ ((P.mem_part_self).mpr hxS))
  exact (erasePartitionBlock P hB).part_eq_of_mem
    (mem_erase.mpr ⟨hne, hpart⟩) ((P.mem_part_self).mpr hxS)

omit [Fintype α] [Fintype β] in
/-- Any small block in a valid assignment is disjoint from the marked leaves. -/
theorem small_block_disjoint_marks {S B : Finset α} (r : ℕ) (P : Finpartition S)
    (hB : B ∈ P.parts) (hsmall : B.card ≤ r) (marked : Finset α)
    (pin f : α → β) (hv : FiniteMarkedValid r P marked pin f) : Disjoint B marked := by
  apply disjoint_left.mpr
  intro x hxB hxM
  have hh := hv.2.2.1 x hxM
  rw [P.part_eq_of_mem hB hxB] at hh
  omega

/-- Fix the deleted block's coordinates to pin in the smaller assignment space. -/
def maskBlock (B : Finset α) (pin f : α → β) : α → β :=
  fun x => if x ∈ B then pin x else f x

/-- Reinsert a constant centre image on a deleted small block. -/
def fillBlock (B : Finset α) (j : β) (f : α → β) : α → β :=
  fun x => if x ∈ B then j else f x

omit [Fintype α] [Fintype β] in
theorem maskBlock_valid {S B : Finset α} (r : ℕ) (P : Finpartition S)
    (hB : B ∈ P.parts) (marked : Finset α) (hMS : marked ⊆ S)
    (hBM : Disjoint B marked) (pin f : α → β)
    (hv : FiniteMarkedValid r P marked pin f) :
    FiniteMarkedValid r (erasePartitionBlock P hB) marked pin (maskBlock B pin f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC x hx y hy
    obtain ⟨hCB, hCP⟩ := mem_erase.mp hC
    have hdis := P.disjoint hCP hB hCB
    have hxB : x ∉ B := fun h => disjoint_left.mp hdis hx h
    have hyB : y ∉ B := fun h => disjoint_left.mp hdis hy h
    simpa [maskBlock, hxB, hyB] using hv.1 C hCP x hx y hy
  · intro x hx
    have hxB : x ∉ B := fun h => disjoint_left.mp hBM h hx
    simpa [maskBlock, hxB] using hv.2.1 x hx
  · intro x hx
    rw [erasePartitionBlock_part P hB x (hMS hx)
      (fun h => disjoint_left.mp hBM h hx)]
    exact hv.2.2.1 x hx
  · intro x hx
    by_cases hxB : x ∈ B
    · simp [maskBlock, hxB]
    · have hxS : x ∉ S := fun h => hx (mem_sdiff.mpr ⟨h, hxB⟩)
      simpa [maskBlock, hxB] using hv.2.2.2 x hxS

omit [Fintype α] [Fintype β] in
theorem fillBlock_valid {S B : Finset α} (r : ℕ) (P : Finpartition S)
    (hB : B ∈ P.parts) (marked : Finset α) (hMS : marked ⊆ S)
    (hBM : Disjoint B marked) (pin f : α → β) (j : β)
    (hv : FiniteMarkedValid r (erasePartitionBlock P hB) marked pin f) :
    FiniteMarkedValid r P marked pin (fillBlock B j f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC x hx y hy
    by_cases hCB : C = B
    · subst C
      simp [fillBlock, hx, hy]
    · have hdis := P.disjoint hC hB hCB
      have hxB : x ∉ B := fun h => disjoint_left.mp hdis hx h
      have hyB : y ∉ B := fun h => disjoint_left.mp hdis hy h
      simpa [fillBlock, hxB, hyB] using hv.1 C (mem_erase.mpr ⟨hCB, hC⟩) x hx y hy
  · intro x hx
    have hxB : x ∉ B := fun h => disjoint_left.mp hBM h hx
    simpa [fillBlock, hxB] using hv.2.1 x hx
  · intro x hx
    have hxB : x ∉ B := fun h => disjoint_left.mp hBM h hx
    rw [← erasePartitionBlock_part P hB x (hMS hx) hxB]
    exact hv.2.2.1 x hx
  · intro x hx
    have hxB : x ∉ B := fun h => hx (P.subset hB h)
    have hout : x ∉ S \ B := fun h => hx (mem_sdiff.mp h).1
    simpa [fillBlock, hxB] using hv.2.2.2 x hout

/-- Small-block assignments are one independent centre image together
with a valid assignment on the complementary partition. -/
def smallBlockAssignmentEquiv {S B : Finset α} (r : ℕ) (P : Finpartition S)
    (hB : B ∈ P.parts) (marked : Finset α) (hMS : marked ⊆ S)
    (hBM : Disjoint B marked) (pin : α → β) (i : α) (hi : i ∈ B) :
    {f : α → β // FiniteMarkedValid r P marked pin f} ≃
      β × {f : α → β // FiniteMarkedValid r (erasePartitionBlock P hB) marked pin f} where
  toFun f := (f.val i, ⟨maskBlock B pin f.val, maskBlock_valid r P hB marked hMS hBM pin f.val f.property⟩)
  invFun p := ⟨fillBlock B p.1 p.2.val, fillBlock_valid r P hB marked hMS hBM pin p.2.val p.1 p.2.property⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ B
    · simpa [fillBlock, maskBlock, hx] using f.property.1 B hB i hi x hx
    · simp [fillBlock, maskBlock, hx]
  right_inv p := by
    apply Prod.ext
    · simp [fillBlock, hi]
    · apply Subtype.ext
      funext x
      by_cases hx : x ∈ B
      · have hout : x ∉ S \ B := by simp [hx]
        simpa [maskBlock, fillBlock, hx] using (p.2.property.2.2.2 x hout).symm
      · simp [maskBlock, fillBlock, hx]

omit [Fintype α] [Fintype β] in
/-- The input monomial respects the small-block assignment bijection. -/
theorem smallBlockAssignment_product {S B : Finset α} (r : ℕ) (P : Finpartition S)
    (hB : B ∈ P.parts) (marked : Finset α) (hBM : Disjoint B marked)
    (pin f : α → β) (hv : FiniteMarkedValid r P marked pin f)
    (i : α) (hi : i ∈ B) (A : α → β → R) :
    (∏ x ∈ S \ marked, A x (f x)) =
      (∏ x ∈ B, A x (f i)) * ∏ x ∈ (S \ B) \ marked, A x (maskBlock B pin f x) := by
  have he : S \ marked = B ∪ ((S \ B) \ marked) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxS, hxM⟩ := mem_sdiff.mp hx
      by_cases hxB : x ∈ B
      · exact mem_union_left _ hxB
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxS, hxB⟩, hxM⟩)
    · intro hx
      rcases mem_union.mp hx with hxB | hx
      · exact mem_sdiff.mpr ⟨P.subset hB hxB, fun hxM => disjoint_left.mp hBM hxB hxM⟩
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
  have hd : Disjoint B ((S \ B) \ marked) := by
    apply disjoint_left.mpr
    intro x hxB hx
    exact (mem_sdiff.mp (mem_sdiff.mp hx).1).2 hxB
  rw [he, prod_union hd]
  congr 1
  · apply prod_congr rfl
    intro x hx
    rw [hv.1 B hB x hx i hi]
  · apply prod_congr rfl
    intro x hx
    have hxB := (mem_sdiff.mp (mem_sdiff.mp hx).1).2
    simp [maskBlock, hxB]

/-- Write a filtered assignment sum as a sum over its exact valid domain. -/
theorem finiteMarkedAssignmentSum_subtype {S : Finset α} (r : ℕ) (P : Finpartition S)
    (marked : Finset α) (pin : α → β) (A : α → β → R) :
    finiteMarkedAssignmentSum r P marked pin A =
      ∑ f : {f : α → β // FiniteMarkedValid r P marked pin f},
        ∏ x ∈ S \ marked, A x (f.val x) := by
  unfold finiteMarkedAssignmentSum
  rw [← sum_filter]
  exact sum_subtype (p := fun f => FiniteMarkedValid r P marked pin f)
    (univ.filter fun f => FiniteMarkedValid r P marked pin f) (fun f => by simp) _

/-- Exact small-star assignment factorization: the deleted block's centre
is summed independently and all other input factors stay on the complement. -/
theorem finite_marked_assignment_small {S B : Finset α} (r : ℕ) (P : Finpartition S)
    (hB : B ∈ P.parts) (marked : Finset α) (hMS : marked ⊆ S)
    (hBM : Disjoint B marked) (pin : α → β) (A : α → β → R) :
    finiteMarkedAssignmentSum r P marked pin A =
      (∑ j : β, ∏ x ∈ B, A x j) *
        finiteMarkedAssignmentSum r (erasePartitionBlock P hB) marked pin A := by
  obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hB
  rw [finiteMarkedAssignmentSum_subtype, finiteMarkedAssignmentSum_subtype]
  calc
    _ = ∑ p : β × {f : α → β // FiniteMarkedValid r (erasePartitionBlock P hB) marked pin f},
        (∏ x ∈ B, A x p.1) * ∏ x ∈ (S \ B) \ marked, A x (p.2.val x) := by
      apply Fintype.sum_equiv (smallBlockAssignmentEquiv r P hB marked hMS hBM pin i hi)
      intro f
      exact smallBlockAssignment_product r P hB marked hBM pin f.val f.property i hi A
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]

/-- Any small star touching an already marked leaf contributes zero. -/
theorem finite_marked_assignment_zero_of_small_mark {S B : Finset α} (r : ℕ)
    (P : Finpartition S) (hB : B ∈ P.parts) (hsmall : B.card ≤ r)
    (marked : Finset α) (hbad : ¬ Disjoint B marked)
    (pin : α → β) (A : α → β → R) : finiteMarkedAssignmentSum r P marked pin A = 0 := by
  unfold finiteMarkedAssignmentSum
  apply sum_eq_zero
  intro f _
  apply ite_eq_right
  intro hv
  exact hbad (small_block_disjoint_marks r P hB hsmall marked pin f hv)

omit [Fintype α] [Fintype β] in
/-- Marking a still-present leaf adds precisely its pin constraint; the
fixed values outside the remaining subset are unchanged. -/
theorem finite_marked_valid_insert_iff {S : Finset α} (r : ℕ) (P : Finpartition S)
    (marked : Finset α) (pin f : α → β) (i : α) (hiS : i ∈ S) (hiM : i ∉ marked)
    (hlarge : r < (P.part i).card) (j : β) :
    FiniteMarkedValid r P (insert i marked) (Function.update pin i j) f ↔
      FiniteMarkedValid r P marked pin f ∧ f i = j := by
  constructor
  · intro h
    refine ⟨⟨h.1, ?_, (fun x hx => h.2.2.1 x (mem_insert_of_mem hx)), ?_⟩, ?_⟩
    · intro x hx
      have hxi : x ≠ i := fun he => hiM (he ▸ hx)
      simpa [Function.update_apply, hxi] using h.2.1 x (mem_insert_of_mem hx)
    · intro x hx
      have hxi : x ≠ i := fun he => hx (he.symm ▸ hiS)
      simpa [Function.update_apply, hxi] using h.2.2.2 x hx
    · simpa using h.2.1 i (mem_insert_self _ _)
  · rintro ⟨h, hij⟩
    refine ⟨h.1, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simpa using hij
      · have hxi : x ≠ i := fun he => hiM (he ▸ hx)
        simpa [Function.update_apply, hxi] using h.2.1 x hx
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hlarge
      · exact h.2.2.1 x hx
    · intro x hx
      have hxi : x ≠ i := fun he => hx (he.symm ▸ hiS)
      simpa [Function.update_apply, hxi] using h.2.2.2 x hx

/-- The marked-edge identity on a remaining subset, with no change of
ambient label type and no extra assignments on deleted labels. -/
theorem finite_marked_assignment_mark {S : Finset α} (r : ℕ) (P : Finpartition S)
    (marked : Finset α) (pin : α → β) (A : α → β → R)
    (i : α) (hiS : i ∈ S) (hiM : i ∉ marked) (hlarge : r < (P.part i).card) :
    finiteMarkedAssignmentSum r P marked pin A =
      ∑ j : β, A i j * finiteMarkedAssignmentSum r P (insert i marked) (Function.update pin i j) A := by
  have hprod (f : α → β) : (∏ x ∈ S \ marked, A x (f x)) =
      A i (f i) * ∏ x ∈ S \ insert i marked, A x (f x) := by
    have he : S \ marked = insert i (S \ insert i marked) := by
      ext x
      by_cases hxi : x = i <;> simp [hxi, hiS, hiM]
    rw [he, prod_insert]
    simp
  unfold finiteMarkedAssignmentSum
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  simp only [finite_marked_valid_insert_iff r P marked pin f i hiS hiM hlarge]
  by_cases hv : FiniteMarkedValid r P marked pin f
  · simp only [hv, true_and, ite_true]
    calc
      _ = A i (f i) * ∏ x ∈ S \ insert i marked, A x (f x) := hprod f
      _ = _ := by simp [mul_ite, eq_comm]
  · simp [hv]

/-- With no unmarked leaves left, only the unique pinned assignment can
remain; its coefficient is the compatibility indicator for a large forest. -/
theorem finite_marked_assignment_terminal {S : Finset α} (r : ℕ) (P : Finpartition S)
    (pin : α → β) (A : α → β → R) :
    finiteMarkedAssignmentSum r P S pin A =
      if ConstantOnParts P pin ∧ (∀ B ∈ P.parts, r < B.card) then 1 else 0 := by
  have hlarge : (∀ x ∈ S, r < (P.part x).card) ↔ ∀ B ∈ P.parts, r < B.card := by
    constructor
    · intro h B hB
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
      have he := P.part_eq_of_mem hB hx
      simpa [he] using h x (P.subset hB hx)
    · intro h x hx
      exact h _ ((P.part_mem).mpr hx)
  unfold finiteMarkedAssignmentSum
  simp only [sdiff_self]
  rw [sum_eq_single pin]
  · simp [FiniteMarkedValid, hlarge]
  · intro f _ hne
    apply ite_eq_right
    intro hv
    have he : f = pin := by
      funext x
      by_cases hx : x ∈ S
      · exact hv.2.1 x hx
      · exact hv.2.2.2 x hx
    exact hne he
  · simp

end
end Permanent
