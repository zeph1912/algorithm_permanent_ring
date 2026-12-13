import Permanent.PartitionWeight
import Permanent.FiniteMarkedAssignment
import Permanent.CompletionPolynomial
import Permanent.PartitionRelabel

/-! Generic terminal factorization by fibres, independent of ClassData. -/
namespace Permanent
namespace FibreProof
open Finset Polynomial
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

section Transport
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Transport a finite partition along an injective map. -/
def mapPartition (e : α ↪ β) {S : Finset α} (P : Finpartition S) :
    Finpartition (S.map e) where
  parts := P.parts.map (Finset.mapEmbedding e).toEmbedding
  supIndep := by
    apply Finset.supIndep_iff_pairwiseDisjoint.mpr
    intro B hB C hC hBC
    obtain ⟨B', hB', rfl⟩ := mem_map.mp hB
    obtain ⟨C', hC', rfl⟩ := mem_map.mp hC
    have hne : B' ≠ C' := by intro h; subst C'; exact hBC rfl
    exact (disjoint_map e).2 (P.disjoint hB' hC' hne)
  sup_parts := by
    rw [sup_eq_biUnion]
    ext y
    constructor
    · intro hy
      obtain ⟨C, hC, hyC⟩ := mem_biUnion.mp hy
      obtain ⟨B, hB, rfl⟩ := mem_map.mp hC
      change y ∈ B.map e at hyC
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hyC
      exact mem_map.mpr ⟨x, P.subset hB hx, rfl⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      obtain ⟨B, hB, hxB⟩ := P.exists_mem hx
      exact mem_biUnion.mpr ⟨B.map e, mem_map.mpr ⟨B, hB, rfl⟩,
        mem_map.mpr ⟨x, hxB, rfl⟩⟩
  bot_notMem := by
    intro h
    obtain ⟨B, hB, he⟩ := mem_map.mp h
    have hzero : B = ∅ := by simpa using he
    subst B
    exact P.bot_notMem hB

@[simp] theorem mapPartition_parts (e : α ↪ β) {S : Finset α} (P : Finpartition S) :
    (mapPartition e P).parts = P.parts.map (Finset.mapEmbedding e).toEmbedding := rfl

@[simp] theorem mapPartition_card (e : α ↪ β) {S : Finset α} (P : Finpartition S) :
    (mapPartition e P).parts.card = P.parts.card := by simp

@[simp] theorem mapPartition_coefficient (e : α ↪ β) {S : Finset α} (P : Finpartition S) :
    Monomial.binetMincCoefficient (R := ℤ) (mapPartition e P) =
      Monomial.binetMincCoefficient (R := ℤ) P := by
  simp [Monomial.binetMincCoefficient, Finset.mapEmbedding_apply]

@[simp] theorem mapPartition_large (e : α ↪ β) {S : Finset α}
    (P : Finpartition S) (r : ℕ) :
    (∀ B ∈ (mapPartition e P).parts, r < B.card) ↔ ∀ B ∈ P.parts, r < B.card := by
  simp [mapPartition_parts, Finset.mapEmbedding_apply]

/-- Pull a block into the subtype of its ambient finite set. -/
def attachBlock (S B : Finset α) : Finset S := univ.filter fun x => x.val ∈ B

@[simp] theorem mem_attachBlock {S B : Finset α} {x : S} :
    x ∈ attachBlock S B ↔ x.val ∈ B := by simp [attachBlock]

@[simp] theorem map_attachBlock (S B : Finset α) (hB : B ⊆ S) :
    (attachBlock S B).map (Function.Embedding.subtype fun x => x ∈ S) = B := by
  ext x
  simp only [mem_map, mem_attachBlock, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, hB hx⟩, hx, rfl⟩

def attachPartition {S : Finset α} (P : Finpartition S) :
    Finpartition (univ : Finset S) where
  parts := P.parts.image (attachBlock S)
  supIndep := by
    apply Finset.supIndep_iff_pairwiseDisjoint.mpr
    intro B hB C hC hBC
    obtain ⟨B', hB', rfl⟩ := mem_image.mp hB
    obtain ⟨C', hC', rfl⟩ := mem_image.mp hC
    apply Finset.disjoint_left.mpr
    intro x hxB hxC
    have hne : B' ≠ C' := by intro h; subst C'; exact hBC rfl
    exact Finset.disjoint_left.mp (P.disjoint hB' hC' hne)
      (mem_attachBlock.mp hxB) (mem_attachBlock.mp hxC)
  sup_parts := by
    rw [sup_eq_biUnion]
    ext x
    simp only [mem_biUnion, mem_image, mem_univ, iff_true]
    obtain ⟨B, hB, hxB⟩ := P.exists_mem x.property
    exact ⟨attachBlock S B, ⟨B, hB, rfl⟩, mem_attachBlock.mpr hxB⟩
  bot_notMem := by
    intro h
    obtain ⟨B, hB, he⟩ := mem_image.mp h
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    have hm : (⟨x, P.subset hB hx⟩ : S) ∈ attachBlock S B := mem_attachBlock.mpr hx
    rw [he] at hm
    exact notMem_empty _ hm

@[simp] theorem attachPartition_parts {S : Finset α} (P : Finpartition S) :
    (attachPartition P).parts = P.parts.image (attachBlock S) := rfl

omit [DecidableEq α] in
@[simp] theorem map_subtype_univ (S : Finset α) :
    (univ : Finset S).map (Function.Embedding.subtype fun x => x ∈ S) = S := by
  ext x
  simp

def unattachPartition {S : Finset α} (P : Finpartition (univ : Finset S)) :
    Finpartition S :=
  (mapPartition (Function.Embedding.subtype fun x => x ∈ S) P).copy (map_subtype_univ S)

@[simp] theorem unattachPartition_parts {S : Finset α}
    (P : Finpartition (univ : Finset S)) :
    (unattachPartition P).parts =
      P.parts.map (Finset.mapEmbedding (Function.Embedding.subtype fun x => x ∈ S)).toEmbedding := rfl

@[simp] theorem attachBlock_map (S : Finset α) (B : Finset S) :
    attachBlock S (B.map (Function.Embedding.subtype fun x => x ∈ S)) = B := by
  ext x
  simp [attachBlock]

@[simp] theorem unattach_attach {S : Finset α} (P : Finpartition S) :
    unattachPartition (attachPartition P) = P := by
  apply Finpartition.ext
  ext B
  simp only [unattachPartition_parts, attachPartition_parts, mem_map, mem_image]
  constructor
  · rintro ⟨C, ⟨D, hD, rfl⟩, rfl⟩
    change (attachBlock S D).map (Function.Embedding.subtype fun x => x ∈ S) ∈ P.parts
    simpa only [map_attachBlock S D (P.subset hD)] using hD
  · intro hB
    exact ⟨attachBlock S B, ⟨B, hB, rfl⟩, map_attachBlock S B (P.subset hB)⟩

@[simp] theorem attach_unattach {S : Finset α} (P : Finpartition (univ : Finset S)) :
    attachPartition (unattachPartition P) = P := by
  apply Finpartition.ext
  ext B
  simp only [attachPartition_parts, unattachPartition_parts, mem_image, mem_map]
  constructor
  · rintro ⟨C, ⟨D, hD, rfl⟩, rfl⟩
    change attachBlock S (D.map (Function.Embedding.subtype fun x => x ∈ S)) ∈ P.parts
    simpa only [attachBlock_map] using hD
  · intro hB
    exact ⟨B.map (Function.Embedding.subtype fun x => x ∈ S),
      ⟨B, hB, rfl⟩, attachBlock_map S B⟩

/-- Partitions of a finite subset are partitions of its element subtype. -/
def attachPartitionEquiv (S : Finset α) :
    Finpartition S ≃ Finpartition (univ : Finset S) where
  toFun := attachPartition
  invFun := unattachPartition
  left_inv := unattach_attach
  right_inv := attach_unattach

@[simp] theorem unattachPartition_card {S : Finset α}
    (P : Finpartition (univ : Finset S)) :
    (unattachPartition P).parts.card = P.parts.card := by simp

@[simp] theorem attachPartition_card {S : Finset α} (P : Finpartition S) :
    (attachPartition P).parts.card = P.parts.card := by
  have := unattachPartition_card (attachPartition P)
  simpa only [unattach_attach] using this.symm

@[simp] theorem unattachPartition_coefficient {S : Finset α}
    (P : Finpartition (univ : Finset S)) :
    Monomial.binetMincCoefficient (R := ℤ) (unattachPartition P) =
      Monomial.binetMincCoefficient (R := ℤ) P := by
  simp [Monomial.binetMincCoefficient]

@[simp] theorem attachPartition_coefficient {S : Finset α} (P : Finpartition S) :
    Monomial.binetMincCoefficient (R := ℤ) (attachPartition P) =
      Monomial.binetMincCoefficient (R := ℤ) P := by
  have := unattachPartition_coefficient (attachPartition P)
  simpa only [unattach_attach] using this.symm

@[simp] theorem unattachPartition_large {S : Finset α}
    (P : Finpartition (univ : Finset S)) (r : ℕ) :
    (∀ B ∈ (unattachPartition P).parts, r < B.card) ↔ ∀ B ∈ P.parts, r < B.card := by
  simp [Finset.mapEmbedding_apply]

@[simp] theorem attachPartition_large {S : Finset α} (P : Finpartition S) (r : ℕ) :
    (∀ B ∈ (attachPartition P).parts, r < B.card) ↔ ∀ B ∈ P.parts, r < B.card := by
  have := unattachPartition_large (attachPartition P) r
  simpa only [unattach_attach] using this.symm

/-- Weighted partition polynomial of a subset depends only on its cardinality. -/
theorem subset_large_polynomial (S : Finset α) (r : ℕ) :
    (∑ P : Finpartition S, if ∀ B ∈ P.parts, r < B.card then
      Polynomial.monomial P.parts.card (Monomial.binetMincCoefficient (R := ℤ) P) else 0) =
      largeCompletionPolynomial r S.card := by
  unfold largeCompletionPolynomial
  apply Fintype.sum_equiv ((attachPartitionEquiv S).trans (partitionLabelEquiv S.equivFin))
  intro P
  change _ = if ∀ B ∈ (relabelPartition S.equivFin (attachPartition P)).parts, r < B.card then
    Polynomial.monomial (relabelPartition S.equivFin (attachPartition P)).parts.card
      (completionCoefficient (relabelPartition S.equivFin (attachPartition P))) else 0
  have hc : completionCoefficient (relabelPartition S.equivFin (attachPartition P)) =
      Monomial.binetMincCoefficient (R := ℤ) P := by
    calc
      _ = partitionCoefficient (relabelPartition S.equivFin (attachPartition P)) := by
        simp [completionCoefficient, partitionCoefficient]
      _ = partitionCoefficient (attachPartition P) := partitionCoefficient_relabel _ _
      _ = Monomial.binetMincCoefficient (R := ℤ) (attachPartition P) := by
        simp [partitionCoefficient, Monomial.binetMincCoefficient]
      _ = _ := attachPartition_coefficient P
  simp only [large_partition_relabel, attachPartition_large, relabelPartition_card,
    attachPartition_card, hc]

end Transport

variable {α β : Type*}

/-- The marked row fibre at one column. -/
def fibre (S : Finset α) (pin : α → β) (j : β) : Finset α :=
  S.filter fun x => pin x = j

@[simp] theorem mem_fibre {S : Finset α} {pin : α → β} {j : β} {x : α} :
    x ∈ fibre S pin j ↔ x ∈ S ∧ pin x = j := by simp [fibre]

theorem fibres_indep [Fintype β] (S : Finset α) (pin : α → β) :
    (univ : Finset β).SupIndep (fibre S pin) := by
  apply Finset.supIndep_iff_pairwiseDisjoint.mpr
  intro j _ k _ hjk
  apply disjoint_left.mpr
  intro x hxj hxk
  exact hjk ((mem_fibre.mp hxj).2.symm.trans (mem_fibre.mp hxk).2)

theorem fibres_sup [Fintype β] (S : Finset α) (pin : α → β) :
    (univ : Finset β).sup (fibre S pin) = S := by
  rw [sup_eq_biUnion]
  ext x
  simp [fibre]

def combineFibres [Fintype β] {S : Finset α} {pin : α → β}
    (F : (j : β) → Finpartition (fibre S pin j)) : Finpartition S :=
  (Finpartition.combine F (fibres_indep S pin)).copy (fibres_sup S pin)

@[simp] theorem combineFibres_parts [Fintype β] {S : Finset α} {pin : α → β}
    (F : (j : β) → Finpartition (fibre S pin j)) :
    (combineFibres F).parts = univ.biUnion (fun j => (F j).parts) := rfl

theorem combineFibres_constant [Fintype β] {S : Finset α} {pin : α → β}
    (F : (j : β) → Finpartition (fibre S pin j)) :
    ConstantOnParts (combineFibres F) pin := by
  intro B hB x hx y hy
  obtain ⟨j, _, hBj⟩ := mem_biUnion.mp hB
  exact (mem_fibre.mp ((F j).subset hBj hx)).2.trans
    (mem_fibre.mp ((F j).subset hBj hy)).2.symm

def restrictFibre {S : Finset α} {pin : α → β} (P : Finpartition S)
    (hc : ConstantOnParts P pin) (j : β) : Finpartition (fibre S pin j) :=
  P.ofSubset (parts := P.parts.filter (fun B => B ⊆ fibre S pin j)) (filter_subset _ _) (by
    rw [sup_eq_biUnion]
    ext x
    constructor
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hB).2 hxB
    · intro hx
      obtain ⟨B, hB, hxB⟩ := P.exists_mem (mem_fibre.mp hx).1
      have hBF : B ⊆ fibre S pin j := by
        intro y hy
        exact mem_fibre.mpr ⟨P.subset hB hy, (hc B hB y hy x hxB).trans (mem_fibre.mp hx).2⟩
      exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hB, hBF⟩, hxB⟩)

@[simp] theorem restrictFibre_parts {S : Finset α} {pin : α → β}
    (P : Finpartition S) (hc : ConstantOnParts P pin) (j : β) :
    (restrictFibre P hc j).parts = P.parts.filter (fun B => B ⊆ fibre S pin j) := rfl

/-- Pin-constant partitions are independent partitions of all fibres, including empty fibres. -/
def fibrePartitionEquiv [Fintype β] (S : Finset α) (pin : α → β) :
    ((j : β) → Finpartition (fibre S pin j)) ≃
      {P : Finpartition S // ConstantOnParts P pin} where
  toFun F := ⟨combineFibres F, combineFibres_constant F⟩
  invFun P := restrictFibre P.val P.property
  left_inv F := by
    funext j
    apply Finpartition.ext
    ext B
    simp only [restrictFibre_parts, mem_filter, combineFibres_parts]
    constructor
    · rintro ⟨hBc, hBj⟩
      obtain ⟨k, _, hBk⟩ := mem_biUnion.mp hBc
      obtain ⟨x, hxB⟩ := (F k).nonempty_of_mem_parts hBk
      have hkj : k = j := (mem_fibre.mp ((F k).subset hBk hxB)).2.symm.trans
        (mem_fibre.mp (hBj hxB)).2
      cases hkj
      exact hBk
    · intro hBj
      exact ⟨mem_biUnion.mpr ⟨j, mem_univ j, hBj⟩, (F j).subset hBj⟩
  right_inv P := by
    apply Subtype.ext
    apply Finpartition.ext
    ext B
    simp only [combineFibres_parts, mem_biUnion, restrictFibre_parts, mem_filter]
    constructor
    · rintro ⟨j, _, hB, _⟩; exact hB
    · intro hB
      obtain ⟨x, hxB⟩ := P.val.nonempty_of_mem_parts hB
      refine ⟨pin x, mem_univ _, hB, ?_⟩
      intro y hy
      exact mem_fibre.mpr ⟨P.val.subset hB hy, P.property B hB y hy x hxB⟩

theorem combineFibres_prod [Fintype β] {S : Finset α} {pin : α → β}
    (F : (j : β) → Finpartition (fibre S pin j))
    {R : Type*} [CommMonoid R] (w : Finset α → R) :
    (∏ B ∈ (combineFibres F).parts, w B) = ∏ j, ∏ B ∈ (F j).parts, w B := by
  rw [combineFibres_parts]
  apply prod_biUnion
  intro j _ k _ hjk
  apply disjoint_left.mpr
  intro B hBj hBk
  obtain ⟨x, hxB⟩ := (F j).nonempty_of_mem_parts hBj
  exact hjk ((mem_fibre.mp ((F j).subset hBj hxB)).2.symm.trans
    (mem_fibre.mp ((F k).subset hBk hxB)).2)

theorem fibre_partition_product_sum [Fintype β] (S : Finset α) (pin : α → β)
    {R : Type*} [CommSemiring R] (w : Finset α → R) :
    (∑ P : {P : Finpartition S // ConstantOnParts P pin}, ∏ B ∈ P.val.parts, w B) =
      ∏ j, ∑ P : Finpartition (fibre S pin j), ∏ B ∈ P.parts, w B := by
  rw [Fintype.prod_sum]
  symm
  apply Fintype.sum_equiv (fibrePartitionEquiv S pin)
  intro F
  exact (combineFibres_prod F w).symm

/-- Each large block contributes its signed factorial and one unit of degree. -/
def blockPolynomial (r : ℕ) (B : Finset α) : Polynomial ℤ :=
  if r < B.card then Polynomial.monomial 1 (starBlockCoefficient (R := ℤ) B) else 0

theorem blockPolynomial_prod {S : Finset α} (P : Finpartition S) (r : ℕ) :
    (∏ B ∈ P.parts, blockPolynomial r B) =
      if ∀ B ∈ P.parts, r < B.card then
        Polynomial.monomial P.parts.card (Monomial.binetMincCoefficient (R := ℤ) P) else 0 := by
  by_cases h : ∀ B ∈ P.parts, r < B.card
  · rw [ite_eq_left h]
    have he : (∏ B ∈ P.parts, blockPolynomial r B) =
        ∏ B ∈ P.parts, Polynomial.monomial 1 (starBlockCoefficient (R := ℤ) B) := by
      apply prod_congr rfl
      intro B hB
      exact ite_eq_left (h B hB)
    rw [he, prod_integer_monomials, ← binet_coefficient_product]
    simp
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨B, hB, hbad⟩ := h
    apply prod_eq_zero hB
    simp [blockPolynomial, hbad]

/-- Generic polynomial factorization, with no residual-class parameters. -/
theorem fibre_polynomial [Fintype β] (S : Finset α) (pin : α → β) (r : ℕ) :
    (∑ P : Finpartition S,
      if (∀ B ∈ P.parts, r < B.card) ∧ ConstantOnParts P pin then
        Polynomial.monomial P.parts.card (Monomial.binetMincCoefficient (R := ℤ) P) else 0) =
      ∏ j, largeCompletionPolynomial r (fibre S pin j).card := by
  calc
    _ = ∑ P : Finpartition S,
          if ConstantOnParts P pin then ∏ B ∈ P.parts, blockPolynomial r B else 0 := by
      apply sum_congr rfl
      intro P _
      rw [blockPolynomial_prod]
      by_cases hc : ConstantOnParts P pin <;> simp [hc]
    _ = ∑ P : {P : Finpartition S // ConstantOnParts P pin},
          ∏ B ∈ P.val.parts, blockPolynomial r B := by
      rw [← sum_filter]
      exact sum_subtype (univ.filter fun P : Finpartition S => ConstantOnParts P pin)
        (by intro P; simp) _
    _ = ∏ j, ∑ P : Finpartition (fibre S pin j), ∏ B ∈ P.parts, blockPolynomial r B :=
      fibre_partition_product_sum S pin (blockPolynomial r)
    _ = _ := by
      apply prod_congr rfl
      intro j _
      simp_rw [blockPolynomial_prod]
      exact subset_large_polynomial (fibre S pin j) r

/-- Coefficient extraction selects any desired set of total block counts. -/
theorem terminal_polynomial_equivalence {n : ℕ} (S : Finset (Fin n))
    (pin : Fin n → Fin n) (d : Fin n → Fin (n + 1))
    (hd : ∀ j, (S.filter fun x => pin x = j).card = (d j).val)
    (accept : ℕ → Prop) (r : ℕ) :
    (∑ P : Finpartition S,
      if (∀ B ∈ P.parts, r < B.card) ∧ ConstantOnParts P pin ∧ accept P.parts.card then
        Monomial.binetMincCoefficient (R := ℤ) P else 0) =
      ∑ h ∈ range (n + 1), if accept h then
        (∏ j, largeCompletionPolynomial r (d j).val).coeff h else 0 := by
  have he : (∏ j, largeCompletionPolynomial r (d j).val) =
      ∑ P : Finpartition S,
        if (∀ B ∈ P.parts, r < B.card) ∧ ConstantOnParts P pin then
          Polynomial.monomial P.parts.card (Monomial.binetMincCoefficient (R := ℤ) P) else 0 := by
    have hf := fibre_polynomial S pin r
    simp only [fibre, hd] at hf
    refine hf.symm.trans ?_
    apply sum_congr rfl
    intro P _
    by_cases hv : (∀ B ∈ P.parts, r < B.card) ∧ ConstantOnParts P pin
    · rw [ite_eq_left hv, ite_eq_left hv]
    · rw [ite_eq_right hv, ite_eq_right hv]
  rw [he]
  simp_rw [Polynomial.finsetSum_coeff]
  have hdist (h : ℕ) (f : Finpartition S → ℤ) :
      (if accept h then ∑ P, f P else 0) = ∑ P, if accept h then f P else 0 := by
    by_cases hh : accept h <;> simp [hh]
  simp_rw [hdist]
  rw [sum_comm]
  apply sum_congr rfl
  intro P _
  have hcard : P.parts.card < n + 1 := by
    have h₁ := P.card_parts_le_card
    have h₂ : S.card ≤ n := (card_le_card (subset_univ S)).trans_eq (card_fin n)
    omega
  have hmem : P.parts.card ∈ range (n + 1) := mem_range.mpr hcard
  by_cases hv : (∀ B ∈ P.parts, r < B.card) ∧ ConstantOnParts P pin
  · simp_rw [ite_eq_left hv, Polynomial.coeff_monomial]
    rw [sum_eq_single P.parts.card]
    · by_cases ha : accept P.parts.card
      · rw [ite_eq_left ⟨hv.1, hv.2, ha⟩, ite_eq_left ha, ite_eq_left rfl]
      · have hn : ¬ ((∀ B ∈ P.parts, r < B.card) ∧ ConstantOnParts P pin ∧ accept P.parts.card) :=
          fun hh => ha hh.2.2
        rw [ite_eq_right hn, ite_eq_right ha]
    · intro h _ hne
      simp [Ne.symm hne]
    · exact fun h => False.elim (h hmem)
  · have hn : ¬ ((∀ B ∈ P.parts, r < B.card) ∧ ConstantOnParts P pin ∧ accept P.parts.card) := by
      intro hh
      exact hv ⟨hh.1, hh.2.1⟩
    simp [hv, hn]

end
end FibreProof
end Permanent
