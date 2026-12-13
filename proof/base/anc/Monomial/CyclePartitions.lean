import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Order.Partition.Finpartition
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cyclic permutations on the blocks of a finite partition. -/

namespace Monomial

open Equiv Equiv.Perm Finset
open scoped Classical

noncomputable section

variable {α : Type*} [Fintype α]

/-- A single orbit, allowing the identity on a singleton or empty type. -/
def FullCycle (σ : Perm α) : Prop := ∀ x y, σ.SameCycle x y

theorem fullCycle_iff_cycleType [DecidableEq α] (hn : 2 ≤ Fintype.card α) (σ : Perm α) :
    FullCycle σ ↔ σ.cycleType = {Fintype.card α} := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro h
    have hne (x : α) : σ x ≠ x := by
      obtain ⟨y, hy⟩ := exists_ne x
      intro hx
      exact hy (h x y |>.eq_of_left hx).symm
    have hs : σ.support = univ := by
      ext x
      simp [hne x]
    obtain ⟨x⟩ := (inferInstance : Nonempty α)
    have hc : σ.IsCycle := ⟨x, hne x, fun y _ => h x y⟩
    rw [hc.cycleType, hs, card_univ]
  · intro h
    have hc : σ.IsCycle := card_cycleType_eq_one.mp (by simp [h])
    have hcard : σ.support.card = Fintype.card α := by
      simpa [h] using σ.sum_cycleType.symm
    have hs : σ.support = univ := eq_univ_of_card σ.support hcard
    intro x y
    exact hc.sameCycle (mem_support.mp (hs ▸ mem_univ x))
      (mem_support.mp (hs ▸ mem_univ y))

/-- There are `(n-1)!` cyclic orderings on a nonempty block of `n` labelled elements. -/
theorem card_fullCycle : Fintype.card {σ : Perm α // FullCycle σ} =
    (Fintype.card α - 1).factorial := by
  classical
  by_cases hn : 2 ≤ Fintype.card α
  · rw [Fintype.subtype_card]
    have hfilter : (univ : Finset (Perm α)).filter FullCycle =
        univ.filter (fun σ => σ.cycleType = {Fintype.card α}) := by
      ext σ
      simp only [mem_filter, mem_univ, true_and, fullCycle_iff_cycleType hn]
    rw [hfilter, card_of_cycleType_singleton hn le_rfl, Nat.choose_self, mul_one]
  · have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hfull : ∀ σ : Perm α, FullCycle σ := fun σ x y => (Subsingleton.elim x y).sameCycle σ
    have hsub : Fintype.card α - 1 = 0 := by omega
    simp [Fintype.subtype_card, hfull, hsub]

theorem sign_fullCycle [DecidableEq α] (σ : Perm α) (hσ : FullCycle σ) :
    sign σ = (-1 : ℤˣ) ^ (Fintype.card α - 1) := by
  by_cases hn : 2 ≤ Fintype.card α
  · rw [sign_of_cycleType, (fullCycle_iff_cycleType hn σ).mp hσ]
    simp only [Multiset.sum_singleton, Multiset.card_singleton]
    have h : Fintype.card α + 1 = (Fintype.card α - 1) + 2 := by omega
    rw [h, pow_add]
    norm_num
  · have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hs : σ = 1 := Subsingleton.elim _ _
    have hsub : Fintype.card α - 1 = 0 := by omega
    simp [hs, hsub]

/-- The finite orbit partition includes fixed-point singleton blocks. -/
def cyclePartition (σ : Perm α) : Finpartition (univ : Finset α) :=
  Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid σ)

@[simp] theorem mem_cyclePartition_part (σ : Perm α) (x y : α) :
    y ∈ (cyclePartition σ).part x ↔ σ.SameCycle x y :=
  Finpartition.mem_part_ofSetoid_iff_rel

theorem cyclePartition_part_apply (σ : Perm α) (x : α) :
    (cyclePartition σ).part (σ x) = (cyclePartition σ).part x := by
  ext y
  simp only [mem_cyclePartition_part, sameCycle_apply_left]

theorem cyclePartition_block_invariant (σ : Perm α)
    (I : (cyclePartition σ).parts) (x : α) : σ x ∈ I.val ↔ x ∈ I.val := by
  rw [← (cyclePartition σ).part_eq_iff_mem I.property,
    cyclePartition_part_apply, (cyclePartition σ).part_eq_iff_mem I.property]

def cycleRestriction (σ : Perm α) (I : (cyclePartition σ).parts) : Perm I.val :=
  σ.subtypePerm (cyclePartition_block_invariant σ I)

theorem fullCycle_cycleRestriction (σ : Perm α) (I : (cyclePartition σ).parts) :
    FullCycle (cycleRestriction σ I) := by
  intro x y
  apply sameCycle_subtypePerm.mpr
  apply (mem_cyclePartition_part σ x.val y.val).mp
  rw [(cyclePartition σ).part_eq_of_mem I.property x.property]
  exact y.property

def univFinsetEquiv : (univ : Finset α) ≃ α where
  toFun := Subtype.val
  invFun x := ⟨x, mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl

def partitionEquiv (P : Finpartition (univ : Finset α)) : α ≃ Σ I : P.parts, I.val :=
  univFinsetEquiv.symm.trans P.equivSigmaParts

@[simp] theorem partitionEquiv_symm_apply (P : Finpartition (univ : Finset α))
    (I : P.parts) (x : I.val) : (partitionEquiv P).symm ⟨I, x⟩ = x.val := rfl

theorem partitionEquiv_apply_of_mem (P : Finpartition (univ : Finset α))
    (I : P.parts) (x : I.val) : partitionEquiv P x.val = ⟨I, x⟩ := by
  apply (partitionEquiv P).symm.injective
  simp only [Equiv.symm_apply_apply, partitionEquiv_symm_apply]

/-- Assemble independent permutations of the partition blocks. -/
def assembleHom (P : Finpartition (univ : Finset α)) :
    ((I : P.parts) → Perm I.val) →* Perm α where
  toFun τ := (partitionEquiv P).symm.permCongr (Perm.sigmaCongrRight τ)
  map_one' := by
    ext x
    simp [Equiv.permCongr_apply]
  map_mul' τ υ := by
    ext x
    simp only [Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply]
    rfl

theorem assembleHom_apply (P : Finpartition (univ : Finset α))
    (τ : (I : P.parts) → Perm I.val) (I : P.parts) (x : I.val) :
    assembleHom P τ x.val = (τ I x).val := by
  simp [assembleHom, Equiv.permCongr_apply, partitionEquiv_apply_of_mem]

theorem assembleHom_zpow_apply (P : Finpartition (univ : Finset α))
    (τ : (I : P.parts) → Perm I.val) (I : P.parts) (x : I.val) (z : ℤ) :
    (assembleHom P τ ^ z) x.val = ((τ I ^ z) x).val := by
  rw [← map_zpow, assembleHom_apply]
  rfl

theorem sameCycle_assemble_iff (P : Finpartition (univ : Finset α))
    (τ : (I : P.parts) → Perm I.val) (hτ : ∀ I, FullCycle (τ I)) (x y : α) :
    (assembleHom P τ).SameCycle x y ↔ P.part x = P.part y := by
  let I : P.parts := ⟨P.part x, P.part_mem.mpr (mem_univ x)⟩
  let xI : I.val := ⟨x, P.mem_part (mem_univ x)⟩
  constructor
  · rintro ⟨z, hz⟩
    have hy : y ∈ I.val := by
      rw [← hz, assembleHom_zpow_apply P τ I xI z]
      exact ((τ I ^ z) xI).property
    exact (P.part_eq_of_mem I.property hy).symm
  · intro h
    have hy : y ∈ I.val := by
      change y ∈ P.part x
      rw [h]
      exact P.mem_part (mem_univ y)
    obtain ⟨z, hz⟩ := hτ I xI ⟨y, hy⟩
    exact ⟨z, (assembleHom_zpow_apply P τ I xI z).trans (congrArg Subtype.val hz)⟩

theorem finpartition_ext_part {P Q : Finpartition (univ : Finset α)}
    (h : ∀ x, P.part x = Q.part x) : P = Q := by
  ext I
  constructor
  · intro hI
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hI
    rw [← P.part_eq_of_mem hI hx, h]
    exact Q.part_mem.mpr (mem_univ x)
  · intro hI
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hI
    rw [← Q.part_eq_of_mem hI hx, ← h]
    exact P.part_mem.mpr (mem_univ x)

theorem cyclePartition_assemble (P : Finpartition (univ : Finset α))
    (τ : (I : P.parts) → Perm I.val) (hτ : ∀ I, FullCycle (τ I)) :
    cyclePartition (assembleHom P τ) = P := by
  apply finpartition_ext_part
  intro x
  ext y
  rw [mem_cyclePartition_part, sameCycle_assemble_iff P τ hτ,
    ← P.part_eq_iff_mem (P.part_mem.mpr (mem_univ x)), eq_comm]

theorem assemble_cycleRestriction (σ : Perm α) :
    assembleHom (cyclePartition σ) (cycleRestriction σ) = σ := by
  ext x
  let I : (cyclePartition σ).parts :=
    ⟨(cyclePartition σ).part x, (cyclePartition σ).part_mem.mpr (mem_univ x)⟩
  let xI : I.val := ⟨x, (cyclePartition σ).mem_part (mem_univ x)⟩
  change assembleHom (cyclePartition σ) (cycleRestriction σ) xI.val = σ xI.val
  rw [assembleHom_apply]
  rfl

abbrev BlockCycleData (P : Finpartition (univ : Finset α)) :=
  (I : P.parts) → {τ : Perm I.val // FullCycle τ}

def assembleCycleData (d : (P : Finpartition (univ : Finset α)) × BlockCycleData P) : Perm α :=
  assembleHom d.1 (fun I => (d.2 I).val)

theorem assembleCycleData_bijective : Function.Bijective (assembleCycleData (α := α)) := by
  constructor
  · rintro ⟨P, τ⟩ ⟨Q, υ⟩ h
    have hp : P = Q := by
      have hparts := congrArg cyclePartition h
      simpa only [assembleCycleData, cyclePartition_assemble _ _ (fun I => (τ I).property),
        cyclePartition_assemble _ _ (fun I => (υ I).property)] using hparts
    subst Q
    congr 1
    funext I
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply Subtype.ext
    have he := congrArg (fun σ : Perm α => σ x.val) h
    simpa only [assembleCycleData, assembleHom_apply] using he
  · intro σ
    refine ⟨⟨cyclePartition σ, fun I => ⟨cycleRestriction σ I, fullCycle_cycleRestriction σ I⟩⟩, ?_⟩
    exact assemble_cycleRestriction σ

/-- A permutation is exactly a set partition together with one cyclic ordering
of each block, including its fixed-point singleton blocks. -/
def blockCyclesEquivPerm :
    ((P : Finpartition (univ : Finset α)) × BlockCycleData P) ≃ Perm α :=
  Equiv.ofBijective assembleCycleData assembleCycleData_bijective

theorem natCard_fullCycle : Nat.card {σ : Perm α // FullCycle σ} =
    (Fintype.card α - 1).factorial := by
  rw [Nat.card_eq_fintype_card]
  exact card_fullCycle

theorem card_blockCycleData (P : Finpartition (univ : Finset α)) :
    Fintype.card (BlockCycleData P) = ∏ I ∈ P.parts, (I.card - 1).factorial := by
  rw [← Nat.card_eq_fintype_card]
  calc
    _ = ∏ I : P.parts, Nat.card {τ : Perm I.val // FullCycle τ} := Nat.card_pi
    _ = ∏ I : P.parts, (I.val.card - 1).factorial := by
      apply prod_congr rfl
      intro I _
      simpa only [Fintype.card_coe] using (natCard_fullCycle (α := I.val))
    _ = _ := prod_coe_sort P.parts (fun I : Finset α => (I.card - 1).factorial)

theorem assembleHom_mulSingle (P : Finpartition (univ : Finset α))
    (I : P.parts) (ρ : Perm I.val) :
    assembleHom P (Pi.mulSingle I ρ) = Perm.ofSubtype ρ := by
  ext x
  let J : P.parts := ⟨P.part x, P.part_mem.mpr (mem_univ x)⟩
  let xJ : J.val := ⟨x, P.mem_part (mem_univ x)⟩
  change assembleHom P (Pi.mulSingle I ρ) xJ.val = Perm.ofSubtype ρ xJ.val
  rw [assembleHom_apply]
  by_cases h : J = I
  · subst I
    simp only [Pi.mulSingle_eq_same]
    exact (Perm.ofSubtype_apply_of_mem ρ xJ.property).symm
  · have hx : x ∉ I.val := by
      intro hx
      apply h
      apply Subtype.ext
      exact P.part_eq_of_mem I.property hx
    rw [Pi.mulSingle_eq_of_ne h, Perm.one_apply, Perm.ofSubtype_apply_of_not_mem ρ hx]

/-- The sign of a permutation preserving the blocks is the product of its block signs. -/
theorem sign_assembleHom (P : Finpartition (univ : Finset α))
    (τ : (I : P.parts) → Perm I.val) :
    sign (assembleHom P τ) = ∏ I, sign (τ I) := by
  classical
  have hmain (s : Finset P.parts) : ∀ τ : (I : P.parts) → Perm I.val,
      (∀ I ∉ s, τ I = 1) → sign (assembleHom P τ) = ∏ I ∈ s, sign (τ I) := by
    induction s using Finset.induction_on with
    | empty =>
      intro τ hτ
      have he : τ = 1 := funext (fun I => hτ I (notMem_empty I))
      simp [he]
    | @insert I s hIs ih =>
      intro τ hτ
      let υ : (J : P.parts) → Perm J.val := Function.update τ I 1
      have hυ : ∀ J ∉ s, υ J = 1 := by
        intro J hJ
        by_cases hJI : J = I
        · subst J
          simp [υ]
        · simp only [υ, Function.update_of_ne hJI]
          exact hτ J (by simp [hJ, hJI])
      have he : τ = Pi.mulSingle I (τ I) * υ := by
        funext J
        by_cases hJI : J = I
        · subst J
          simp [υ]
        · simp [υ, hJI]
      calc
        _ = sign (assembleHom P (Pi.mulSingle I (τ I)) * assembleHom P υ) := by
          rw [← map_mul, ← he]
        _ = sign (τ I) * ∏ J ∈ s, sign (υ J) := by
          rw [Perm.sign_mul, assembleHom_mulSingle, sign_ofSubtype, ih υ hυ]
        _ = _ := by
          rw [prod_insert hIs]
          congr 1
          apply prod_congr rfl
          intro J hJ
          have hJI : J ≠ I := by intro h; subst J; exact hIs hJ
          simp [υ, hJI]
  exact hmain univ τ (by simp)

theorem sum_block_pred_card (P : Finpartition (univ : Finset α)) :
    (∑ I : P.parts, (I.val.card - 1)) = Fintype.card α - P.parts.card := by
  rw [sum_coe_sort P.parts (fun I : Finset α => I.card - 1),
    sum_tsub_distrib P.parts (fun I hI =>
    (P.nonempty_of_mem_parts hI).card_pos), P.sum_card_parts]
  simp

theorem sign_assemble_cycles (P : Finpartition (univ : Finset α))
    (τ : (I : P.parts) → Perm I.val) (hτ : ∀ I, FullCycle (τ I)) :
    sign (assembleHom P τ) = (-1 : ℤˣ) ^ (Fintype.card α - P.parts.card) := by
  rw [sign_assembleHom]
  calc
    _ = ∏ I : P.parts, (-1 : ℤˣ) ^ (I.val.card - 1) := by
      apply prod_congr rfl
      intro I _
      simpa only [Fintype.card_coe] using sign_fullCycle (τ I) (hτ I)
    _ = (-1 : ℤˣ) ^ (∑ I : P.parts, (I.val.card - 1)) := prod_pow_eq_pow_sum _ _ _
    _ = _ := congrArg _ (sum_block_pred_card P)

end

end Monomial
