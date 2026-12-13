import Monomial.CyclePartitions
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Functions constant on partition blocks and factorization of their weighted sums. -/

namespace Monomial

open Equiv Equiv.Perm Finset
open scoped Classical

noncomputable section

variable {α β : Type*} [Fintype α]

def partIndex (P : Finpartition (univ : Finset α)) (x : α) : P.parts :=
  ⟨P.part x, P.part_mem.mpr (mem_univ x)⟩

def blockRepresentative (P : Finpartition (univ : Finset α)) (I : P.parts) : I.val :=
  ⟨(P.nonempty_of_mem_parts I.property).choose, (P.nonempty_of_mem_parts I.property).choose_spec⟩

theorem partIndex_representative (P : Finpartition (univ : Finset α)) (I : P.parts) :
    partIndex P (blockRepresentative P I).val = I := by
  apply Subtype.ext
  exact P.part_eq_of_mem I.property (blockRepresentative P I).property

def BlockConstant (P : Finpartition (univ : Finset α)) (f : α → β) : Prop :=
  ∀ x y, P.part x = P.part y → f x = f y

def blockColouringEquiv (P : Finpartition (univ : Finset α)) :
    (P.parts → β) ≃ {f : α → β // BlockConstant P f} where
  toFun g := ⟨fun x => g (partIndex P x), fun x y h => congrArg g (Subtype.ext h)⟩
  invFun f I := f.val (blockRepresentative P I).val
  left_inv g := by
    funext I
    exact congrArg g (partIndex_representative P I)
  right_inv f := by
    apply Subtype.ext
    funext x
    exact f.property _ _ (congrArg Subtype.val (partIndex_representative P (partIndex P x)))

theorem invariant_constant_sameCycle (σ : Perm α) (f : α → β)
    (hf : ∀ x, f (σ x) = f x) {x y : α} (hxy : σ.SameCycle x y) : f x = f y := by
  have hpow (n : ℕ) (x : α) : f ((σ ^ n) x) = f x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, hf, ih]
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  rw [← hn, hpow]

theorem invariant_assemble_iff (P : Finpartition (univ : Finset α))
    (τ : (I : P.parts) → Perm I.val) (hτ : ∀ I, FullCycle (τ I)) (f : α → β) :
    (∀ x, f (assembleHom P τ x) = f x) ↔ BlockConstant P f := by
  constructor
  · intro hf x y hxy
    exact invariant_constant_sameCycle _ f hf ((sameCycle_assemble_iff P τ hτ x y).mpr hxy)
  · intro hf x
    apply hf
    apply (sameCycle_assemble_iff P τ hτ _ _).mp
    simpa only [sameCycle_apply_left] using (SameCycle.rfl (f := assembleHom P τ) (x := x))

variable {R : Type*} [CommRing R]

theorem prod_partition_assignment (P : Finpartition (univ : Finset α))
    (A : α → β → R) (g : P.parts → β) :
    (∏ x, A x (g (partIndex P x))) =
      ∏ I : P.parts, ∏ x : I.val, A x.val (g I) := by
  calc
    _ = ∏ z : (I : P.parts) × I.val, A z.2.val (g z.1) := by
      apply Fintype.prod_equiv (partitionEquiv P)
      intro x
      rfl
    _ = _ := Fintype.prod_sigma _

variable [Fintype β]

theorem sum_blockConstant (P : Finpartition (univ : Finset α)) (wt : (α → β) → R) :
    (∑ f : α → β, if BlockConstant P f then wt f else 0) =
      ∑ g : P.parts → β, wt (fun x => g (partIndex P x)) := by
  classical
  symm
  rw [← sum_filter]
  apply sum_bij (fun g _ => (blockColouringEquiv P g).val)
  · intro g _
    exact mem_filter.mpr ⟨mem_univ _, (blockColouringEquiv P g).property⟩
  · intro g _ h _ hgh
    exact (blockColouringEquiv P).injective (Subtype.ext hgh)
  · intro f hf
    refine ⟨(blockColouringEquiv P).symm ⟨f, (mem_filter.mp hf).2⟩, mem_univ _, ?_⟩
    exact congrArg Subtype.val ((blockColouringEquiv P).apply_symm_apply _)
  · intro _ _
    rfl

/-- An invariant assignment chooses one column independently for each cycle block. -/
theorem invariant_assignment_sum (P : Finpartition (univ : Finset α))
    (τ : (I : P.parts) → Perm I.val) (hτ : ∀ I, FullCycle (τ I)) (A : α → β → R) :
    (∑ f : α → β, if ∀ x, f (assembleHom P τ x) = f x then ∏ x, A x (f x) else 0) =
      ∏ I : P.parts, ∑ j : β, ∏ x : I.val, A x.val j := by
  simp_rw [invariant_assemble_iff P τ hτ]
  rw [sum_blockConstant]
  simp_rw [prod_partition_assignment]
  exact (Fintype.prod_sum (fun I : P.parts => fun j : β => ∏ x : I.val, A x.val j)).symm

end

end Monomial
