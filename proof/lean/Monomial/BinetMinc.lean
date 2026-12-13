import Monomial.Rectangular
import Monomial.PartitionAssignments
import Monomial.PartitionPolynomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A signed-permutation form of Binet--Minc, for an arbitrary number of rows.
The signed form is grouped by cycle partitions to obtain the paper's exact
factorial-weighted formula. -/

namespace Monomial

open Finset Matrix Equiv
open scoped Classical

noncomputable section

variable {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]

omit [Fintype β] in
/-- The collision matrix has determinant one for an injection and zero otherwise. -/
theorem collision_determinant (f : α → β) :
    Matrix.det (Matrix.of (fun i j : α => if f i = f j then (1 : R) else 0)) =
      if Function.Injective f then 1 else 0 := by
  classical
  by_cases hf : Function.Injective f
  · rw [ite_eq_left hf]
    have hm : Matrix.of (fun i j : α => if f i = f j then (1 : R) else 0) =
        (1 : Matrix α α R) := by
      ext i j
      simp [Matrix.one_apply, hf.eq_iff]
    rw [hm, det_one]
  · rw [ite_eq_right hf]
    unfold Function.Injective at hf
    push Not at hf
    obtain ⟨i, j, hij, hne⟩ := hf
    apply det_zero_of_row_eq hne
    funext k
    simp [hij]

omit [Fintype β] in
/-- Signed cancellation in the stabilizer of a noninjective assignment. -/
theorem signed_stabilizer_sum (f : α → β) :
    (∑ σ : Equiv.Perm α,
      if ∀ i, f (σ i) = f i then ((Equiv.Perm.sign σ : ℤ) : R) else 0) =
        if Function.Injective f then 1 else 0 := by
  classical
  rw [← collision_determinant f, Matrix.det_apply']
  apply sum_congr rfl
  intro σ _
  by_cases hfix : ∀ i, f (σ i) = f i
  · simp [hfix]
  · rw [ite_eq_right hfix]
    push Not at hfix
    obtain ⟨i, hi⟩ := hfix
    have hp : (∏ j, if f (σ j) = f j then (1 : R) else 0) = 0 := by
      apply prod_eq_zero (mem_univ i)
      simp [hi]
    change 0 = ((Equiv.Perm.sign σ : ℤ) : R) *
      ∏ j, if f (σ j) = f j then (1 : R) else 0
    rw [hp, mul_zero]

theorem rectangularPermanent_as_function_sum (A : α → β → R) :
    rectangularPermanent A =
      ∑ f : α → β, if Function.Injective f then ∏ i, A i (f i) else 0 := by
  classical
  rw [← sum_filter]
  unfold rectangularPermanent
  apply sum_bij (fun (e : α ↪ β) _ => e.toFun)
  · intro e _
    exact mem_filter.mpr ⟨mem_univ _, e.injective⟩
  · intro e _ e' _ he
    exact Function.Embedding.ext (congrFun he)
  · intro f hf
    exact ⟨⟨f, (mem_filter.mp hf).2⟩, mem_univ _, rfl⟩
  · intro _ _
    rfl

/-- Binet--Minc before grouping by cycle partitions. The inner sum assigns
a column to each cycle of `σ`. This is a full identity for arbitrary finite
row and column types, over any commutative ring. -/
theorem rectangularPermanent_signed_permutations (A : α → β → R) :
    rectangularPermanent A =
      ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : R) *
        ∑ f : α → β, if ∀ i, f (σ i) = f i then ∏ i, A i (f i) else 0 := by
  classical
  rw [rectangularPermanent_as_function_sum]
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  have hfactor : (∑ σ : Equiv.Perm α,
      if ∀ i, f (σ i) = f i then ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (f i)
      else 0) =
      (∑ σ : Equiv.Perm α,
        if ∀ i, f (σ i) = f i then ((Equiv.Perm.sign σ : ℤ) : R) else 0) *
          ∏ i, A i (f i) := by
    simp only [sum_mul, ite_mul, zero_mul]
  rw [hfactor, signed_stabilizer_sum (R := R) f]
  simp only [ite_mul, one_mul, zero_mul]

/-- The Binet--Minc identity (`thm:binet-minc`) in its factorial-weighted
set-partition form. In fact, it holds over every commutative ring, without
any restriction on the relative numbers of rows and columns. -/
theorem binet_minc (A : α → β → R) :
    rectangularPermanent A =
      ∑ P : Finpartition (univ : Finset α),
        binetMincCoefficient (R := R) P *
          ∏ I ∈ P.parts, ∑ j : β, ∏ i ∈ I, A i j := by
  classical
  let F (σ : Perm α) : R := ((Perm.sign σ : ℤ) : R) *
    ∑ f : α → β, if ∀ i, f (σ i) = f i then ∏ i, A i (f i) else 0
  have hreindex : (∑ σ : Perm α, F σ) =
      ∑ P : Finpartition (univ : Finset α),
        ∑ τ : BlockCycleData P, F (assembleHom P (fun I => (τ I).val)) := by
    calc
      _ = ∑ d : (P : Finpartition (univ : Finset α)) × BlockCycleData P,
          F (blockCyclesEquivPerm d) := by
        exact (Fintype.sum_equiv blockCyclesEquivPerm _ F (fun _ => rfl)).symm
      _ = _ := by rw [Fintype.sum_sigma]; rfl
  rw [rectangularPermanent_signed_permutations]
  change (∑ σ : Perm α, F σ) = _
  rw [hreindex]
  apply sum_congr rfl
  intro P _
  let B : R := ∏ I : P.parts, ∑ j : β, ∏ x : I.val, A x.val j
  have hF (τ : BlockCycleData P) :
      F (assembleHom P (fun I => (τ I).val)) =
        (-1 : R) ^ (Fintype.card α - P.parts.card) * B := by
    dsimp only [F]
    rw [invariant_assignment_sum P _ (fun I => (τ I).property) A,
      sign_assemble_cycles P _ (fun I => (τ I).property)]
    simp [B]
  simp_rw [hF]
  rw [sum_const, nsmul_eq_mul, card_univ, card_blockCycleData]
  dsimp only [B]
  have hB : (∏ I : P.parts, ∑ j : β, ∏ x : I.val, A x.val j) =
      ∏ I ∈ P.parts, ∑ j : β, ∏ i ∈ I, A i j := by
    calc
      _ = ∏ I : P.parts, ∑ j : β, ∏ i ∈ I.val, A i j := by
        apply prod_congr rfl
        intro I _
        apply sum_congr rfl
        intro j _
        exact prod_coe_sort I.val (fun i => A i j)
      _ = _ := prod_coe_sort P.parts (fun I : Finset α => ∑ j : β, ∏ i ∈ I, A i j)
  rw [hB]
  simp only [binetMincCoefficient, card_univ, Nat.cast_prod]
  ring

end

end Monomial
