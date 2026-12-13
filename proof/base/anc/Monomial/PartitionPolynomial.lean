import Monomial.ForcedPairs
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Set-partition expressions, their homogeneous components, and singleton killing.
This develops the right-hand side used by the full Binet--Minc identity,
proved separately in `BinetMinc.lean`. -/

namespace Monomial

open Finset MvPolynomial

noncomputable section

variable {α R : Type*} [DecidableEq α] [CommRing R] {s : Finset α}

def partitionTerm (labels : α → ℕ) (c : R) (P : Finpartition s) : MvPolynomial ℕ R :=
  C c * ∏ I ∈ P.parts, X (∑ x ∈ I, labels x)

/-- The coefficient belonging to a partition in the Binet--Minc formula. -/
def binetMincCoefficient (P : Finpartition s) : R :=
  (-1) ^ (s.card - P.parts.card) * ∏ I ∈ P.parts, ((I.card - 1).factorial : R)

def partitionPolynomial (labels : α → ℕ) (c : Finpartition s → R) : MvPolynomial ℕ R :=
  ∑ P : Finpartition s, partitionTerm labels (c P) P

theorem partitionTerm_homogeneous (labels : α → ℕ) (c : R) (P : Finpartition s) :
    (partitionTerm labels c P).IsHomogeneous P.parts.card := by
  unfold partitionTerm
  apply IsHomogeneous.C_mul
  simpa using IsHomogeneous.prod P.parts
    (fun I => (X (∑ x ∈ I, labels x) : MvPolynomial ℕ R)) (fun _ => 1)
    (fun _ _ => isHomogeneous_X R _)

/-- Degree in the power-sum variables counts blocks, regardless of part labels. -/
theorem homogeneousComponent_partitionPolynomial
    (labels : α → ℕ) (c : Finpartition s → R) (m : ℕ) :
    homogeneousComponent m (partitionPolynomial labels c) =
      ∑ P : Finpartition s,
        if m = P.parts.card then partitionTerm labels (c P) P else 0 := by
  unfold partitionPolynomial
  rw [map_sum]
  apply sum_congr rfl
  intro P _
  exact homogeneousComponent_of_mem (partitionTerm_homogeneous labels (c P) P)

/-- Specialize precisely the selected power-sum variables to zero. -/
def killVariables (Y : Finset ℕ) : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
  aeval (fun j => if j ∈ Y then 0 else X j)

@[simp] theorem killVariables_C (Y : Finset ℕ) (r : R) :
    killVariables (R := R) Y (C r) = C r := by
  simp [killVariables]

@[simp] theorem killVariables_X (Y : Finset ℕ) (j : ℕ) :
    killVariables (R := R) Y (X j) = if j ∈ Y then 0 else X j := by
  simp [killVariables]

theorem kill_partitionTerm_of_singleton (labels : α → ℕ) (c : R)
    (P : Finpartition s) (Y : Finset ℕ) {x : α}
    (hx : {x} ∈ P.parts) (hlabels : labels x ∈ Y) :
    killVariables Y (partitionTerm labels c P) = 0 := by
  unfold partitionTerm
  rw [map_mul, map_prod]
  have hprod : (∏ I ∈ P.parts,
      killVariables (R := R) Y (X (∑ x ∈ I, labels x))) = 0 := by
    apply prod_eq_zero hx
    simp [hlabels]
  rw [hprod, mul_zero]

/-- After homogeneous extraction and specialization, singleton-forbidden
partitions are the only terms that need to be retained. -/
theorem kill_homogeneous_partitionPolynomial
    (labels : α → ℕ) (c : Finpartition s → R) (m : ℕ) (Y : Finset ℕ) :
    killVariables Y (homogeneousComponent m (partitionPolynomial labels c)) =
      ∑ P : Finpartition s,
        if m = P.parts.card ∧ (∀ x ∈ s, labels x ∈ Y → {x} ∉ P.parts)
        then killVariables Y (partitionTerm labels (c P) P) else 0 := by
  classical
  rw [homogeneousComponent_partitionPolynomial, map_sum]
  apply sum_congr rfl
  intro P _
  by_cases hm : m = P.parts.card
  · simp only [hm, ite_true, true_and]
    by_cases hf : ∀ x ∈ s, labels x ∈ Y → {x} ∉ P.parts
    · rw [ite_eq_left hf]
    · simp only [hf, ite_false]
      push Not at hf
      obtain ⟨x, _, hlabels, hx⟩ := hf
      exact kill_partitionTerm_of_singleton labels (c P) P Y hx hlabels
  · simp [hm]

/-- The surviving partition terms at the paper's chosen degree have exactly
the required singleton/pair structure. Labels can repeat arbitrarily. -/
theorem extracted_partition_structure (labels : α → ℕ) (Y : Finset ℕ)
    (P : Finpartition s)
    (heven : Even (s.filter (fun x => labels x ∈ Y)).card)
    (hdegree : P.parts.card = s.card - (s.filter (fun x => labels x ∈ Y)).card / 2)
    (hsurvive : ∀ x ∈ s, labels x ∈ Y → {x} ∉ P.parts) :
    ∀ I ∈ P.parts,
      (I.card = 1 ∧ ∀ x ∈ I, labels x ∉ Y) ∨
      (I.card = 2 ∧ ∀ x ∈ I, labels x ∈ Y) := by
  have h := forced_singletons_and_pairs_of_even P (filter_subset _ _) heven
    (by intro x hx; exact hsurvive x (mem_filter.mp hx).1 (mem_filter.mp hx).2) hdegree
  intro I hI
  rcases h I hI with hi | hi
  · left
    refine ⟨hi.1, ?_⟩
    intro x hx hlabels
    exact disjoint_left.mp hi.2 hx (mem_filter.mpr ⟨P.subset hI hx, hlabels⟩)
  · right
    exact ⟨hi.1, fun _ hx => (mem_filter.mp (hi.2 hx)).2⟩

/-- Singleton and pair blocks contribute factorial factors `0!` and `1!` only. -/
theorem binetMincCoefficient_eq_sign (P : Finpartition s)
    (hsmall : ∀ I ∈ P.parts, I.card = 1 ∨ I.card = 2) :
    binetMincCoefficient (R := R) P = (-1 : R) ^ (s.card - P.parts.card) := by
  unfold binetMincCoefficient
  have hf : (∏ I ∈ P.parts, ((I.card - 1).factorial : R)) = 1 := by
    apply prod_eq_one
    intro I hI
    rcases hsmall I hI with h | h <;> simp [h]
  rw [hf, mul_one]

/-- All surviving terms in the extraction have the same sign. -/
theorem extracted_coefficient_eq_sign (P : Finpartition s) {S : Finset α}
    (hS : S ⊆ s) (heven : Even S.card)
    (hdegree : P.parts.card = s.card - S.card / 2)
    (hforbid : ∀ x ∈ S, ({x} : Finset α) ∉ P.parts) :
    binetMincCoefficient (R := R) P = (-1 : R) ^ (S.card / 2) := by
  have hshape := forced_singletons_and_pairs_of_even P hS heven hforbid hdegree
  rw [binetMincCoefficient_eq_sign P (by
    intro I hI
    exact (hshape I hI).imp And.left And.left), hdegree]
  have hle := card_le_card hS
  congr 1
  omega

theorem extracted_coefficient_ne_zero [Nontrivial R] (P : Finpartition s) {S : Finset α}
    (hS : S ⊆ s) (heven : Even S.card)
    (hdegree : P.parts.card = s.card - S.card / 2)
    (hforbid : ∀ x ∈ S, ({x} : Finset α) ∉ P.parts) :
    binetMincCoefficient (R := R) P ≠ 0 := by
  rw [extracted_coefficient_eq_sign P hS heven hdegree hforbid]
  rcases neg_one_pow_eq_or R (S.card / 2) with h | h <;> simp [h]

end

end Monomial
