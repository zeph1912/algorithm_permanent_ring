import Permanent.CompletionWeights

/-! The finite partition definition of the terminal integer agrees with
the paper's product of large-star polynomials and coefficient interval. -/
namespace Permanent
open Finset Polynomial
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq

/-- W_(r,d), without using its algorithmic coefficient recurrence. -/
def largeCompletionPolynomial (r d : ℕ) : Polynomial ℤ :=
  ∑ P : CompletionPartition d,
    if ∀ B ∈ P.parts, r < B.card then
      Polynomial.monomial P.parts.card (completionCoefficient P) else 0

theorem prod_integer_monomials {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (degree : ι → ℕ) (coeff : ι → ℤ) :
    (∏ i ∈ s, Polynomial.monomial (degree i) (coeff i)) =
      Polynomial.monomial (∑ i ∈ s, degree i) (∏ i ∈ s, coeff i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, Polynomial.monomial_mul_monomial]

/-- Expanding the product chooses a large-star partition independently
at each right image; polynomial degree records the total number of stars. -/
theorem large_completion_product {n : ℕ} (r : ℕ) (d : Fin n → Fin (n + 1)) :
    (∏ j, largeCompletionPolynomial r (d j).val) =
      ∑ P : CompletionTuple d,
        if ∀ j, ∀ B ∈ (P j).parts, r < B.card then
          Polynomial.monomial (completionStarCount P) (∏ j, completionCoefficient (P j)) else 0 := by
  unfold largeCompletionPolynomial
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro P _
  by_cases h : ∀ j, ∀ B ∈ (P j).parts, r < B.card
  · rw [ite_eq_left h]
    have he : ∀ j, (if ∀ B ∈ (P j).parts, r < B.card then
          Polynomial.monomial (P j).parts.card (completionCoefficient (P j)) else 0) =
        Polynomial.monomial (P j).parts.card (completionCoefficient (P j)) :=
      fun j => ite_eq_left (h j)
    simp_rw [he]
    exact prod_integer_monomials univ _ _
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨j, B, hB, hbad⟩ := h
    apply prod_eq_zero (mem_univ j)
    have hn : ¬ ∀ B ∈ (P j).parts, r < B.card := by
      intro hall
      have := hall B hB
      omega
    rw [ite_eq_right hn]

/-- Exact coefficient-suffix formula for the terminal edge. The vector
inequality is equivalent to q >= max_s a_s, including an empty test set. -/
theorem completion_coefficient_interval {n ℓ : ℕ} (D : ClassData n ℓ)
    (d : Fin n → Fin (n + 1)) (a : Fin ℓ → Fin (n + 2)) :
    (∑ q ∈ range (D.maxLarge + 1), if ∀ s, (a s).val ≤ q then
      (∏ j, largeCompletionPolynomial D.cutoff (d j).val).coeff q else 0) =
      D.completion d a := by
  rw [large_completion_product]
  simp_rw [Polynomial.finsetSum_coeff]
  have hdist (q : ℕ) (f : CompletionTuple d → ℤ) :
      (if ∀ s, (a s).val ≤ q then ∑ P, f P else 0) =
        ∑ P, if ∀ s, (a s).val ≤ q then f P else 0 := by
    by_cases hh : ∀ s, (a s).val ≤ q <;> simp [hh]
  simp_rw [hdist]
  rw [sum_comm]
  unfold ClassData.completion
  apply sum_congr rfl
  intro P _
  by_cases hlarge : ∀ j, ∀ B ∈ (P j).parts, D.cutoff < B.card
  · simp_rw [ite_eq_left hlarge, Polynomial.coeff_monomial]
    by_cases hq : completionStarCount P ≤ D.maxLarge
    · have hmem : completionStarCount P ∈ range (D.maxLarge + 1) := mem_range.mpr (by omega)
      rw [sum_eq_single (completionStarCount P)]
      · simp only [ite_true]
        by_cases hreq : ∀ s, (a s).val ≤ completionStarCount P
        · rw [ite_eq_left hreq, ite_eq_left (show validCompletion D d a P from ⟨hlarge, hq, hreq⟩)]
        · rw [ite_eq_right hreq, ite_eq_right (show ¬ validCompletion D d a P from
            fun hh => hreq hh.2.2)]
      · intro q _ hne
        rw [ite_eq_right (Ne.symm hne)]
        split_ifs <;> rfl
      · exact fun h => False.elim (h hmem)
    · have hvalid : ¬ validCompletion D d a P := by
        intro hh; exact hq hh.2.1
      rw [ite_eq_right hvalid]
      apply sum_eq_zero
      intro q hqmem
      have hne : completionStarCount P ≠ q := by
        have := mem_range.mp hqmem
        omega
      simp [hne]
  · have hvalid : ¬ validCompletion D d a P := by
      intro hh; exact hlarge hh.1
    simp [hlarge, hvalid]

end
end Permanent
