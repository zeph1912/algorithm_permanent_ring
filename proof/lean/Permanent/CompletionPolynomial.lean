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


end
end Permanent
