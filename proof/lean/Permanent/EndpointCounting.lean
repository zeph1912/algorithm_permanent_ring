import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Permanent.Counting
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.Fin

/-! Finite marked-endpoint enumeration. Generating functions plus a support
marker give a Chernoff bound, avoiding an infinite sum of vectors. The digit
cap is arbitrary, so this applies to the actual counts (each at most n).
The geometric-series envelope has no dependence on the digit cap. -/
namespace Permanent
open Finset

/-- Right images that receive at least one marked leaf. -/
def endpointSupport {n M : ℕ} (d : Fin n → Fin (M + 1)) : Finset (Fin n) :=
  univ.filter fun j => d j ≠ 0

/-- A nonzero digit records one occupied image and its marked leaf count. -/
def markedDigit (x z : ℝ) {M : ℕ} (a : Fin (M + 1)) : ℝ :=
  if a = 0 then 1 else z * x ^ a.val

theorem markedDigit_nonneg (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    {M : ℕ} (a : Fin (M + 1)) : 0 ≤ markedDigit x z a := by
  unfold markedDigit
  split_ifs <;> positivity

/-- All single-coordinate choices, with their occupancy marker. -/
theorem markedDigit_sum (M : ℕ) (x z : ℝ) :
    ∑ a : Fin (M + 1), markedDigit x z a =
      1 + z * ∑ a : Fin M, x ^ (a.val + 1) := by
  rw [Fin.sum_univ_succ]
  simp [markedDigit, ← mul_sum]

theorem positive_geometric_bound (M : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    (∑ a : Fin M, x ^ (a.val + 1)) ≤ x / (1 - x) := by
  have hgeom : (∑ a ∈ range M, x ^ a) * (1 - x) ≤ 1 := by
    rw [geom_sum_mul_neg]
    have := pow_nonneg hx M
    linarith
  have hsum : (∑ a : Fin M, x ^ (a.val + 1)) = x * (∑ a ∈ range M, x ^ a) := by
    simp_rw [pow_succ', ← Fin.sum_univ_eq_sum_range, mul_sum]
  rw [hsum]
  apply (le_div_iff₀ (by linarith : 0 < 1 - x)).2
  nlinarith

/-- Product form of the marked-endpoint generating function. -/
theorem endpoint_generating (n M : ℕ) (x z : ℝ) :
    ∑ d : Fin n → Fin (M + 1), ∏ j, markedDigit x z (d j) =
      (1 + z * ∑ a : Fin M, x ^ (a.val + 1)) ^ n := by
  rw [← Fintype.prod_sum]
  simp_rw [markedDigit_sum]
  simp

/-- The monomial records exactly support size and total marked count. -/
theorem endpoint_monomial (n M : ℕ) (x z : ℝ) (d : Fin n → Fin (M + 1)) :
    (∏ j, markedDigit x z (d j)) =
      z ^ (endpointSupport d).card * x ^ (∑ j, (d j).val) := by
  have hdigit : ∀ a : Fin (M + 1), markedDigit x z a =
      (if a ≠ 0 then z else 1) * x ^ a.val := by
    intro a
    by_cases ha : a = 0 <;> simp [markedDigit, ha]
  simp_rw [hdigit, prod_mul_distrib]
  congr 1
  · simp [endpointSupport, prod_ite]
  · rw [prod_pow_eq_pow_sum]

/-- Finite endpoint count with support at most Q. -/
noncomputable def endpointSum (n M Q : ℕ) (x : ℝ) : ℝ :=
  ∑ d : Fin n → Fin (M + 1),
    if (endpointSupport d).card ≤ Q then x ^ (∑ j, (d j).val) else 0

/-- Marking each occupied image gives a bound on all vectors with support
at most Q. This is the finite generating-function alternative to eq:endpoint-sum
followed by the paper's entropy estimate. -/
theorem endpoint_sum_bound (n M Q : ℕ) (x z : ℝ)
    (hx : 0 ≤ x) (hx1 : x < 1) (hz : 0 < z) (hz1 : z ≤ 1) :
    endpointSum n M Q x ≤ (1 + z * (x / (1 - x))) ^ n / z ^ Q := by
  have hzQ : 0 < z ^ Q := pow_pos hz _
  apply (le_div_iff₀ hzQ).2
  calc
    endpointSum n M Q x * z ^ Q ≤
        ∑ d : Fin n → Fin (M + 1), ∏ j, markedDigit x z (d j) := by
      unfold endpointSum
      rw [sum_mul]
      apply sum_le_sum
      intro d _
      by_cases hd : (endpointSupport d).card ≤ Q
      · rw [ite_eq_left hd, endpoint_monomial]
        have hpow := pow_le_pow_of_le_one hz.le hz1 hd
        have hxn : 0 ≤ x ^ (∑ j, (d j).val) := pow_nonneg hx _
        nlinarith
      · rw [ite_eq_right hd, zero_mul]
        exact prod_nonneg fun j _ => markedDigit_nonneg x z hx hz.le (d j)
    _ = (1 + z * ∑ a : Fin M, x ^ (a.val + 1)) ^ n := endpoint_generating n M x z
    _ ≤ (1 + z * (x / (1 - x))) ^ n := by
      apply pow_le_pow_left₀
      · positivity
      · have hh := mul_le_mul_of_nonneg_left
          (positive_geometric_bound M x hx hx1) hz.le
        linarith

end Permanent
