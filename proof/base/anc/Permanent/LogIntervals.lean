import Permanent.ExponentialRate

/-! Explicit rational enclosures of logarithms, using mathlib's proved
geometric-series remainder estimate. No floating-point assertion is trusted. -/
namespace Permanent
open Finset
noncomputable section

def logTaylor (x : ℝ) : ℝ := 2 * ∑ i ∈ range 12, x ^ (2 * i + 1) / (2 * i + 1)
def logTaylorUpper (x : ℝ) : ℝ := logTaylor x + 2 * x ^ 25 / (1 - x ^ 2)

theorem logTaylor_bounds (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    logTaylor x ≤ Real.log ((1 + x) / (1 - x)) ∧
      Real.log ((1 + x) / (1 - x)) ≤ logTaylorUpper x := by
  have hl := Real.sum_range_le_log_div hx hx1 12
  have hu := Real.log_div_le_sum_range_add hx hx1 12
  dsimp [logTaylor, logTaylorUpper]
  norm_num only [show 2 * 12 + 1 = 25 by decide] at hu
  constructor
  · convert mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring
  · convert mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring

/-- A reusable enclosure of ln 2; all endpoints are exact rationals. -/
theorem log_two_interval :
    (69314718055 / 100000000000 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (69314718057 / 100000000000 : ℝ) := by
  have h := logTaylor_bounds (1 / 3) (by norm_num) (by norm_num)
  have hl : (69314718055 / 100000000000 : ℝ) ≤ logTaylor (1 / 3) := by
    norm_num [logTaylor, sum_range_succ]
  have hu : logTaylorUpper (1 / 3) ≤ (69314718057 / 100000000000 : ℝ) := by
    norm_num [logTaylorUpper, logTaylor, sum_range_succ]
  norm_num only [show (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 by norm_num] at h
  exact ⟨hl.trans h.1, h.2.trans hu⟩

/-- Range reduction x*2^k and two rational atanh arguments suffice to
certify a logarithm interval by finite rational comparisons. -/
theorem log_interval_of_scaled_bounds (x : ℝ) (k : ℕ) (a b lo hi : ℝ)
    (hx : 0 < x) (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1)
    (hal : (1 + a) / (1 - a) ≤ x * 2 ^ k)
    (hbu : x * 2 ^ k ≤ (1 + b) / (1 - b))
    (hlo : lo + k * (69314718057 / 100000000000 : ℝ) ≤ logTaylor a)
    (hhi : logTaylorUpper b ≤ hi + k * (69314718055 / 100000000000 : ℝ)) :
    lo ≤ Real.log x ∧ Real.log x ≤ hi := by
  have hla := (logTaylor_bounds a ha ha1).1
  have hub := (logTaylor_bounds b hb hb1).2
  have hlogal := Real.log_le_log (by positivity : 0 < (1 + a) / (1 - a)) hal
  have hlogbu := Real.log_le_log (by positivity : 0 < x * 2 ^ k) hbu
  have he : Real.log (x * 2 ^ k) = Real.log x + k * Real.log 2 := by
    rw [Real.log_mul hx.ne' (by positivity), Real.log_pow]
  rw [he] at hlogal hlogbu
  have h2 := log_two_interval
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor <;> nlinarith [h2.1, h2.2]

/-- A rational root inequality is reduced to a finite integer comparison. -/
theorem rational_root_bound (u g r : ℕ) (hg : 0 < g) (hu : g ≤ u) (hr : 0 < r)
    (h : g ^ r ≤ u * (u - g) ^ (r - 1)) :
    1 ≤ (u : ℝ) / g * ((u : ℝ) / g - 1) ^ (r - 1) := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hsub : (u : ℝ) / g - 1 = ((u - g : ℕ) : ℝ) / g := by
    rw [Nat.cast_sub hu]
    field_simp
  rw [hsub, div_pow, ← mul_div_mul_comm]
  have hden : (g : ℝ) * (g : ℝ) ^ (r - 1) = (g : ℝ) ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  rw [hden]
  apply (one_le_div (pow_pos hgR r)).mpr
  exact_mod_cast h

end
end Permanent
