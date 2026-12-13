import Permanent.MultiscaleABP

/-! Absorb explicit elementary-label and bounded-choice overhead into a
fixed polynomial, counting vertices and edges. -/
namespace Permanent
noncomputable section

theorem classSizeFactor_bound (n r M : ℕ) (hr : r ≤ M) :
    classSizeFactor n r ≤ 40 * (M + 5) * (n + 1) ^ (M + 4) := by
  have hp : (n + 1) ^ r ≤ (n + 1) ^ (M + 2) :=
    pow_le_pow_right' (by omega) (by omega)
  have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ (M + 2) :=
    pow_le_pow_right' (by omega) (by omega)
  have hf : (r + 1) * (n + 1) ^ r ≤ (M + 1) * (n + 1) ^ (M + 2) :=
    Nat.mul_le_mul (by omega) hp
  have hn : n ^ 2 + 3 ≤ 4 * (n + 1) ^ 2 := by nlinarith only [Nat.zero_le n]
  have hb : (r + 1) * (n + 1) ^ r + n ^ 2 + 3 ≤ (M + 5) * (n + 1) ^ (M + 2) := by
    have hh := hn.trans (Nat.mul_le_mul_left 4 hp2)
    nlinarith
  have hl : classLabelSize n + 2 ≤ 40 * (n + 1) ^ 2 := by
    dsimp [classLabelSize]
    nlinarith
  calc
    classSizeFactor n r ≤ ((M + 5) * (n + 1) ^ (M + 2)) * (40 * (n + 1) ^ 2) :=
      Nat.mul_le_mul hb hl
    _ = (40 * (M + 5)) * ((n + 1) ^ (M + 2) * (n + 1) ^ 2) := by ring
    _ = _ := by rw [← pow_add]

theorem classSizeFactor_bound_real (n r M : ℕ) (hr : r ≤ M) :
    (classSizeFactor n r : ℝ) ≤ 40 * (M + 5 : ℝ) * (n + 1 : ℝ) ^ (M + 4) := by
  exact_mod_cast classSizeFactor_bound n r M hr

theorem bounded_class_term (s f : ℕ) (B F : ℝ) (hs : (s : ℝ) ≤ B) (hf : (f : ℝ) ≤ F)
    (hB : 1 ≤ B) (hF : 1 ≤ F) :
    (((s + 1) * f + 2 : ℕ) : ℝ) ≤ 4 * (B * F) := by
  have hb0 : 0 ≤ B := by linarith
  have hsf : (s : ℝ) + 1 ≤ 2 * B := by linarith
  have hm := mul_le_mul hsf hf (Nat.cast_nonneg f) (by positivity : 0 ≤ 2 * B)
  have hbf : 1 ≤ B * F := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ B - 1) (by linarith : 0 ≤ F - 1)]
  push_cast
  nlinarith

theorem metadata_polynomial_bound (n : ℕ) :
    (n + 2 : ℝ) ^ 22 ≤ (2 : ℝ) ^ 22 * (n + 1 : ℝ) ^ 22 := by
  rw [← mul_pow]
  gcongr
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end
end Permanent
