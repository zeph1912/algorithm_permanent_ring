import Permanent.StateCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Convert the finite generating-function estimates to an exponential rate.
The remaining scalar hypotheses are explicitly logarithmic inequalities. -/
namespace Permanent
noncomputable section

theorem generating_function_rate (n Q Δ : ℕ) (c b t z α δ γ : ℝ)
    (hc : 0 < c) (hb : 0 < b) (ht : 0 < t) (ht1 : t ≤ 1)
    (hz : 0 < z) (hz1 : z ≤ 1)
    (hQ : (Q : ℝ) ≤ α * n) (hΔ : (Δ : ℝ) ≤ δ * n)
    (hrate : Real.log c + Real.log b - δ * Real.log t - α * Real.log z ≤ γ * Real.log 2) :
    c ^ n * b ^ n / (t ^ Δ * z ^ Q) ≤ (2 : ℝ) ^ (γ * n) := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_rpow (by norm_num)]
  have htlog := Real.log_nonpos ht.le ht1
  have hzlog := Real.log_nonpos hz.le hz1
  have hQlog := mul_le_mul_of_nonpos_right hQ hzlog
  have hΔlog := mul_le_mul_of_nonpos_right hΔ htlog
  have hN := mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  nlinarith

end
end Permanent
