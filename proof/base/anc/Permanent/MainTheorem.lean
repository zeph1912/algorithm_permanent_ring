import Permanent.SelectedStateBounds
import Permanent.PolynomialOverhead

/-! The requested nonalgorithmic main theorem: a single elementary-label
ABP over the integers, valid after specialization to every commutative ring,
with vertex-plus-edge size O*(2^(0.999994 n)). -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

private theorem combine_class_sizes (g : ℕ) (term : Fin 21 → ℕ) (last : ℕ) (B F : ℝ)
    (hg : (g : ℝ) ≤ 2 + (∑ i, (term i : ℝ)) + last)
    (ht : ∀ i, (term i : ℝ) ≤ 4 * (B * F))
    (hl : (last : ℝ) ≤ 4 * (B * F)) (hBF : 1 ≤ B * F) :
    (g : ℝ) ≤ 90 * (B * F) := by
  have hs : (∑ i, (term i : ℝ)) ≤ 21 * (4 * (B * F)) := by
    calc
      _ ≤ ∑ _i : Fin 21, 4 * (B * F) := sum_le_sum (fun i _ => ht i)
      _ = _ := by simp
  linarith

/-- Permanent has an elementary-label ABP of size O*(2^(0.999994 n))
over every commutative ring. Only the existence and size statement is made. -/
theorem main_abp : MainABPStatement := by
  refine ⟨90 * 40 * (16777216 + 5 : ℝ) * (2 : ℝ) ^ 22, 16777216 + 26, by positivity, ?_⟩
  intro n
  obtain ⟨G, hcorrect, hsize⟩ := multiscale_abp selectedCutoff (selectedThreshold n)
    selectedCutoff_strict 16777216 selectedCutoff_cap selectedTime selectedTime_mono
    selectedTime_zero selectedTime_step
  refine ⟨G, hcorrect, ?_⟩
  let B : ℝ := (n + 2 : ℝ) ^ 22 * (2 : ℝ) ^ (selectedGamma * n)
  let F : ℝ := 40 * (16777216 + 5 : ℝ) * (n + 1 : ℝ) ^ (16777216 + 4 : ℕ)
  let s (i : Fin 21) : ℕ := ((ClassData.earlyData selectedCutoff (selectedThreshold n) i).states
    (ClassData.earlyData selectedCutoff (selectedThreshold n) i).retainSupport).card
  let r : ℕ := ((ClassData.residualData selectedCutoff (selectedThreshold n) 16777216).states
    ((ClassData.residualData selectedCutoff (selectedThreshold n) 16777216).retainResidual
      (scheduleWeights selectedTime 21) (selectedTime 21))).card
  let term (i : Fin 21) : ℕ := (s i + 1) * classSizeFactor n (selectedCutoff i) + 2
  let last : ℕ := (r + 1) * classSizeFactor n 16777216 + 2
  have hrate : 1 ≤ (2 : ℝ) ^ (selectedGamma * n) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by norm_num [selectedGamma]) (Nat.cast_nonneg n))
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])) hrate
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  have ht (i : Fin 21) : (term i : ℝ) ≤ 4 * (B * F) := by
    apply bounded_class_term _ _ B F (selected_early_state_bound n i) ?_ hB hF
    exact classSizeFactor_bound_real n (selectedCutoff i) 16777216
      (Nat.le_of_lt (selectedCutoff_cap i))
  have hl : (last : ℝ) ≤ 4 * (B * F) := by
    apply bounded_class_term _ _ B F (selected_residual_state_bound n) ?_ hB hF
    exact classSizeFactor_bound_real n 16777216 16777216 le_rfl
  have hg : (G.size : ℝ) ≤ 2 + (∑ i, (term i : ℝ)) + last := by
    have hh : G.size ≤ 2 + (∑ i, term i) + last := by
      simpa only [term, last, s, r, add_assoc] using hsize
    exact_mod_cast hh
  have htotal := combine_class_sizes G.size term last B F hg ht hl
    (one_le_mul_of_one_le_of_one_le hB hF)
  calc
    (G.size : ℝ) ≤ 90 * (B * F) := htotal
    _ ≤ 90 * (((2 : ℝ) ^ 22 * (n + 1 : ℝ) ^ 22 *
        (2 : ℝ) ^ (selectedGamma * n)) * F) := by
      apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
      apply mul_le_mul_of_nonneg_right ?_ (by positivity : 0 ≤ F)
      exact mul_le_mul_of_nonneg_right (metadata_polynomial_bound n) (by positivity)
    _ = (90 * 40 * (16777216 + 5 : ℝ) * (2 : ℝ) ^ 22) *
        (n + 1 : ℝ) ^ (16777216 + 26 : ℕ) *
        (2 : ℝ) ^ ((999994 / 1000000 : ℝ) * n) := by
      have hp : (n + 1 : ℝ) ^ (16777216 + 26 : ℕ) =
          (n + 1 : ℝ) ^ 22 * (n + 1 : ℝ) ^ (16777216 + 4 : ℕ) :=
        pow_add _ 22 (16777216 + 4)
      rw [hp]
      dsimp only [F, selectedGamma]
      ac_rfl

end
end Permanent
