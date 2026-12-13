import Permanent.RateCertificate
import Permanent.StateRates

/-! Instantiate the state-rate bounds with the finite certificate, including
floor thresholds and the exact source-mass lower bound. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

def selectedThreshold (n : ℕ) (i : Fin 21) : Fin (n + 1) :=
  ⟨⌊selectedAlpha i * (n : ℝ)⌋₊, by
    apply Nat.lt_succ_of_le
    have hh : selectedAlpha i * (n : ℝ) ≤ n := by
      have ha := (selected_early_basic i).2.2.2.2.2.2.2
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simpa only [Nat.floor_natCast] using Nat.floor_mono hh⟩

theorem selectedThreshold_le (n : ℕ) (i : Fin 21) :
    ((selectedThreshold n i).val : ℝ) ≤ selectedAlpha i * n := by
  apply Nat.floor_le
  exact mul_nonneg (selected_early_basic i).2.2.2.2.2.2.1 (Nat.cast_nonneg n)

/-- Rounding each threshold down still gives D0≥Ln because its stored
requirement is H+1. This also covers small n and failed source retention. -/
theorem selected_source_mass (n : ℕ) :
    selectedL * n ≤
      ((ClassData.residualData selectedCutoff (selectedThreshold n) 16777216).requirementMass
        (scheduleWeights selectedTime 21)
        (ClassData.residualData selectedCutoff (selectedThreshold n) 16777216).initial : ℝ) := by
  rw [← selected_mass, sum_mul]
  calc
    (∑ i, ((selectedWeight i : ℝ) * selectedAlpha i) * n) =
        ∑ i, (selectedWeight i : ℝ) * (selectedAlpha i * n) := by
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, (selectedWeight i : ℝ) * ((⌊selectedAlpha i * (n : ℝ)⌋₊ : ℝ) + 1) := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (Nat.cast_nonneg _)
    _ = _ := by
      simp only [ClassData.requirementMass, ClassData.initial, ClassData.residualData,
        selectedThreshold, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        selected_schedule_weight]

private theorem metadata_bound (n ℓ : ℕ) (hℓ : ℓ ≤ 21) :
    (n + 2 : ℝ) ^ ℓ * (n + 1 : ℝ) ≤ (n + 2 : ℝ) ^ 22 := by
  have hp : (n + 2 : ℝ) ^ ℓ ≤ (n + 2 : ℝ) ^ 21 :=
    pow_le_pow_right₀ (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hℓ
  calc
    _ ≤ (n + 2 : ℝ) ^ 21 * (n + 2 : ℝ) :=
      mul_le_mul hp (by linarith) (by positivity) (by positivity)
    _ = _ := (pow_succ _ 21).symm

theorem selected_early_state_bound (n : ℕ) (i : Fin 21) :
    (((ClassData.earlyData selectedCutoff (selectedThreshold n) i).states
      (ClassData.earlyData selectedCutoff (selectedThreshold n) i).retainSupport).card : ℝ) ≤
        (n + 2 : ℝ) ^ 22 * (2 : ℝ) ^ (selectedGamma * n) := by
  let D := ClassData.earlyData selectedCutoff (selectedThreshold n) i
  obtain ⟨hr, hc, hc2, hroot, hz, hz1, _, _⟩ := selected_early_basic i
  have hh := D.states_early_rate hr (selectedC i) (selectedZ i) (selectedAlpha i) selectedGamma
    hc hc2 hroot hz hz1 (selectedThreshold_le n i) (selected_early_rate i)
  exact hh.trans (mul_le_mul_of_nonneg_right (metadata_bound n i.val (Nat.le_of_lt i.isLt)) (by positivity))

theorem selected_residual_state_bound (n : ℕ) :
    (((ClassData.residualData selectedCutoff (selectedThreshold n) 16777216).states
      ((ClassData.residualData selectedCutoff (selectedThreshold n) 16777216).retainResidual
        (scheduleWeights selectedTime 21) (selectedTime 21))).card : ℝ) ≤
        (n + 2 : ℝ) ^ 22 * (2 : ℝ) ^ (selectedGamma * n) := by
  let D := ClassData.residualData selectedCutoff (selectedThreshold n) 16777216
  have hm (b : ℕ) : (∑ s, scheduleWeights selectedTime 21 s *
      (if D.tests s < b then 1 else 0)) ≤ min b 655 := by
    simpa only [selectedTime_last] using
      schedule_mass_bound D selectedTime selectedTime_mono selectedTime_zero selectedTime_step b
  obtain ⟨hc, hc2, hroot, hz, hz1, _⟩ := selected_residual_basic
  have hQ : (D.maxLarge : ℝ) ≤ selectedResidualAlpha * n := by
    have hh := Nat.cast_div_le (α := ℝ) (m := n) (n := 16777217)
    simpa [D, ClassData.residualData, selectedResidualAlpha, div_eq_mul_inv, mul_comm] using hh
  have hh := D.states_residual_rate (scheduleWeights selectedTime 21) 655 (by decide) hm
    selectedResidualC selectedResidualZ selectedResidualAlpha selectedL selectedGamma
    hc hc2 hroot hz hz1 hQ (selected_source_mass n) selected_residual_rate
  rw [selectedTime_last]
  exact hh.trans (mul_le_mul_of_nonneg_right (metadata_bound n 21 le_rfl) (by positivity))

end
end Permanent
