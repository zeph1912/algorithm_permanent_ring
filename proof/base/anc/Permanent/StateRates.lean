import Permanent.ExponentialRate
import Permanent.ScheduleMass

/-! Exponential rate bounds for the actual retained state sets. Natural
floor rounding is handled by inequalities in Q and in the source mass. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
namespace ClassData
variable {n ℓ : ℕ}

theorem states_early_rate (D : ClassData n ℓ) (hr : 1 ≤ D.cutoff)
    (c z α γ : ℝ) (hc : 1 < c) (hc2 : c < 2)
    (hroot : 1 ≤ c * (c - 1) ^ (D.cutoff - 1)) (hz : 0 < z) (hz1 : z ≤ 1)
    (hQ : (D.maxLarge : ℝ) ≤ α * n)
    (hrate : Real.log c + Real.log (1 + z / (c - 1)) - α * Real.log z ≤ γ * Real.log 2) :
    ((D.states D.retainSupport).card : ℝ) ≤
      (n + 2 : ℝ) ^ ℓ * (n + 1 : ℝ) * (2 : ℝ) ^ (γ * n) := by
  have hh := D.states_early_bound D.retainSupport (fun _ h => h) hr c z hc hc2 hroot hz hz1
  have he := generating_function_rate n D.maxLarge 0 c (1 + z / (c - 1)) 1 z α 0 γ
    (by linarith) (by positivity) (by norm_num) (by norm_num) hz hz1 hQ (by simp)
    (by simpa using hrate)
  simp only [pow_zero, one_mul] at he
  calc
    _ ≤ _ := hh
    _ = ((n + 2 : ℝ) ^ ℓ * (n + 1 : ℝ)) *
        (c ^ n * (1 + z / (c - 1)) ^ n / z ^ D.maxLarge) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

theorem states_residual_rate (D : ClassData n ℓ) (β : Fin ℓ → ℕ) (k : ℕ) (hk : 1 ≤ k)
    (hmass : ∀ b, (∑ s, β s * (if D.tests s < b then 1 else 0)) ≤ min b k)
    (c z α L γ : ℝ) (hc : 1 < c) (hc2 : c < 2)
    (hroot : 1 ≤ c * (c - 1) ^ (k - 1)) (hz : 0 < z) (hz1 : z ≤ 1)
    (hQ : (D.maxLarge : ℝ) ≤ α * n)
    (hD0 : L * n ≤ (D.requirementMass β D.initial : ℝ))
    (hrate : Real.log c + Real.log (1 + z * (c - 1)) -
      (1 - L + k * α) * Real.log (c - 1) - α * Real.log z ≤ γ * Real.log 2) :
    ((D.states (D.retainResidual β k)).card : ℝ) ≤
      (n + 2 : ℝ) ^ ℓ * (n + 1 : ℝ) * (2 : ℝ) ^ (γ * n) := by
  by_cases hs : D.retainResidual β k D.initial
  · let D0 := D.requirementMass β D.initial
    let Δ := n + k * D.maxLarge - D0
    have hsource : D0 ≤ n + k * D.maxLarge := by
      simpa only [show D.initial.2.1.card = 0 from rfl, zero_add] using hs.2
    have heq : Δ + D0 = n + k * D.maxLarge := Nat.sub_add_cancel hsource
    have hkeep (st : State n ℓ) (hst : D.retainResidual β k st) :
        st.2.1.card + D.requirementMass β st ≤ Δ + D.requirementMass β D.initial := by
      change _ ≤ Δ + D0
      rw [heq]
      exact hst.2
    have hΔ : (Δ : ℝ) ≤ (1 - L + k * α) * n := by
      have heqR := congrArg (fun a : ℕ => (a : ℝ)) heq
      push_cast at heqR
      have hq := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      change L * n ≤ (D0 : ℝ) at hD0
      nlinarith
    have hh := D.states_residual_bound (D.retainResidual β k) β k Δ hk hmass
      (fun _ h => h.1) hkeep c z hc hc2 hroot hz hz1
    have he := generating_function_rate n D.maxLarge Δ c (1 + z * (c - 1)) (c - 1) z
      α (1 - L + k * α) γ (by linarith) (by positivity) (by linarith) (by linarith)
      hz hz1 hQ hΔ hrate
    calc
      _ ≤ _ := hh
      _ = ((n + 2 : ℝ) ^ ℓ * (n + 1 : ℝ)) *
          (c ^ n * (1 + z * (c - 1)) ^ n / ((c - 1) ^ Δ * z ^ D.maxLarge)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  · rw [D.states_empty_of_source_failed _ hs, card_empty, Nat.cast_zero]
    positivity

end ClassData
end
end Permanent
