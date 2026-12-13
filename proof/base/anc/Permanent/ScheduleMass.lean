import Permanent.ResidualZero

/-! Instantiate residual correctness with the paper's telescoping cutoff
weights. The schedule t has t(0)=0 and t(j+1)=r_j+1; its last value is K+1. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq

def scheduleWeights (t : ℕ → ℕ) (ℓ : ℕ) (s : Fin ℓ) : ℕ := t (s.val + 1) - t s.val

theorem scheduleWeights_sum (t : ℕ → ℕ) (ht : Monotone t) (h0 : t 0 = 0) (ℓ : ℕ) :
    (∑ s : Fin ℓ, scheduleWeights t ℓ s) = t ℓ := by
  unfold scheduleWeights
  rw [Fin.sum_univ_eq_sum_range (fun j => t (j + 1) - t j) ℓ]
  exact cutoff_increment_sum t ht h0 ℓ

theorem schedule_mass_bound {n ℓ : ℕ} (D : ClassData n ℓ)
    (t : ℕ → ℕ) (ht : Monotone t) (h0 : t 0 = 0)
    (hcutoffs : ∀ s, D.tests s + 1 = t (s.val + 1)) (b : ℕ) :
    (∑ s, scheduleWeights t ℓ s * (if D.tests s < b then 1 else 0)) ≤ min b (t ℓ) := by
  have he (s : Fin ℓ) : scheduleWeights t ℓ s * (if D.tests s < b then 1 else 0) =
      if t (s.val + 1) ≤ b then t (s.val + 1) - t s.val else 0 := by
    have hi : D.tests s < b ↔ t (s.val + 1) ≤ b := by rw [← hcutoffs s]; omega
    by_cases hs : D.tests s < b
    · rw [ite_eq_left hs, ite_eq_left (hi.mp hs), mul_one]
      rfl
    · rw [ite_eq_right hs, ite_eq_right (fun hh => hs (hi.mpr hh)), mul_zero]
  calc
    _ = ∑ s : Fin ℓ, if t (s.val + 1) ≤ b then t (s.val + 1) - t s.val else 0 :=
      sum_congr rfl (fun s _ => he s)
    _ = cutoffMass t ℓ b := by
      exact Fin.sum_univ_eq_sum_range (fun j => if t (j + 1) ≤ b then t (j + 1) - t j else 0) ℓ
    _ ≤ _ := cutoffMass_bound t ht h0 ℓ b

/-- Residual graph correctness with the actual telescoping mass weights;
no abstract mass inequality remains in the hypotheses. -/
theorem scheduled_residual_graph_correct {n ℓ : ℕ} {R : Type*} [CommRing R]
    (D : ClassData n ℓ) (htests : ∀ s, D.tests s < D.cutoff)
    (t : ℕ → ℕ) (ht : Monotone t) (h0 : t 0 = 0)
    (hcutoffs : ∀ s, D.tests s + 1 = t (s.val + 1)) (A : Fin n → Fin n → R) :
    D.evaluate A (D.directGraph (D.retainResidual (scheduleWeights t ℓ) (t ℓ))).output =
      ∑ P : CompletionPartition n,
        if largeStarCount D.cutoff P ≤ D.maxLarge ∧
            (∀ s, (D.threshold s).val < largeStarCount (D.tests s) P) then
          starForestWeight A P else 0 := by
  apply D.residual_class_graph_correct htests (scheduleWeights t ℓ) (t ℓ)
    (scheduleWeights_sum t ht h0 ℓ) ?_ A
  intro b
  exact (schedule_mass_bound D t ht h0 hcutoffs b).trans (min_le_left _ _)

end
end Permanent
