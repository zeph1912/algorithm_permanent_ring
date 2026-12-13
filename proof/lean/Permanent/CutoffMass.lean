import Permanent.Canonical

/-! Telescoping cutoff weights and their per-star mass bound.
If r_j are the selected cutoffs, let t(0)=0 and t(j+1)=r_j+1.
The increments are exactly beta_1=2, beta_j=r_j-r_(j-1).
This file derives the two hypotheses used in safe pruning and in the
measured-history invariants from that concrete telescoping construction. -/
namespace Permanent
open Finset

/-- Weighted supply from a star with b leaves, across the first l cutoffs. -/
def cutoffMass (t : ℕ → ℕ) (l b : ℕ) : ℕ :=
  ∑ j ∈ range l, if t (j + 1) ≤ b then t (j + 1) - t j else 0

/-- All cutoff increments sum to the final cap, since t(0)=0. -/
theorem cutoff_increment_sum (t : ℕ → ℕ) (ht : Monotone t) (h0 : t 0 = 0)
    (l : ℕ) : ∑ j ∈ range l, (t (j + 1) - t j) = t l := by
  induction l with
  | zero => simp [h0]
  | succ l ih =>
    rw [sum_range_succ, ih]
    have h := ht (Nat.le_succ l)
    simp only [Nat.succ_eq_add_one] at *
    omega

/-- Once a star exceeds the last cutoff, it supplies every cutoff weight. -/
theorem cutoffMass_full (t : ℕ → ℕ) (ht : Monotone t) (h0 : t 0 = 0)
    (l b : ℕ) (hb : t l ≤ b) : cutoffMass t l b = t l := by
  unfold cutoffMass
  calc
    (∑ j ∈ range l, if t (j + 1) ≤ b then t (j + 1) - t j else 0) =
        ∑ j ∈ range l, (t (j + 1) - t j) := by
      apply sum_congr rfl
      intro j hj
      have hjl : j + 1 ≤ l := by have := mem_range.mp hj; omega
      rw [ite_eq_left ((ht hjl).trans hb)]
    _ = _ := cutoff_increment_sum t ht h0 l

/-- A star supplies at most one weighted unit per leaf. -/
theorem cutoffMass_le_leaves (t : ℕ → ℕ) (ht : Monotone t) (h0 : t 0 = 0)
    (l b : ℕ) : cutoffMass t l b ≤ b := by
  induction l with
  | zero => simp [cutoffMass]
  | succ l ih =>
    unfold cutoffMass at *
    rw [sum_range_succ]
    by_cases hb : t (l + 1) ≤ b
    · rw [ite_eq_left hb]
      have hl : t l ≤ b := (ht (Nat.le_succ l)).trans hb
      have hh := cutoffMass_full t ht h0 l b hl
      unfold cutoffMass at hh
      rw [hh]
      have h := ht (Nat.le_succ l)
      omega
    · rw [ite_eq_right hb, add_zero]
      exact ih

/-- A star supplies at most the full mass k=K+1. -/
theorem cutoffMass_le_cap (t : ℕ → ℕ) (ht : Monotone t) (h0 : t 0 = 0)
    (l b : ℕ) : cutoffMass t l b ≤ t l := by
  calc
    cutoffMass t l b ≤ ∑ j ∈ range l, (t (j + 1) - t j) := by
      apply sum_le_sum
      intro j _
      split_ifs <;> omega
    _ = t l := cutoff_increment_sum t ht h0 l

/-- The paper's mass bound nu(b) ≤ min(b,k), with no asymptotics. -/
theorem cutoffMass_bound (t : ℕ → ℕ) (ht : Monotone t) (h0 : t 0 = 0)
    (l b : ℕ) : cutoffMass t l b ≤ min b (t l) :=
  le_min (cutoffMass_le_leaves t ht h0 l b) (cutoffMass_le_cap t ht h0 l b)

/-- Updating saturated requirements can only decrease the supplied mass. -/
theorem weighted_requirement_drop_le (t : ℕ → ℕ) (a : ℕ → ℕ) (l b : ℕ) :
    (∑ j ∈ range l, (t (j + 1) - t j) *
      (a j - (a j - if t (j + 1) ≤ b then 1 else 0))) ≤ cutoffMass t l b := by
  apply sum_le_sum
  intro j _
  by_cases hb : t (j + 1) ≤ b
  · rw [ite_eq_left hb, ite_eq_left hb]
    calc
      (t (j + 1) - t j) * (a j - (a j - 1)) ≤ (t (j + 1) - t j) * 1 :=
        Nat.mul_le_mul_left _ (by omega)
      _ = _ := by simp
  · simp [hb]

/-- Actual decrease in requirements has both bounds needed for a small step
in MeasuredReachable, including requirements already saturated at zero. -/
theorem weighted_requirement_drop_bound (t : ℕ → ℕ) (ht : Monotone t)
    (h0 : t 0 = 0) (a : ℕ → ℕ) (l b : ℕ) :
    (∑ j ∈ range l, (t (j + 1) - t j) *
      (a j - (a j - if t (j + 1) ≤ b then 1 else 0))) ≤ min b (t l) :=
  (weighted_requirement_drop_le t a l b).trans (cutoffMass_bound t ht h0 l b)

end Permanent
