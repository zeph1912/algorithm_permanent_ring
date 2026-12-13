import ReachBound
import Permanent.MarkedClassSum

namespace Permanent
noncomputable section
open Finset Charges
open scoped Classical
attribute [local instance] completionDecidableEq
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def clippedFee (b : ℕ) := if b ≤ 598 then fee3 b else 27000000
def policyFee (s : Fin 3) : ℕ → ℕ := ![fee1,fee2,clippedFee] s
def limit (s : Fin 3) : ℕ := ![3,21,598] s
def deferred (s : Fin 3) : ℕ := ![6067577,6847924,27000000] s
def budgetUnit (s : Fin 3) : ℕ := ![654958,144910,11948] s

theorem clipped_le (u : ℕ) : clippedFee u ≤ fee3 u := by
  unfold clippedFee fee3
  split_ifs <;> omega

theorem clipped_mono (u : ℕ) : clippedFee u ≤ clippedFee (u+1) := by
  unfold clippedFee fee3
  split_ifs <;> omega

theorem full_late (s : Fin 3) (u : ℕ) (h : limit s < u) :
    policyFee s u = deferred s := by
  fin_cases s
  · change 3 < u at h
    change fee1 u = 6067577
    simp [fee1, not_le.mpr h]
  · change 21 < u at h
    change fee2 u = 6847924
    simp [fee2, not_le.mpr h]
  · change 598 < u at h
    change clippedFee u = 27000000
    simp [clippedFee, not_le.mpr h]

theorem limit_mono : Monotone limit := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

def policy (n : ℕ) (i : Fin 3) : ClassData n 3 where
  cutoff := limit i
  idx := i
  fee := fun s u => if s ≤ i then policyFee s u else 0
  late := fun s => if s ≤ i then deferred s else 0
  budget := fun s => budgetUnit s * n
  budgetBound := by
    intro s
    apply Nat.mul_le_mul_right
    fin_cases s <;> decide
  tailFee := by
    intro s u hu
    by_cases h : s ≤ i
    · simp only [ite_eq_left h, full_late s u (lt_of_le_of_lt (limit_mono h) hu)]
    · simp only [ite_eq_right h]

theorem actual_fee (n : ℕ) (i : Fin 3) (u : ℕ) :
    (policy n i).fee i u = policyFee i u := by simp [policy]

theorem actual_late (n : ℕ) (i : Fin 3) :
    (policy n i).late i = deferred i := by simp [policy]

theorem policy_bound (n : ℕ) (i : Fin 3) :
    (((policy n i).states (policy n i).keep).card : ℝ) ≤
      (n+1:ℝ)^2 * (654958*n+2:ℝ)^3 * (2:ℝ)^((988737/1000000:ℝ)*n) := by
  fin_cases i
  · apply ClassData.fee_state_bound _ (4539/4000) (1491/100000) 333779 2891643 182374
    · have hh : (policy n 0).late (policy n 0).idx = 6067577 := by rfl
      change Valid _ _ _ _ _ ((policy n 0).late (policy n 0).idx : ℝ)
      rw [hh]
      norm_num
      exact valid1
    · change 654958*n + _ = _
      omega
    · intro u hu
      change u ≤ 3 at hu
      change _ ≤ _ + (policy n 0).fee 0 u
      rw [actual_fee]
      change _ ≤ _ + fee1 u
      rw [fee1, ite_eq_left hu]
      omega
  · apply ClassData.fee_state_bound _ (44373/25000) (8681/1000000) 843827 367881 827753
    · have hh : (policy n 1).late (policy n 1).idx = 6847924 := by rfl
      change Valid _ _ _ _ _ ((policy n 1).late (policy n 1).idx : ℝ)
      rw [hh]
      norm_num
      exact valid2
    · change 144910*n + _ = _
      omega
    · intro u hu
      change u ≤ 21 at hu
      change _ ≤ _ + (policy n 1).fee 1 u
      rw [actual_fee]
      change _ ≤ _ + fee2 u
      rw [fee2, ite_eq_left hu]
      omega
  · apply ClassData.fee_state_bound (policy n 2) (24601/12500) (1/100000000) 976789 46802 976788
    · have hh : (policy n 2).late (policy n 2).idx = 27000000 := by rfl
      change Valid _ _ _ _ _ ((policy n 2).late (policy n 2).idx : ℝ)
      rw [hh]
      norm_num
      exact valid3
    · change 11948*n + _ = _
      omega
    · intro u hu
      change u ≤ 598 at hu
      change _ ≤ _ + (policy n 2).fee 2 u
      rw [actual_fee]
      change _ ≤ _ + clippedFee u
      rw [clippedFee, ite_eq_left hu]
      have hfix (x y : ℕ) : x ≤ y + (x-y) := by omega
      exact hfix (46802*(u-1)) 976788

def fits {n : ℕ} (P : CompletionPartition n) (s : Fin 3) : Prop :=
  (∑ B ∈ P.parts, policyFee s B.card) ≤ budgetUnit s * n

theorem policies_cover {n : ℕ} (P : CompletionPartition n) : ∃ i, fits P i := by
  have h := Finset.sum_le_sum (s:=P.parts) (fun B _ => one_block B.card)
  have hs : ∑ B ∈ P.parts, B.card = n := by simpa using P.sum_card_parts
  simp only [sum_add_distrib, ← mul_sum, hs] at h
  have hc := Finset.sum_le_sum (s:=P.parts) (fun B _ => clipped_le B.card)
  by_cases h1 : (∑ B ∈ P.parts, fee1 B.card) ≤ 654958*n
  · exact ⟨0, h1⟩
  by_cases h2 : (∑ B ∈ P.parts, fee2 B.card) ≤ 144910*n
  · exact ⟨1, h2⟩
  refine ⟨2,?_⟩
  change (∑ B ∈ P.parts, clippedFee B.card) ≤ 11948*n
  omega

theorem policy_source {n : ℕ} (P : CompletionPartition n) (i : Fin 3) :
    ClassPartitionValid (policy n i) P (policy n i).initial.2.2 ↔ FirstPassing (fits P) i := by
  have he (s : Fin 3) (hs : s ≤ i) :
      totalCharge (policy n i) P s = ∑ B ∈ P.parts, policyFee s B.card := by
    simp [totalCharge,policy,hs]
  change (0 + totalCharge (policy n i) P i ≤ budgetUnit i * n ∧
    ∀ s < i, budgetUnit s * n < 0 + totalCharge (policy n i) P s) ↔ _
  simp only [Nat.zero_add, FirstPassing, fits, not_le, he i le_rfl]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  rw [he s hs.le]

#print axioms policy_bound
#print axioms policies_cover
#print axioms policy_source
end
end Permanent
