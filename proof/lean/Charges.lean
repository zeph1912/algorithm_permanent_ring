import Permanent.StateCounting
import Permanent.LogIntervals

/- Three block-charge policies for the permanent. Uses log interval and
finite counting lemmas from R. Curticapean, arXiv:2611.03636v1, CC BY-NC-SA. -/
namespace Charges
open Finset Permanent
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Valid (c z A W L D : ℝ) : Prop where
  hc : 1 < c
  hc2 : c < 2
  hz : 0 < z
  fixed : 1000000 * (Real.log c + Real.log (1 + z / (c-1))) ≤ A * Real.log 2
  slope : -1000000 * Real.log (c-1) ≤ W * Real.log 2
  credit : L * Real.log 2 ≤ 1000000 * Real.log c
  deferred : -1000000 * Real.log z ≤ D * Real.log 2

private theorem log_c1 : ((2528247 / 20000000) : ℝ) ≤ Real.log (4539 / 4000) ∧
    Real.log (4539 / 4000) ≤ (6320619 / 50000000) := by
  apply log_interval_of_scaled_bounds (4539 / 4000) 0 (12624429 / 200000000) (31561073 / 500000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem log_z1 : ((-420572317 / 100000000) : ℝ) ≤ Real.log (1491 / 100000) ∧
    Real.log (1491 / 100000) ≤ (-210286157 / 50000000) := by
  apply log_interval_of_scaled_bounds (1491 / 100000) 7 (156177797 / 500000000) (62471119 / 200000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem log_t1 : ((-782943 / 390625) : ℝ) ≤ Real.log (539 / 4000) ∧
    Real.log (539 / 4000) ≤ (-40086681 / 20000000) := by
  apply log_interval_of_scaled_bounds (539 / 4000) 3 (9384023 / 250000000) (37536093 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem log_h1 : ((10494483 / 100000000) : ℝ) ≤ Real.log (2138 / 1925) ∧
    Real.log (2138 / 1925) ≤ (5247243 / 50000000) := by
  apply log_interval_of_scaled_bounds (2138 / 1925) 0 (52424317 / 1000000000) (26212159 / 500000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

theorem valid1 : Valid (4539 / 4000) (1491 / 100000) 333779 2891643 182374 6067577 := by
  have h1 := log_c1
  have h2 := log_z1
  have h3 := log_t1
  have h4 := log_h1
  have h5 := log_two_interval
  constructor <;> norm_num at * <;> linarith

private theorem log_c2 : ((28687767 / 50000000) : ℝ) ≤ Real.log (44373 / 25000) ∧
    Real.log (44373 / 25000) ≤ (57375537 / 100000000) := by
  apply log_interval_of_scaled_bounds (44373 / 25000) 0 (279258501 / 1000000000) (139629251 / 500000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem log_z2 : ((-14833183 / 3125000) : ℝ) ≤ Real.log (8681 / 1000000) ∧
    Real.log (8681 / 1000000) ≤ (-474661853 / 100000000) := by
  apply log_interval_of_scaled_bounds (8681 / 1000000) 7 (52657107 / 1000000000) (13164277 / 250000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem log_t2 : ((-509991 / 2000000) : ℝ) ≤ Real.log (19373 / 25000) ∧
    Real.log (19373 / 25000) ≤ (-25499547 / 100000000) := by
  apply log_interval_of_scaled_bounds (19373 / 25000) 1 (215637059 / 1000000000) (10781853 / 50000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem log_h2 : ((222803 / 20000000) : ℝ) ≤ Real.log (783601 / 774920) ∧
    Real.log (783601 / 774920) ≤ (557009 / 50000000) := by
  apply log_interval_of_scaled_bounds (783601 / 774920) 0 (696253 / 125000000) (222801 / 40000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

theorem valid2 : Valid (44373 / 25000) (8681 / 1000000) 843827 367881 827753 6847924 := by
  have h1 := log_c2
  have h2 := log_z2
  have h3 := log_t2
  have h4 := log_h2
  have h5 := log_two_interval
  constructor <;> norm_num at * <;> linarith

private theorem log_c3 : ((67705843 / 100000000) : ℝ) ≤ Real.log (24601 / 12500) ∧
    Real.log (24601 / 12500) ≤ (33852923 / 50000000) := by
  apply log_interval_of_scaled_bounds (24601 / 12500) 0 (65232743 / 200000000) (81540929 / 250000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem log_z3 : ((-460517019 / 25000000) : ℝ) ≤ Real.log (1 / 100000000) ∧
    Real.log (1 / 100000000) ≤ (-1842068073 / 100000000) := by
  apply log_interval_of_scaled_bounds (1 / 100000000) 27 (18261709 / 125000000) (146093673 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem log_t3 : ((-3244057 / 100000000) : ℝ) ≤ Real.log (12101 / 12500) ∧
    Real.log (12101 / 12500) ≤ (-1622027 / 50000000) := by
  apply log_interval_of_scaled_bounds (12101 / 12500) 1 (31883821 / 100000000) (318838211 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem log_h3 : (0 : ℝ) ≤ Real.log (96808001 / 96808000) ∧
    Real.log (96808001 / 96808000) ≤ (3 / 100000000) := by
  apply log_interval_of_scaled_bounds (96808001 / 96808000) 0 (1 / 200000000) (3 / 500000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

theorem valid3 : Valid (24601 / 12500) (1 / 100000000) 976789 46802 976788 27000000 := by
  have h1 := log_c3
  have h2 := log_z3
  have h3 := log_t3
  have h4 := log_h3
  have h5 := log_two_interval
  constructor <;> norm_num at * <;> linarith

def fee1 (b : ℕ) : ℕ := if b ≤ 3 then 2891643 * (b-1) - 182374 else 6067577
def fee2 (b : ℕ) : ℕ := if b ≤ 21 then 367881 * (b-1) - 827753 else 6847924
def fee3 (b : ℕ) : ℕ := 46802 * (b-1) - 976788

theorem one_block (b : ℕ) :
    21755*(333779*b+fee1 b) + 110407*(843827*b+fee2 b) +
    867838*(976789*b+fee3 b) ≤ 988737000000*b := by
  unfold fee1 fee2 fee3
  split_ifs <;> omega

theorem coverage (xs : List ℕ) :
    333779*xs.sum+(xs.map fee1).sum ≤ 988737*xs.sum ∨
    843827*xs.sum+(xs.map fee2).sum ≤ 988737*xs.sum ∨
    976789*xs.sum+(xs.map fee3).sum ≤ 988737*xs.sum := by
  have h : 21755*(333779*xs.sum+(xs.map fee1).sum) +
      110407*(843827*xs.sum+(xs.map fee2).sum) +
      867838*(976789*xs.sum+(xs.map fee3).sum) ≤ 988737000000*xs.sum := by
    induction xs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hh := one_block b
      omega
  omega

theorem monotone_fees (b : ℕ) :
    fee1 b ≤ fee1 (b+1) ∧ fee2 b ≤ fee2 (b+1) ∧ fee3 b ≤ fee3 (b+1) := by
  unfold fee1 fee2 fee3
  split_ifs <;> omega


theorem direct (W L : ℕ) (fee : ℕ → ℕ) (xs : List ℕ)
    (h : ∀ b ∈ xs, W*b ≤ W + L + fee b) :
    W * (xs.sum-xs.length) ≤ L*xs.length + (xs.map fee).sum := by
  have hsum : W*xs.sum ≤ W*xs.length + L*xs.length + (xs.map fee).sum := by
    induction xs with
    | nil => simp
    | cons b bs ih =>
      have hhead := h b (by simp)
      have htail := ih (fun y hy => h y (by simp [hy]))
      simp only [List.length_cons, List.sum_cons, List.map_cons, Nat.mul_add, Nat.mul_one]
      omega
  rw [Nat.mul_sub]
  omega

theorem direct1 (xs : List ℕ) (hcap : ∀ b ∈ xs, b ≤ 3) :
    2891643 * (xs.sum-xs.length) ≤ 182374*xs.length + (xs.map fee1).sum := by
  apply direct
  intro b hb
  have cap := hcap b hb
  unfold fee1
  rw [ite_eq_left cap]
  omega

theorem direct2 (xs : List ℕ) (hcap : ∀ b ∈ xs, b ≤ 21) :
    367881 * (xs.sum-xs.length) ≤ 827753*xs.length + (xs.map fee2).sum := by
  apply direct
  intro b hb
  have cap := hcap b hb
  unfold fee2
  rw [ite_eq_left cap]
  omega

theorem direct3 (xs : List ℕ) :
    46802 * (xs.sum-xs.length) ≤ 976788*xs.length + (xs.map fee3).sum := by
  apply direct
  intro b hb
  clear hb
  unfold fee3
  omega


#print axioms valid1
#print axioms valid2
#print axioms valid3
#print axioms coverage
#print axioms monotone_fees
#print axioms direct1
#print axioms direct2
#print axioms direct3
end
end Charges
