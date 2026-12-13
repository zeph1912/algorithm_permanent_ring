import Permanent.LogIntervals
import Permanent.ScheduleMass

/-! A finite rational certificate for the advertised exponent. Explicit
parameters are sufficient for the existence theorem; search maximality,
construction time and stopping-rule properties are not asserted. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

def selectedCutoff : Fin 21 → ℕ := ![1, 2, 3, 4, 6, 8, 11, 15, 20, 27, 36, 48, 64, 86, 115, 154, 206, 275, 367, 490, 654]
def selectedWeight : Fin 21 → ℕ := ![2, 1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12, 16, 22, 29, 39, 52, 69, 92, 123, 164]
def selectedC : Fin 21 → ℝ := ![(100 / 89), (13898806131 / 8589934592), (1929508399363 / 1099511627776), (1000100665705 / 549755813888), (1034239923535 / 549755813888), (1050909010111 / 549755813888), (66522828119 / 34359738368), (1073839426219 / 549755813888), (2160617876153 / 1099511627776), (135664580581 / 68719476736), (2177761773003 / 1099511627776), (1091547222419 / 549755813888), (1093543162257 / 549755813888), (2190145461225 / 1099511627776), (2192387218777 / 1099511627776), (2194069457291 / 1099511627776), (1097660432949 / 549755813888), (1098125174517 / 549755813888), (1098472877923 / 549755813888), (1098733707123 / 549755813888), (2197857655703 / 1099511627776)]
def selectedAlpha : Fin 21 → ℝ := ![(11 / 100), (938439 / 20000000), (167129 / 6250000), (72973 / 4000000), (541967 / 50000000), (756889 / 100000000), (256289 / 50000000), (352921 / 100000000), (50163 / 20000000), (176339 / 100000000), (31551 / 25000000), (90567 / 100000000), (8143 / 12500000), (23269 / 50000000), (33491 / 100000000), (24099 / 100000000), (3477 / 20000000), (12583 / 100000000), (4559 / 50000000), (413 / 6250000), (599 / 12500000)]
def selectedZ (i : Fin 21) : ℝ := selectedAlpha i * (selectedC i - 1) / (1 - selectedAlpha i)
def selectedL : ℝ := (50719751 / 100000000)
def selectedResidualC : ℝ := (1098929717831 / 549755813888)
def selectedResidualAlpha : ℝ := (1 / 16777217)
def selectedResidualZ : ℝ := selectedResidualAlpha / ((1 - selectedResidualAlpha) * (selectedResidualC - 1))
def selectedGamma : ℝ := 999994 / 1000000

private theorem early_log_c_0 : ((582669 / 5000000) : ℝ) ≤ Real.log (100 / 89) ∧
    Real.log (100 / 89) ≤ (11653383 / 100000000) := by
  apply log_interval_of_scaled_bounds (100 / 89) 0 (29100529 / 500000000) (58201059 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_0 : ((582669 / 5000000) : ℝ) ≤ Real.log (100 / 89) ∧
    Real.log (100 / 89) ≤ (11653383 / 100000000) := by
  apply log_interval_of_scaled_bounds (100 / 89) 0 (29100529 / 500000000) (58201059 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_0 : ((-418148221 / 100000000) : ℝ) ≤ Real.log (121 / 7921) ∧
    Real.log (121 / 7921) ≤ (-209074109 / 50000000) := by
  apply log_interval_of_scaled_bounds (121 / 7921) 7 (16162587 / 50000000) (323251741 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_0 :
    Real.log (selectedC 0) + Real.log (1 + selectedZ 0 / (selectedC 0 - 1)) -
      selectedAlpha 0 * Real.log (selectedZ 0) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_0
  have hb := early_log_b_0
  have hz := early_log_z_0
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_1 : ((48121181 / 100000000) : ℝ) ≤ Real.log (13898806131 / 8589934592) ∧
    Real.log (13898806131 / 8589934592) ≤ (1503787 / 3125000) := by
  apply log_interval_of_scaled_bounds (13898806131 / 8589934592) 0 (236067977 / 1000000000) (118033989 / 500000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_1 : ((2402923 / 50000000) : ℝ) ≤ Real.log (20000000 / 19061561) ∧
    Real.log (20000000 / 19061561) ≤ (4805849 / 100000000) := by
  apply log_interval_of_scaled_bounds (20000000 / 19061561) 0 (4804923 / 200000000) (3003077 / 125000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_1 : ((-174621153 / 50000000) : ℝ) ≤ Real.log (4982052098187621 / 163737562211418112) ∧
    Real.log (4982052098187621 / 163737562211418112) ≤ (-349242303 / 100000000) := by
  apply log_interval_of_scaled_bounds (4982052098187621 / 163737562211418112) 6 (321420101 / 1000000000) (160710051 / 500000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_1 :
    Real.log (selectedC 1) + Real.log (1 + selectedZ 1 / (selectedC 1 - 1)) -
      selectedAlpha 1 * Real.log (selectedZ 1) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_1
  have hb := early_log_b_1
  have hz := early_log_z_1
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_2 : ((56239913 / 100000000) : ℝ) ≤ Real.log (1929508399363 / 1099511627776) ∧
    Real.log (1929508399363 / 1099511627776) ≤ (14059979 / 25000000) := by
  apply log_interval_of_scaled_bounds (1929508399363 / 1099511627776) 0 (5480299 / 20000000) (274014951 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_2 : ((1355233 / 50000000) : ℝ) ≤ Real.log (6250000 / 6082871) ∧
    Real.log (6250000 / 6082871) ≤ (2710469 / 100000000) := by
  apply log_interval_of_scaled_bounds (6250000 / 6082871) 0 (13551507 / 1000000000) (3387877 / 250000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_2 : ((-387566569 / 100000000) : ℝ) ≤ Real.log (138716530438563723 / 6688187394761424896) ∧
    Real.log (138716530438563723 / 6688187394761424896) ≤ (-193783283 / 50000000) := by
  apply log_interval_of_scaled_bounds (138716530438563723 / 6688187394761424896) 6 (5626787 / 40000000) (35167419 / 250000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_2 :
    Real.log (selectedC 2) + Real.log (1 + selectedZ 2 / (selectedC 2 - 1)) -
      selectedAlpha 2 * Real.log (selectedZ 2) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_2
  have hb := early_log_b_2
  have hz := early_log_z_2
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_3 : ((14959543 / 25000000) : ℝ) ≤ Real.log (1000100665705 / 549755813888) ∧
    Real.log (1000100665705 / 549755813888) ≤ (2393527 / 4000000) := by
  apply log_interval_of_scaled_bounds (1000100665705 / 549755813888) 0 (29057197 / 100000000) (290571971 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_3 : ((184117 / 10000000) : ℝ) ≤ Real.log (4000000 / 3927027) ∧
    Real.log (4000000 / 3927027) ≤ (1841173 / 100000000) := by
  apply log_interval_of_scaled_bounds (4000000 / 3927027) 0 (4602797 / 500000000) (1841119 / 200000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_3 : ((-418500901 / 100000000) : ℝ) ≤ Real.log (32863014871641941 / 2158905924545150976) ∧
    Real.log (32863014871641941 / 2158905924545150976) ≤ (-209250449 / 50000000) := by
  apply log_interval_of_scaled_bounds (32863014871641941 / 2158905924545150976) 7 (3216717 / 10000000) (321671701 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_3 :
    Real.log (selectedC 3) + Real.log (1 + selectedZ 3 / (selectedC 3 - 1)) -
      selectedAlpha 3 * Real.log (selectedZ 3) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_3
  have hb := early_log_b_3
  have hz := early_log_z_3
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_4 : ((1974837 / 3125000) : ℝ) ≤ Real.log (1034239923535 / 549755813888) ∧
    Real.log (1034239923535 / 549755813888) ≤ (63194787 / 100000000) := by
  apply log_interval_of_scaled_bounds (1034239923535 / 549755813888) 0 (305862003 / 1000000000) (76465501 / 250000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_4 : ((21797 / 2000000) : ℝ) ≤ Real.log (50000000 / 49458033) ∧
    Real.log (50000000 / 49458033) ≤ (1089853 / 100000000) := by
  apply log_interval_of_scaled_bounds (50000000 / 49458033) 0 (2724601 / 500000000) (5449203 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_4 : ((-58000803 / 12500000) : ℝ) ≤ Real.log (262574399453055649 / 27189841185214562304) ∧
    Real.log (262574399453055649 / 27189841185214562304) ≤ (-464006421 / 100000000) := by
  apply log_interval_of_scaled_bounds (262574399453055649 / 27189841185214562304) 7 (52793989 / 500000000) (105587979 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_4 :
    Real.log (selectedC 4) + Real.log (1 + selectedZ 4 / (selectedC 4 - 1)) -
      selectedAlpha 4 * Real.log (selectedZ 4) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_4
  have hb := early_log_b_4
  have hz := early_log_z_4
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_5 : ((64793657 / 100000000) : ℝ) ≤ Real.log (1050909010111 / 549755813888) ∧
    Real.log (1050909010111 / 549755813888) ≤ (3239683 / 5000000) := by
  apply log_interval_of_scaled_bounds (1050909010111 / 549755813888) 0 (313090653 / 1000000000) (156545327 / 500000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_5 : ((379883 / 50000000) : ℝ) ≤ Real.log (100000000 / 99243111) ∧
    Real.log (100000000 / 99243111) ≤ (759769 / 100000000) := by
  apply log_interval_of_scaled_bounds (100000000 / 99243111) 0 (3798821 / 1000000000) (1899411 / 500000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_5 : ((-124216839 / 25000000) : ℝ) ≤ Real.log (379317341536030247 / 54559477260582125568) ∧
    Real.log (379317341536030247 / 54559477260582125568) ≤ (-496867353 / 100000000) := by
  apply log_interval_of_scaled_bounds (379317341536030247 / 54559477260582125568) 8 (56105023 / 200000000) (70131279 / 250000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_5 :
    Real.log (selectedC 5) + Real.log (1 + selectedZ 5 / (selectedC 5 - 1)) -
      selectedAlpha 5 * Real.log (selectedZ 5) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_5
  have hb := early_log_b_5
  have hz := early_log_z_5
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_6 : ((66065967 / 100000000) : ℝ) ≤ Real.log (66522828119 / 34359738368) ∧
    Real.log (66522828119 / 34359738368) ≤ (6606597 / 10000000) := by
  apply log_interval_of_scaled_bounds (66522828119 / 34359738368) 0 (79704281 / 250000000) (2550537 / 8000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_6 : ((102779 / 20000000) : ℝ) ≤ Real.log (50000000 / 49743711) ∧
    Real.log (50000000 / 49743711) ≤ (256949 / 50000000) := by
  apply log_interval_of_scaled_bounds (50000000 / 49743711) 0 (102779 / 40000000) (642369 / 250000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_6 : ((-533439959 / 100000000) : ℝ) ≤ Real.log (915894012132671 / 189908988379267072) ∧
    Real.log (915894012132671 / 189908988379267072) ≤ (-133359989 / 25000000) := by
  apply log_interval_of_scaled_bounds (915894012132671 / 189908988379267072) 8 (656253 / 6250000) (105000481 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_6 :
    Real.log (selectedC 6) + Real.log (1 + selectedZ 6 / (selectedC 6 - 1)) -
      selectedAlpha 6 * Real.log (selectedZ 6) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_6
  have hb := early_log_b_6
  have hz := early_log_z_6
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_7 : ((66952153 / 100000000) : ℝ) ≤ Real.log (1073839426219 / 549755813888) ∧
    Real.log (1073839426219 / 549755813888) ≤ (16738039 / 25000000) := by
  apply log_interval_of_scaled_bounds (1073839426219 / 549755813888) 0 (64558407 / 200000000) (80698009 / 250000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_7 : ((44193 / 12500000) : ℝ) ≤ Real.log (100000000 / 99647079) ∧
    Real.log (100000000 / 99647079) ≤ (353547 / 100000000) := by
  apply log_interval_of_scaled_bounds (100000000 / 99647079) 0 (441931 / 250000000) (70709 / 40000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_7 : ((-142274219 / 25000000) : ℝ) ≤ Real.log (184960112547468851 / 54781561017206833152) ∧
    Real.log (184960112547468851 / 54781561017206833152) ≤ (-569096873 / 100000000) := by
  apply log_interval_of_scaled_bounds (184960112547468851 / 54781561017206833152) 9 (53408767 / 200000000) (66760959 / 250000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_7 :
    Real.log (selectedC 7) + Real.log (1 + selectedZ 7 / (selectedC 7 - 1)) -
      selectedAlpha 7 * Real.log (selectedZ 7) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_7
  have hb := early_log_b_7
  have hz := early_log_z_7
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_8 : ((67552811 / 100000000) : ℝ) ≤ Real.log (2160617876153 / 1099511627776) ∧
    Real.log (2160617876153 / 1099511627776) ≤ (33776407 / 50000000) := by
  apply log_interval_of_scaled_bounds (2160617876153 / 1099511627776) 0 (40684973 / 125000000) (65095957 / 200000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_8 : ((251129 / 100000000) : ℝ) ≤ Real.log (20000000 / 19949837) ∧
    Real.log (20000000 / 19949837) ≤ (62783 / 25000000) := by
  apply log_interval_of_scaled_bounds (20000000 / 19949837) 0 (1255649 / 1000000000) (25113 / 20000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_8 : ((-150531317 / 25000000) : ℝ) ≤ Real.log (53228272737335451 / 21935077753735872512) ∧
    Real.log (53228272737335451 / 21935077753735872512) ≤ (-120425053 / 20000000) := by
  apply log_interval_of_scaled_bounds (53228272737335451 / 21935077753735872512) 9 (54055897 / 500000000) (21622359 / 200000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_8 :
    Real.log (selectedC 8) + Real.log (1 + selectedZ 8 / (selectedC 8 - 1)) -
      selectedAlpha 8 * Real.log (selectedZ 8) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_8
  have hb := early_log_b_8
  have hz := early_log_z_8
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_9 : ((17003821 / 25000000) : ℝ) ≤ Real.log (135664580581 / 68719476736) ∧
    Real.log (135664580581 / 68719476736) ≤ (68015287 / 100000000) := by
  apply log_interval_of_scaled_bounds (135664580581 / 68719476736) 0 (524073 / 1600000) (163772813 / 500000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_9 : ((176493 / 100000000) : ℝ) ≤ Real.log (100000000 / 99823661) ∧
    Real.log (100000000 / 99823661) ≤ (11031 / 6250000) := by
  apply log_interval_of_scaled_bounds (100000000 / 99823661) 0 (882473 / 1000000000) (441237 / 500000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_9 : ((-318245599 / 50000000) : ℝ) ≤ Real.log (11805032666923455 / 6859829749791850496) ∧
    Real.log (11805032666923455 / 6859829749791850496) ≤ (-127298239 / 20000000) := by
  apply log_interval_of_scaled_bounds (11805032666923455 / 6859829749791850496) 10 (68984499 / 250000000) (275937997 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_9 :
    Real.log (selectedC 9) + Real.log (1 + selectedZ 9 / (selectedC 9 - 1)) -
      selectedAlpha 9 * Real.log (selectedZ 9) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_9
  have hb := early_log_b_9
  have hz := early_log_z_9
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_10 : ((4271447 / 6250000) : ℝ) ≤ Real.log (2177761773003 / 1099511627776) ∧
    Real.log (2177761773003 / 1099511627776) ≤ (13668631 / 20000000) := by
  apply log_interval_of_scaled_bounds (2177761773003 / 1099511627776) 0 (164504149 / 500000000) (329008299 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_10 : ((63141 / 50000000) : ℝ) ≤ Real.log (25000000 / 24968449) ∧
    Real.log (25000000 / 24968449) ≤ (25257 / 20000000) := by
  apply log_interval_of_scaled_bounds (25000000 / 24968449) 0 (315709 / 500000000) (631419 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_10 : ((-669328961 / 100000000) : ℝ) ≤ Real.log (34019870332057077 / 27453100003032039424) ∧
    Real.log (34019870332057077 / 27453100003032039424) ≤ (-334664479 / 50000000) := by
  apply log_interval_of_scaled_bounds (34019870332057077 / 27453100003032039424) 10 (29632817 / 250000000) (118531269 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_10 :
    Real.log (selectedC 10) + Real.log (1 + selectedZ 10 / (selectedC 10 - 1)) -
      selectedAlpha 10 * Real.log (selectedZ 10) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_10
  have hb := early_log_b_10
  have hz := early_log_z_10
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_11 : ((34293861 / 50000000) : ℝ) ≤ Real.log (1091547222419 / 549755813888) ∧
    Real.log (1091547222419 / 549755813888) ≤ (2743509 / 4000000) := by
  apply log_interval_of_scaled_bounds (1091547222419 / 549755813888) 0 (16504917 / 50000000) (330098341 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_11 : ((90607 / 100000000) : ℝ) ≤ Real.log (100000000 / 99909433) ∧
    Real.log (100000000 / 99909433) ≤ (9061 / 10000000) := by
  apply log_interval_of_scaled_bounds (100000000 / 99909433) 0 (5663 / 12500000) (453041 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_11 : ((-351026131 / 50000000) : ℝ) ≤ Real.log (49068422496427077 / 54925791654003605504) ∧
    Real.log (49068422496427077 / 54925791654003605504) ≤ (-702052259 / 100000000) := by
  apply log_interval_of_scaled_bounds (49068422496427077 / 54925791654003605504) 11 (58637173 / 200000000) (146592933 / 500000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_11 :
    Real.log (selectedC 11) + Real.log (1 + selectedZ 11 / (selectedC 11 - 1)) -
      selectedAlpha 11 * Real.log (selectedZ 11) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_11
  have hb := early_log_b_11
  have hz := early_log_z_11
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_12 : ((68770409 / 100000000) : ℝ) ≤ Real.log (1093543162257 / 549755813888) ∧
    Real.log (1093543162257 / 549755813888) ≤ (17192603 / 25000000) := by
  apply log_interval_of_scaled_bounds (1093543162257 / 549755813888) 0 (165455999 / 500000000) (330911999 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_12 : ((16291 / 25000000) : ℝ) ≤ Real.log (12500000 / 12491857) ∧
    Real.log (12500000 / 12491857) ≤ (65167 / 100000000) := by
  apply log_interval_of_scaled_bounds (12500000 / 12491857) 0 (162913 / 500000000) (325827 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_12 : ((-183664739 / 25000000) : ℝ) ≤ Real.log (4428060377768767 / 6867471012007510016) ∧
    Real.log (4428060377768767 / 6867471012007510016) ≤ (-734658953 / 100000000) := by
  apply log_interval_of_scaled_bounds (4428060377768767 / 6867471012007510016) 11 (138126097 / 1000000000) (69063049 / 500000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_12 :
    Real.log (selectedC 12) + Real.log (1 + selectedZ 12 / (selectedC 12 - 1)) -
      selectedAlpha 12 * Real.log (selectedZ 12) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_12
  have hb := early_log_b_12
  have hz := early_log_z_12
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_13 : ((8613773 / 12500000) : ℝ) ≤ Real.log (2190145461225 / 1099511627776) ∧
    Real.log (2190145461225 / 1099511627776) ≤ (68910187 / 100000000) := by
  apply log_interval_of_scaled_bounds (2190145461225 / 1099511627776) 0 (1657671 / 5000000) (331534201 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_13 : ((46547 / 100000000) : ℝ) ≤ Real.log (50000000 / 49976731) ∧
    Real.log (50000000 / 49976731) ≤ (931 / 2000000) := by
  apply log_interval_of_scaled_bounds (50000000 / 49976731) 0 (29093 / 125000000) (46549 / 200000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_13 : ((-768029789 / 100000000) : ℝ) ≤ Real.log (25377958670524781 / 54949996852733280256) ∧
    Real.log (25377958670524781 / 54949996852733280256) ≤ (-384014893 / 50000000) := by
  apply log_interval_of_scaled_bounds (25377958670524781 / 54949996852733280256) 12 (308361881 / 1000000000) (154180941 / 500000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_13 :
    Real.log (selectedC 13) + Real.log (1 + selectedZ 13 / (selectedC 13 - 1)) -
      selectedAlpha 13 * Real.log (selectedZ 13) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_13
  have hb := early_log_b_13
  have hz := early_log_z_13
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_14 : ((8626561 / 12500000) : ℝ) ≤ Real.log (2192387218777 / 1099511627776) ∧
    Real.log (2192387218777 / 1099511627776) ≤ (69012491 / 100000000) := by
  apply log_interval_of_scaled_bounds (2192387218777 / 1099511627776) 0 (16599471 / 50000000) (331989421 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_14 : ((6699 / 20000000) : ℝ) ≤ Real.log (100000000 / 99966509) ∧
    Real.log (100000000 / 99966509) ≤ (16749 / 50000000) := by
  apply log_interval_of_scaled_bounds (100000000 / 99966509) 0 (167483 / 1000000000) (41871 / 250000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_14 : ((-3202947 / 400000) : ℝ) ≤ Real.log (36601496418214491 / 109914339033674153984) ∧
    Real.log (36601496418214491 / 109914339033674153984) ≤ (-800736747 / 100000000) := by
  apply log_interval_of_scaled_bounds (36601496418214491 / 109914339033674153984) 12 (76982573 / 500000000) (153965147 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_14 :
    Real.log (selectedC 14) + Real.log (1 + selectedZ 14 / (selectedC 14 - 1)) -
      selectedAlpha 14 * Real.log (selectedZ 14) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_14
  have hb := early_log_b_14
  have hz := early_log_z_14
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_15 : ((6908919 / 10000000) : ℝ) ≤ Real.log (2194069457291 / 1099511627776) ∧
    Real.log (2194069457291 / 1099511627776) ≤ (69089193 / 100000000) := by
  apply log_interval_of_scaled_bounds (2194069457291 / 1099511627776) 0 (66466123 / 200000000) (41541327 / 125000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_15 : ((241 / 1000000) : ℝ) ≤ Real.log (100000000 / 99975901) ∧
    Real.log (100000000 / 99975901) ≤ (24103 / 100000000) := by
  apply log_interval_of_scaled_bounds (100000000 / 99975901) 0 (120509 / 1000000000) (12051 / 100000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_15 : ((-33340119 / 4000000) : ℝ) ≤ Real.log (26377749133481985 / 109924665646882226176) ∧
    Real.log (26377749133481985 / 109924665646882226176) ≤ (-208375743 / 25000000) := by
  apply log_interval_of_scaled_bounds (26377749133481985 / 109924665646882226176) 13 (10176209 / 31250000) (325638689 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_15 :
    Real.log (selectedC 15) + Real.log (1 + selectedZ 15 / (selectedC 15 - 1)) -
      selectedAlpha 15 * Real.log (selectedZ 15) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_15
  have hb := early_log_b_15
  have hz := early_log_z_15
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_16 : ((69146209 / 100000000) : ℝ) ≤ Real.log (1097660432949 / 549755813888) ∧
    Real.log (1097660432949 / 549755813888) ≤ (17286553 / 25000000) := by
  apply log_interval_of_scaled_bounds (1097660432949 / 549755813888) 0 (166292101 / 500000000) (332584203 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_16 : ((3477 / 20000000) : ℝ) ≤ Real.log (20000000 / 19996523) ∧
    Real.log (20000000 / 19996523) ≤ (4347 / 25000000) := by
  apply log_interval_of_scaled_bounds (20000000 / 19996523) 0 (21733 / 250000000) (86933 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_16 : ((-216512921 / 25000000) : ℝ) ≤ Real.log (1905064360475097 / 10993204776795111424) ∧
    Real.log (1905064360475097 / 10993204776795111424) ≤ (-866051681 / 100000000) := by
  apply log_interval_of_scaled_bounds (1905064360475097 / 10993204776795111424) 13 (21678433 / 125000000) (34685493 / 200000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_16 :
    Real.log (selectedC 16) + Real.log (1 + selectedZ 16 / (selectedC 16 - 1)) -
      selectedAlpha 16 * Real.log (selectedZ 16) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_16
  have hb := early_log_b_16
  have hz := early_log_z_16
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_17 : ((3459427 / 5000000) : ℝ) ≤ Real.log (1098125174517 / 549755813888) ∧
    Real.log (1098125174517 / 549755813888) ≤ (69188543 / 100000000) := by
  apply log_interval_of_scaled_bounds (1098125174517 / 549755813888) 0 (332772429 / 1000000000) (33277243 / 100000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_17 : ((6291 / 50000000) : ℝ) ≤ Real.log (100000000 / 99987417) ∧
    Real.log (100000000 / 99987417) ≤ (2517 / 20000000) := by
  apply log_interval_of_scaled_bounds (100000000 / 99987417) 0 (31459 / 500000000) (62919 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_17 : ((-898297807 / 100000000) : ℝ) ≤ Real.log (6900131664794707 / 54968663811393847296) ∧
    Real.log (6900131664794707 / 54968663811393847296) ≤ (-224574451 / 25000000) := by
  apply log_interval_of_scaled_bounds (6900131664794707 / 54968663811393847296) 13 (2793347 / 200000000) (872921 / 62500000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_17 :
    Real.log (selectedC 17) + Real.log (1 + selectedZ 17 / (selectedC 17 - 1)) -
      selectedAlpha 17 * Real.log (selectedZ 17) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_17
  have hb := early_log_b_17
  have hz := early_log_z_17
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_18 : ((34610099 / 50000000) : ℝ) ≤ Real.log (1098472877923 / 549755813888) ∧
    Real.log (1098472877923 / 549755813888) ≤ (69220201 / 100000000) := by
  apply log_interval_of_scaled_bounds (1098472877923 / 549755813888) 0 (66582637 / 200000000) (166456593 / 500000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_18 : ((9117 / 100000000) : ℝ) ≤ Real.log (50000000 / 49995441) ∧
    Real.log (50000000 / 49995441) ≤ (57 / 625000) := by
  apply log_interval_of_scaled_bounds (50000000 / 49995441) 0 (5699 / 125000000) (45593 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_18 : ((-232611877 / 25000000) : ℝ) ≤ Real.log (2501601094935565 / 27485284357644484608) ∧
    Real.log (2501601094935565 / 27485284357644484608) ≤ (-186089501 / 20000000) := by
  apply log_interval_of_scaled_bounds (2501601094935565 / 27485284357644484608) 14 (197176119 / 1000000000) (4929403 / 25000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_18 :
    Real.log (selectedC 18) + Real.log (1 + selectedZ 18 / (selectedC 18 - 1)) -
      selectedAlpha 18 * Real.log (selectedZ 18) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_18
  have hb := early_log_b_18
  have hz := early_log_z_18
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_19 : ((3462197 / 5000000) : ℝ) ≤ Real.log (1098733707123 / 549755813888) ∧
    Real.log (1098733707123 / 549755813888) ≤ (69243943 / 100000000) := by
  apply log_interval_of_scaled_bounds (1098733707123 / 549755813888) 0 (333018733 / 1000000000) (166509367 / 500000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_19 : ((6607 / 100000000) : ℝ) ≤ Real.log (6250000 / 6249587) ∧
    Real.log (6250000 / 6249587) ≤ (661 / 10000000) := by
  apply log_interval_of_scaled_bounds (6250000 / 6249587) 0 (33041 / 1000000000) (16521 / 500000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_19 : ((-962599439 / 100000000) : ℝ) ≤ Real.log (226727869906055 / 3435746787648864256) ∧
    Real.log (226727869906055 / 3435746787648864256) ≤ (-240649859 / 25000000) := by
  apply log_interval_of_scaled_bounds (226727869906055 / 3435746787648864256) 14 (39013263 / 1000000000) (2438329 / 62500000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_19 :
    Real.log (selectedC 19) + Real.log (1 + selectedZ 19 / (selectedC 19 - 1)) -
      selectedAlpha 19 * Real.log (selectedZ 19) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_19
  have hb := early_log_b_19
  have hz := early_log_z_19
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem early_log_c_20 : ((69261697 / 100000000) : ℝ) ≤ Real.log (2197857655703 / 1099511627776) ∧
    Real.log (2197857655703 / 1099511627776) ≤ (692617 / 1000000) := by
  apply log_interval_of_scaled_bounds (2197857655703 / 1099511627776) 0 (33309767 / 100000000) (333097671 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_b_20 : ((4791 / 100000000) : ℝ) ≤ Real.log (12500000 / 12499401) ∧
    Real.log (12500000 / 12499401) ≤ (2397 / 50000000) := by
  apply log_interval_of_scaled_bounds (12500000 / 12499401) 0 (599 / 25000000) (23961 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_log_z_20 : ((-994699037 / 100000000) : ℝ) ≤ Real.log (657909270728273 / 13743236739734962176) ∧
    Real.log (657909270728273 / 13743236739734962176) ≤ (-497349517 / 50000000) := by
  apply log_interval_of_scaled_bounds (657909270728273 / 13743236739734962176) 15 (110690911 / 500000000) (221381823 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem early_rate_20 :
    Real.log (selectedC 20) + Real.log (1 + selectedZ 20 / (selectedC 20 - 1)) -
      selectedAlpha 20 * Real.log (selectedZ 20) ≤ selectedGamma * Real.log 2 := by
  have hc := early_log_c_20
  have hb := early_log_b_20
  have hz := early_log_z_20
  have h2 := log_two_interval.1
  norm_num [selectedC, selectedZ, selectedAlpha, selectedGamma] at *
  linarith

private theorem res_log_c : ((34630889 / 50000000) : ℝ) ≤ Real.log (1098929717831 / 549755813888) ∧
    Real.log (1098929717831 / 549755813888) ≤ (69261781 / 100000000) := by
  apply log_interval_of_scaled_bounds (1098929717831 / 549755813888) 0 (33309803 / 100000000) (333098031 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem res_log_b : ((1 / 25000000) : ℝ) ≤ Real.log (16777217 / 16777216) ∧
    Real.log (16777217 / 16777216) ≤ (7 / 100000000) := by
  apply log_interval_of_scaled_bounds (16777217 / 16777216) 0 (29 / 1000000000) (3 / 100000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem res_log_t : ((-52953 / 50000000) : ℝ) ≤ Real.log (549173903943 / 549755813888) ∧
    Real.log (549173903943 / 549755813888) ≤ (-105903 / 100000000) := by
  apply log_interval_of_scaled_bounds (549173903943 / 549755813888) 1 (166431281 / 500000000) (332862563 / 1000000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

private theorem res_log_z : ((-166344733 / 10000000) : ℝ) ≤ Real.log (32768 / 549173903943) ∧
    Real.log (32768 / 549173903943) ≤ (-1663447327 / 100000000) := by
  apply log_interval_of_scaled_bounds (32768 / 549173903943) 24 (132381 / 250000000) (21181 / 40000000)
  all_goals norm_num [logTaylorUpper, logTaylor, sum_range_succ]

theorem selected_residual_rate :
    Real.log selectedResidualC + Real.log (1 + selectedResidualZ * (selectedResidualC - 1)) -
      (1 - selectedL + 655 * selectedResidualAlpha) * Real.log (selectedResidualC - 1) -
      selectedResidualAlpha * Real.log selectedResidualZ ≤ selectedGamma * Real.log 2 := by
  have hc := res_log_c
  have hb := res_log_b
  have ht := res_log_t
  have hz := res_log_z
  have h2 := log_two_interval.1
  norm_num [selectedResidualC, selectedResidualAlpha, selectedResidualZ, selectedL, selectedGamma] at *
  linarith

theorem selected_early_rate (i : Fin 21) :
    Real.log (selectedC i) + Real.log (1 + selectedZ i / (selectedC i - 1)) -
      selectedAlpha i * Real.log (selectedZ i) ≤ selectedGamma * Real.log 2 := by
  fin_cases i
  · exact early_rate_0
  · exact early_rate_1
  · exact early_rate_2
  · exact early_rate_3
  · exact early_rate_4
  · exact early_rate_5
  · exact early_rate_6
  · exact early_rate_7
  · exact early_rate_8
  · exact early_rate_9
  · exact early_rate_10
  · exact early_rate_11
  · exact early_rate_12
  · exact early_rate_13
  · exact early_rate_14
  · exact early_rate_15
  · exact early_rate_16
  · exact early_rate_17
  · exact early_rate_18
  · exact early_rate_19
  · exact early_rate_20

private theorem early_root_0 : 1 ≤ selectedC 0 * (selectedC 0 - 1) ^ (selectedCutoff 0 - 1) := by
  norm_num [selectedC, selectedCutoff]
private theorem early_root_1 : 1 ≤ selectedC 1 * (selectedC 1 - 1) ^ (selectedCutoff 1 - 1) := by
  change 1 ≤ ((13898806131 / 8589934592) : ℝ) * ((13898806131 / 8589934592) - 1) ^ (2 - 1)
  exact rational_root_bound 13898806131 8589934592 2 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_2 : 1 ≤ selectedC 2 * (selectedC 2 - 1) ^ (selectedCutoff 2 - 1) := by
  change 1 ≤ ((1929508399363 / 1099511627776) : ℝ) * ((1929508399363 / 1099511627776) - 1) ^ (3 - 1)
  exact rational_root_bound 1929508399363 1099511627776 3 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_3 : 1 ≤ selectedC 3 * (selectedC 3 - 1) ^ (selectedCutoff 3 - 1) := by
  change 1 ≤ ((1000100665705 / 549755813888) : ℝ) * ((1000100665705 / 549755813888) - 1) ^ (4 - 1)
  exact rational_root_bound 1000100665705 549755813888 4 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_4 : 1 ≤ selectedC 4 * (selectedC 4 - 1) ^ (selectedCutoff 4 - 1) := by
  change 1 ≤ ((1034239923535 / 549755813888) : ℝ) * ((1034239923535 / 549755813888) - 1) ^ (6 - 1)
  exact rational_root_bound 1034239923535 549755813888 6 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_5 : 1 ≤ selectedC 5 * (selectedC 5 - 1) ^ (selectedCutoff 5 - 1) := by
  change 1 ≤ ((1050909010111 / 549755813888) : ℝ) * ((1050909010111 / 549755813888) - 1) ^ (8 - 1)
  exact rational_root_bound 1050909010111 549755813888 8 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_6 : 1 ≤ selectedC 6 * (selectedC 6 - 1) ^ (selectedCutoff 6 - 1) := by
  change 1 ≤ ((66522828119 / 34359738368) : ℝ) * ((66522828119 / 34359738368) - 1) ^ (11 - 1)
  exact rational_root_bound 66522828119 34359738368 11 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_7 : 1 ≤ selectedC 7 * (selectedC 7 - 1) ^ (selectedCutoff 7 - 1) := by
  change 1 ≤ ((1073839426219 / 549755813888) : ℝ) * ((1073839426219 / 549755813888) - 1) ^ (15 - 1)
  exact rational_root_bound 1073839426219 549755813888 15 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_8 : 1 ≤ selectedC 8 * (selectedC 8 - 1) ^ (selectedCutoff 8 - 1) := by
  change 1 ≤ ((2160617876153 / 1099511627776) : ℝ) * ((2160617876153 / 1099511627776) - 1) ^ (20 - 1)
  exact rational_root_bound 2160617876153 1099511627776 20 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_9 : 1 ≤ selectedC 9 * (selectedC 9 - 1) ^ (selectedCutoff 9 - 1) := by
  change 1 ≤ ((135664580581 / 68719476736) : ℝ) * ((135664580581 / 68719476736) - 1) ^ (27 - 1)
  exact rational_root_bound 135664580581 68719476736 27 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_10 : 1 ≤ selectedC 10 * (selectedC 10 - 1) ^ (selectedCutoff 10 - 1) := by
  change 1 ≤ ((2177761773003 / 1099511627776) : ℝ) * ((2177761773003 / 1099511627776) - 1) ^ (36 - 1)
  exact rational_root_bound 2177761773003 1099511627776 36 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_11 : 1 ≤ selectedC 11 * (selectedC 11 - 1) ^ (selectedCutoff 11 - 1) := by
  change 1 ≤ ((1091547222419 / 549755813888) : ℝ) * ((1091547222419 / 549755813888) - 1) ^ (48 - 1)
  exact rational_root_bound 1091547222419 549755813888 48 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_12 : 1 ≤ selectedC 12 * (selectedC 12 - 1) ^ (selectedCutoff 12 - 1) := by
  change 1 ≤ ((1093543162257 / 549755813888) : ℝ) * ((1093543162257 / 549755813888) - 1) ^ (64 - 1)
  exact rational_root_bound 1093543162257 549755813888 64 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_13 : 1 ≤ selectedC 13 * (selectedC 13 - 1) ^ (selectedCutoff 13 - 1) := by
  change 1 ≤ ((2190145461225 / 1099511627776) : ℝ) * ((2190145461225 / 1099511627776) - 1) ^ (86 - 1)
  exact rational_root_bound 2190145461225 1099511627776 86 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_14 : 1 ≤ selectedC 14 * (selectedC 14 - 1) ^ (selectedCutoff 14 - 1) := by
  change 1 ≤ ((2192387218777 / 1099511627776) : ℝ) * ((2192387218777 / 1099511627776) - 1) ^ (115 - 1)
  exact rational_root_bound 2192387218777 1099511627776 115 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_15 : 1 ≤ selectedC 15 * (selectedC 15 - 1) ^ (selectedCutoff 15 - 1) := by
  change 1 ≤ ((2194069457291 / 1099511627776) : ℝ) * ((2194069457291 / 1099511627776) - 1) ^ (154 - 1)
  exact rational_root_bound 2194069457291 1099511627776 154 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_16 : 1 ≤ selectedC 16 * (selectedC 16 - 1) ^ (selectedCutoff 16 - 1) := by
  change 1 ≤ ((1097660432949 / 549755813888) : ℝ) * ((1097660432949 / 549755813888) - 1) ^ (206 - 1)
  exact rational_root_bound 1097660432949 549755813888 206 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_17 : 1 ≤ selectedC 17 * (selectedC 17 - 1) ^ (selectedCutoff 17 - 1) := by
  change 1 ≤ ((1098125174517 / 549755813888) : ℝ) * ((1098125174517 / 549755813888) - 1) ^ (275 - 1)
  exact rational_root_bound 1098125174517 549755813888 275 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_18 : 1 ≤ selectedC 18 * (selectedC 18 - 1) ^ (selectedCutoff 18 - 1) := by
  change 1 ≤ ((1098472877923 / 549755813888) : ℝ) * ((1098472877923 / 549755813888) - 1) ^ (367 - 1)
  exact rational_root_bound 1098472877923 549755813888 367 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_19 : 1 ≤ selectedC 19 * (selectedC 19 - 1) ^ (selectedCutoff 19 - 1) := by
  change 1 ≤ ((1098733707123 / 549755813888) : ℝ) * ((1098733707123 / 549755813888) - 1) ^ (490 - 1)
  exact rational_root_bound 1098733707123 549755813888 490 (by decide) (by decide) (by decide) (by decide)
private theorem early_root_20 : 1 ≤ selectedC 20 * (selectedC 20 - 1) ^ (selectedCutoff 20 - 1) := by
  change 1 ≤ ((2197857655703 / 1099511627776) : ℝ) * ((2197857655703 / 1099511627776) - 1) ^ (654 - 1)
  exact rational_root_bound 2197857655703 1099511627776 654 (by decide) (by decide) (by decide) (by decide)

theorem selected_early_root (i : Fin 21) :
    1 ≤ selectedC i * (selectedC i - 1) ^ (selectedCutoff i - 1) := by
  fin_cases i
  · exact early_root_0
  · exact early_root_1
  · exact early_root_2
  · exact early_root_3
  · exact early_root_4
  · exact early_root_5
  · exact early_root_6
  · exact early_root_7
  · exact early_root_8
  · exact early_root_9
  · exact early_root_10
  · exact early_root_11
  · exact early_root_12
  · exact early_root_13
  · exact early_root_14
  · exact early_root_15
  · exact early_root_16
  · exact early_root_17
  · exact early_root_18
  · exact early_root_19
  · exact early_root_20

theorem selected_residual_root : 1 ≤ selectedResidualC * (selectedResidualC - 1) ^ 654 := by
  exact rational_root_bound 1098929717831 549755813888 655 (by decide) (by decide) (by decide) (by decide)

theorem selected_early_basic (i : Fin 21) :
    1 ≤ selectedCutoff i ∧ 1 < selectedC i ∧ selectedC i < 2 ∧
      1 ≤ selectedC i * (selectedC i - 1) ^ (selectedCutoff i - 1) ∧
      0 < selectedZ i ∧ selectedZ i ≤ 1 ∧
      0 ≤ selectedAlpha i ∧ selectedAlpha i ≤ 1 := by
  refine ⟨?_, ?_, ?_, selected_early_root i, ?_, ?_, ?_, ?_⟩
  all_goals fin_cases i <;> norm_num [selectedCutoff, selectedC, selectedAlpha, selectedZ]

theorem selected_residual_basic :
    1 < selectedResidualC ∧ selectedResidualC < 2 ∧
      1 ≤ selectedResidualC * (selectedResidualC - 1) ^ 654 ∧
      0 < selectedResidualZ ∧ selectedResidualZ ≤ 1 ∧ 0 < selectedResidualAlpha := by
  refine ⟨?_, ?_, selected_residual_root, ?_, ?_, ?_⟩ <;>
    norm_num [selectedResidualC, selectedResidualZ, selectedResidualAlpha]

def selectedTime (j : ℕ) : ℕ := ∑ i : Fin 21, if i.val < j then selectedWeight i else 0

theorem selectedTime_mono : Monotone selectedTime := by
  intro a b hab
  apply sum_le_sum
  intro i _
  split_ifs <;> omega

theorem selectedTime_zero : selectedTime 0 = 0 := by simp [selectedTime]

theorem selectedTime_last : selectedTime 21 = 655 := by decide

theorem selectedTime_step (i : Fin 21) :
    selectedCutoff i + 1 = selectedTime (i.val + 1) := by
  fin_cases i <;> decide

theorem selected_schedule_weight (i : Fin 21) :
    scheduleWeights selectedTime 21 i = selectedWeight i := by
  fin_cases i <;> decide

theorem selectedCutoff_strict : StrictMono selectedCutoff := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [selectedCutoff]

theorem selectedCutoff_cap (i : Fin 21) : selectedCutoff i < 16777216 := by
  fin_cases i <;> decide

theorem selected_mass : (∑ i : Fin 21, (selectedWeight i : ℝ) * selectedAlpha i) = selectedL := by
  norm_num [selectedWeight, selectedAlpha, selectedL, Fin.sum_univ_succ]

end
end Permanent
