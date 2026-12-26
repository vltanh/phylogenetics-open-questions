module

public import MissingGG.LogBounds

@[expose] public section
namespace MissingGG

-- Generated from exact rational series/remainder arithmetic.
-- These proofs do not call floating-point computation or native_decide.

theorem witness_log_0 : (-1718089/500000 : ℝ) ≤ Real.log (103/3200 : ℝ) ∧
    Real.log (103/3200 : ℝ) ≤ (-3436177/1000000 : ℝ) := by
  have hb := log_reduction_bounds (103/100 : ℝ) (by norm_num) 5 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_1 : (-804719/250000 : ℝ) ≤ Real.log (1/25 : ℝ) ∧
    Real.log (1/25 : ℝ) ≤ (-25751/8000 : ℝ) := by
  have hb := log_reduction_bounds (32/25 : ℝ) (by norm_num) 5 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_2 : (-34783/12500 : ℝ) ≤ Real.log (99/1600 : ℝ) ∧
    Real.log (99/1600 : ℝ) ≤ (-1391319/500000 : ℝ) := by
  have hb := log_reduction_bounds (99/50 : ℝ) (by norm_num) 5 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_3 : (-2733369/1000000 : ℝ) ≤ Real.log (13/200 : ℝ) ∧
    Real.log (13/200 : ℝ) ≤ (-2733367/1000000 : ℝ) := by
  have hb := log_reduction_bounds (26/25 : ℝ) (by norm_num) 4 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_4 : (-2708051/1000000 : ℝ) ≤ Real.log (1/15 : ℝ) ∧
    Real.log (1/15 : ℝ) ≤ (-54161/20000 : ℝ) := by
  have hb := log_reduction_bounds (16/15 : ℝ) (by norm_num) 4 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_5 : (-231411/100000 : ℝ) ≤ Real.log (949/9600 : ℝ) ∧
    Real.log (949/9600 : ℝ) ≤ (-2314109/1000000 : ℝ) := by
  have hb := log_reduction_bounds (949/600 : ℝ) (by norm_num) 4 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_6 : (-2238047/1000000 : ℝ) ≤ Real.log (8/75 : ℝ) ∧
    Real.log (8/75 : ℝ) ≤ (-1119023/500000 : ℝ) := by
  have hb := log_reduction_bounds (128/75 : ℝ) (by norm_num) 4 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_7 : (-265033/125000 : ℝ) ≤ Real.log (3/25 : ℝ) ∧
    Real.log (3/25 : ℝ) ≤ (-2120263/1000000 : ℝ) := by
  have hb := log_reduction_bounds (48/25 : ℝ) (by norm_num) 4 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_8 : (-2051503/1000000 : ℝ) ≤ Real.log (617/4800 : ℝ) ∧
    Real.log (617/4800 : ℝ) ≤ (-1025751/500000 : ℝ) := by
  have hb := log_reduction_bounds (617/600 : ℝ) (by norm_num) 3 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_9 : (-1013741/500000 : ℝ) ≤ Real.log (79/600 : ℝ) ∧
    Real.log (79/600 : ℝ) ≤ (-2027481/1000000 : ℝ) := by
  have hb := log_reduction_bounds (79/75 : ℝ) (by norm_num) 3 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_10 : (-916291/500000 : ℝ) ≤ Real.log (4/25 : ℝ) ∧
    Real.log (4/25 : ℝ) ≤ (-1832581/1000000 : ℝ) := by
  have hb := log_reduction_bounds (32/25 : ℝ) (by norm_num) 3 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_11 : (-91337/50000 : ℝ) ≤ Real.log (103/640 : ℝ) ∧
    Real.log (103/640 : ℝ) ≤ (-1826739/1000000 : ℝ) := by
  have hb := log_reduction_bounds (103/80 : ℝ) (by norm_num) 3 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_12 : (-1684027/1000000 : ℝ) ≤ Real.log (297/1600 : ℝ) ∧
    Real.log (297/1600 : ℝ) ≤ (-842013/500000 : ℝ) := by
  have hb := log_reduction_bounds (297/200 : ℝ) (by norm_num) 3 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_13 : (-1678431/1000000 : ℝ) ≤ Real.log (14/75 : ℝ) ∧
    Real.log (14/75 : ℝ) ≤ (-167843/100000 : ℝ) := by
  have hb := log_reduction_bounds (112/75 : ℝ) (by norm_num) 3 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_14 : (-59371/40000 : ℝ) ≤ Real.log (17/75 : ℝ) ∧
    Real.log (17/75 : ℝ) ≤ (-742137/500000 : ℝ) := by
  have hb := log_reduction_bounds (136/75 : ℝ) (by norm_num) 3 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_15 : (-370037/250000 : ℝ) ≤ Real.log (437/1920 : ℝ) ∧
    Real.log (437/1920 : ℝ) ≤ (-1480147/1000000 : ℝ) := by
  have hb := log_reduction_bounds (437/240 : ℝ) (by norm_num) 3 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_16 : (-279269/200000 : ℝ) ≤ Real.log (99/400 : ℝ) ∧
    Real.log (99/400 : ℝ) ≤ (-174543/125000 : ℝ) := by
  have hb := log_reduction_bounds (99/50 : ℝ) (by norm_num) 3 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_17 : (-137717/100000 : ℝ) ≤ Real.log (1211/4800 : ℝ) ∧
    Real.log (1211/4800 : ℝ) ≤ (-1377169/1000000 : ℝ) := by
  have hb := log_reduction_bounds (1211/1200 : ℝ) (by norm_num) 2 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_18 : (-21199/15625 : ℝ) ≤ Real.log (103/400 : ℝ) ∧
    Real.log (103/400 : ℝ) ≤ (-271347/200000 : ℝ) := by
  have hb := log_reduction_bounds (103/100 : ℝ) (by norm_num) 2 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_19 : (-144729/125000 : ℝ) ≤ Real.log (377/1200 : ℝ) ∧
    Real.log (377/1200 : ℝ) ≤ (-1157831/1000000 : ℝ) := by
  have hb := log_reduction_bounds (377/300 : ℝ) (by norm_num) 2 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_20 : (-563249/500000 : ℝ) ≤ Real.log (389/1200 : ℝ) ∧
    Real.log (389/1200 : ℝ) ≤ (-1126497/1000000 : ℝ) := by
  have hb := log_reduction_bounds (389/300 : ℝ) (by norm_num) 2 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_21 : (-1123931/1000000 : ℝ) ≤ Real.log (13/40 : ℝ) ∧
    Real.log (13/40 : ℝ) ≤ (-112393/100000 : ℝ) := by
  have hb := log_reduction_bounds (13/10 : ℝ) (by norm_num) 2 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_22 : (-187469/200000 : ℝ) ≤ Real.log (47/120 : ℝ) ∧
    Real.log (47/120 : ℝ) ≤ (-14646/15625 : ℝ) := by
  have hb := log_reduction_bounds (47/30 : ℝ) (by norm_num) 2 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_23 : (-653927/1000000 : ℝ) ≤ Real.log (13/25 : ℝ) ∧
    Real.log (13/25 : ℝ) ≤ (-326963/500000 : ℝ) := by
  have hb := log_reduction_bounds (26/25 : ℝ) (by norm_num) 1 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_24 : (-533299/1000000 : ℝ) ≤ Real.log (44/75 : ℝ) ∧
    Real.log (44/75 : ℝ) ≤ (-266649/500000 : ℝ) := by
  have hb := log_reduction_bounds (88/75 : ℝ) (by norm_num) 1 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem witness_log_25 : (32269/500000 : ℝ) ≤ Real.log (16/15 : ℝ) ∧
    Real.log (16/15 : ℝ) ≤ (64539/1000000 : ℝ) := by
  have hb := log_reduction_bounds (16/15 : ℝ) (by norm_num) 0 8
  norm_num [logApprox, logError, Finset.sum_range_succ] at hb
  constructor <;> linarith

theorem raw_ranking_reversal :
    jcFullScore (13/25) 2 0 + (1/10 : ℝ) <
      jcFullScore (103/400) 2 0 ∧
    jcFractionalScore (103/400) 2 0 + (1/5 : ℝ) <
      jcFractionalScore (13/25) 2 0 := by
  have h0 := witness_log_0
  have h1 := witness_log_1
  have h2 := witness_log_2
  have h3 := witness_log_3
  have h4 := witness_log_4
  have h5 := witness_log_5
  have h6 := witness_log_6
  have h7 := witness_log_7
  have h8 := witness_log_8
  have h9 := witness_log_9
  have h10 := witness_log_10
  have h11 := witness_log_11
  have h12 := witness_log_12
  have h13 := witness_log_13
  have h14 := witness_log_14
  have h15 := witness_log_15
  have h16 := witness_log_16
  have h17 := witness_log_17
  have h18 := witness_log_18
  have h19 := witness_log_19
  have h20 := witness_log_20
  have h21 := witness_log_21
  have h22 := witness_log_22
  have h23 := witness_log_23
  have h24 := witness_log_24
  have h25 := witness_log_25
  constructor <;>
    norm_num [jcFullScore, jcFractionalScore, oneHotEntropy,
      jcActionEntropy, jcCompletionEntropy, h] <;> linarith

theorem phycas_ranking_reversal :
    jcFullScore (13/25) 1 (1/15 : ℝ) + (3/50 : ℝ) <
      jcFullScore (103/400) 1 (1/15 : ℝ) ∧
    jcFractionalScore (103/400) 1 (1/15 : ℝ) + (3/50 : ℝ) <
      jcFractionalScore (13/25) 1 (1/15 : ℝ) := by
  have h0 := witness_log_0
  have h1 := witness_log_1
  have h2 := witness_log_2
  have h3 := witness_log_3
  have h4 := witness_log_4
  have h5 := witness_log_5
  have h6 := witness_log_6
  have h7 := witness_log_7
  have h8 := witness_log_8
  have h9 := witness_log_9
  have h10 := witness_log_10
  have h11 := witness_log_11
  have h12 := witness_log_12
  have h13 := witness_log_13
  have h14 := witness_log_14
  have h15 := witness_log_15
  have h16 := witness_log_16
  have h17 := witness_log_17
  have h18 := witness_log_18
  have h19 := witness_log_19
  have h20 := witness_log_20
  have h21 := witness_log_21
  have h22 := witness_log_22
  have h23 := witness_log_23
  have h24 := witness_log_24
  have h25 := witness_log_25
  constructor <;>
    norm_num [jcFullScore, jcFractionalScore, oneHotEntropy,
      jcActionEntropy, jcCompletionEntropy, h] <;> linarith

end MissingGG
