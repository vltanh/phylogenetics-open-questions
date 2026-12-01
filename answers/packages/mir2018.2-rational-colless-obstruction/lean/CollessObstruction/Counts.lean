import CollessObstruction.Blocks

namespace CollessObstruction

/-! Exact arithmetic certificate. Every cell depends only on three earlier cells.
No enumeration, native evaluator, external oracle, or imported numerical assertion is used. -/

theorem count_0_0 : codeCount 0 0 = 1 := by rw [codeCount]

theorem count_0_1 : codeCount 0 1 = 1 := by rw [codeCount]

theorem count_0_2 : codeCount 0 2 = 1 := by rw [codeCount]

theorem count_0_3 : codeCount 0 3 = 1 := by rw [codeCount]

theorem count_0_4 : codeCount 0 4 = 1 := by rw [codeCount]

theorem count_0_5 : codeCount 0 5 = 1 := by rw [codeCount]

theorem count_0_6 : codeCount 0 6 = 1 := by rw [codeCount]

theorem count_0_7 : codeCount 0 7 = 1 := by rw [codeCount]

theorem count_0_8 : codeCount 0 8 = 1 := by rw [codeCount]

theorem count_1_0 : codeCount 1 0 = 1 := by rw [codeCount]

theorem count_1_1 : codeCount 1 1 = 2 := by
  rw [codeCount]
  norm_num only [count_0_1, count_1_0]

theorem count_1_2 : codeCount 1 2 = 3 := by
  rw [codeCount]
  norm_num only [count_0_2, count_1_1]

theorem count_1_3 : codeCount 1 3 = 4 := by
  rw [codeCount]
  norm_num only [count_0_3, count_1_2]

theorem count_1_4 : codeCount 1 4 = 5 := by
  rw [codeCount]
  norm_num only [count_0_4, count_1_3]

theorem count_1_5 : codeCount 1 5 = 6 := by
  rw [codeCount]
  norm_num only [count_0_5, count_1_4]

theorem count_1_6 : codeCount 1 6 = 7 := by
  rw [codeCount]
  norm_num only [count_0_6, count_1_5]

theorem count_1_7 : codeCount 1 7 = 8 := by
  rw [codeCount]
  norm_num only [count_0_7, count_1_6]

theorem count_1_8 : codeCount 1 8 = 9 := by
  rw [codeCount]
  norm_num only [count_0_8, count_1_7]

theorem count_2_0 : codeCount 2 0 = 2 := by
  rw [codeCount]
  norm_num only [count_1_0, count_0_0]

theorem count_2_1 : codeCount 2 1 = 5 := by
  rw [codeCount]
  norm_num only [count_1_1, count_2_0, count_0_1]

theorem count_2_2 : codeCount 2 2 = 9 := by
  rw [codeCount]
  norm_num only [count_1_2, count_2_1, count_0_2]

theorem count_2_3 : codeCount 2 3 = 14 := by
  rw [codeCount]
  norm_num only [count_1_3, count_2_2, count_0_3]

theorem count_2_4 : codeCount 2 4 = 20 := by
  rw [codeCount]
  norm_num only [count_1_4, count_2_3, count_0_4]

theorem count_2_5 : codeCount 2 5 = 27 := by
  rw [codeCount]
  norm_num only [count_1_5, count_2_4, count_0_5]

theorem count_2_6 : codeCount 2 6 = 35 := by
  rw [codeCount]
  norm_num only [count_1_6, count_2_5, count_0_6]

theorem count_2_7 : codeCount 2 7 = 44 := by
  rw [codeCount]
  norm_num only [count_1_7, count_2_6, count_0_7]

theorem count_2_8 : codeCount 2 8 = 54 := by
  rw [codeCount]
  norm_num only [count_1_8, count_2_7, count_0_8]

theorem count_3_0 : codeCount 3 0 = 3 := by
  rw [codeCount]
  norm_num only [count_2_0, count_1_0]

theorem count_3_1 : codeCount 3 1 = 10 := by
  rw [codeCount]
  norm_num only [count_2_1, count_3_0, count_1_1]

theorem count_3_2 : codeCount 3 2 = 22 := by
  rw [codeCount]
  norm_num only [count_2_2, count_3_1, count_1_2]

theorem count_3_3 : codeCount 3 3 = 40 := by
  rw [codeCount]
  norm_num only [count_2_3, count_3_2, count_1_3]

theorem count_3_4 : codeCount 3 4 = 65 := by
  rw [codeCount]
  norm_num only [count_2_4, count_3_3, count_1_4]

theorem count_3_5 : codeCount 3 5 = 98 := by
  rw [codeCount]
  norm_num only [count_2_5, count_3_4, count_1_5]

theorem count_3_6 : codeCount 3 6 = 140 := by
  rw [codeCount]
  norm_num only [count_2_6, count_3_5, count_1_6]

theorem count_3_7 : codeCount 3 7 = 192 := by
  rw [codeCount]
  norm_num only [count_2_7, count_3_6, count_1_7]

theorem count_3_8 : codeCount 3 8 = 255 := by
  rw [codeCount]
  norm_num only [count_2_8, count_3_7, count_1_8]

theorem count_4_0 : codeCount 4 0 = 5 := by
  rw [codeCount]
  norm_num only [count_3_0, count_2_0]

theorem count_4_1 : codeCount 4 1 = 20 := by
  rw [codeCount]
  norm_num only [count_3_1, count_4_0, count_2_1]

theorem count_4_2 : codeCount 4 2 = 51 := by
  rw [codeCount]
  norm_num only [count_3_2, count_4_1, count_2_2]

theorem count_4_3 : codeCount 4 3 = 105 := by
  rw [codeCount]
  norm_num only [count_3_3, count_4_2, count_2_3]

theorem count_4_4 : codeCount 4 4 = 190 := by
  rw [codeCount]
  norm_num only [count_3_4, count_4_3, count_2_4]

theorem count_4_5 : codeCount 4 5 = 315 := by
  rw [codeCount]
  norm_num only [count_3_5, count_4_4, count_2_5]

theorem count_4_6 : codeCount 4 6 = 490 := by
  rw [codeCount]
  norm_num only [count_3_6, count_4_5, count_2_6]

theorem count_4_7 : codeCount 4 7 = 726 := by
  rw [codeCount]
  norm_num only [count_3_7, count_4_6, count_2_7]

theorem count_4_8 : codeCount 4 8 = 1035 := by
  rw [codeCount]
  norm_num only [count_3_8, count_4_7, count_2_8]

theorem count_5_0 : codeCount 5 0 = 8 := by
  rw [codeCount]
  norm_num only [count_4_0, count_3_0]

theorem count_5_1 : codeCount 5 1 = 38 := by
  rw [codeCount]
  norm_num only [count_4_1, count_5_0, count_3_1]

theorem count_5_2 : codeCount 5 2 = 111 := by
  rw [codeCount]
  norm_num only [count_4_2, count_5_1, count_3_2]

theorem count_5_3 : codeCount 5 3 = 256 := by
  rw [codeCount]
  norm_num only [count_4_3, count_5_2, count_3_3]

theorem count_5_4 : codeCount 5 4 = 511 := by
  rw [codeCount]
  norm_num only [count_4_4, count_5_3, count_3_4]

theorem count_5_5 : codeCount 5 5 = 924 := by
  rw [codeCount]
  norm_num only [count_4_5, count_5_4, count_3_5]

theorem count_5_6 : codeCount 5 6 = 1554 := by
  rw [codeCount]
  norm_num only [count_4_6, count_5_5, count_3_6]

theorem count_5_7 : codeCount 5 7 = 2472 := by
  rw [codeCount]
  norm_num only [count_4_7, count_5_6, count_3_7]

theorem count_5_8 : codeCount 5 8 = 3762 := by
  rw [codeCount]
  norm_num only [count_4_8, count_5_7, count_3_8]

theorem count_6_0 : codeCount 6 0 = 13 := by
  rw [codeCount]
  norm_num only [count_5_0, count_4_0]

theorem count_6_1 : codeCount 6 1 = 71 := by
  rw [codeCount]
  norm_num only [count_5_1, count_6_0, count_4_1]

theorem count_6_2 : codeCount 6 2 = 233 := by
  rw [codeCount]
  norm_num only [count_5_2, count_6_1, count_4_2]

theorem count_6_3 : codeCount 6 3 = 594 := by
  rw [codeCount]
  norm_num only [count_5_3, count_6_2, count_4_3]

theorem count_6_4 : codeCount 6 4 = 1295 := by
  rw [codeCount]
  norm_num only [count_5_4, count_6_3, count_4_4]

theorem count_6_5 : codeCount 6 5 = 2534 := by
  rw [codeCount]
  norm_num only [count_5_5, count_6_4, count_4_5]

theorem count_6_6 : codeCount 6 6 = 4578 := by
  rw [codeCount]
  norm_num only [count_5_6, count_6_5, count_4_6]

theorem count_6_7 : codeCount 6 7 = 7776 := by
  rw [codeCount]
  norm_num only [count_5_7, count_6_6, count_4_7]

theorem count_6_8 : codeCount 6 8 = 12573 := by
  rw [codeCount]
  norm_num only [count_5_8, count_6_7, count_4_8]

theorem count_7_0 : codeCount 7 0 = 21 := by
  rw [codeCount]
  norm_num only [count_6_0, count_5_0]

theorem count_7_1 : codeCount 7 1 = 130 := by
  rw [codeCount]
  norm_num only [count_6_1, count_7_0, count_5_1]

theorem count_7_2 : codeCount 7 2 = 474 := by
  rw [codeCount]
  norm_num only [count_6_2, count_7_1, count_5_2]

theorem count_7_3 : codeCount 7 3 = 1324 := by
  rw [codeCount]
  norm_num only [count_6_3, count_7_2, count_5_3]

theorem count_7_4 : codeCount 7 4 = 3130 := by
  rw [codeCount]
  norm_num only [count_6_4, count_7_3, count_5_4]

theorem count_7_5 : codeCount 7 5 = 6588 := by
  rw [codeCount]
  norm_num only [count_6_5, count_7_4, count_5_5]

theorem count_7_6 : codeCount 7 6 = 12720 := by
  rw [codeCount]
  norm_num only [count_6_6, count_7_5, count_5_6]

theorem count_7_7 : codeCount 7 7 = 22968 := by
  rw [codeCount]
  norm_num only [count_6_7, count_7_6, count_5_7]

theorem count_7_8 : codeCount 7 8 = 39303 := by
  rw [codeCount]
  norm_num only [count_6_8, count_7_7, count_5_8]

theorem count_8_0 : codeCount 8 0 = 34 := by
  rw [codeCount]
  norm_num only [count_7_0, count_6_0]

theorem count_8_1 : codeCount 8 1 = 235 := by
  rw [codeCount]
  norm_num only [count_7_1, count_8_0, count_6_1]

theorem count_8_2 : codeCount 8 2 = 942 := by
  rw [codeCount]
  norm_num only [count_7_2, count_8_1, count_6_2]

theorem count_8_3 : codeCount 8 3 = 2860 := by
  rw [codeCount]
  norm_num only [count_7_3, count_8_2, count_6_3]

theorem count_8_4 : codeCount 8 4 = 7285 := by
  rw [codeCount]
  norm_num only [count_7_4, count_8_3, count_6_4]

theorem count_8_5 : codeCount 8 5 = 16407 := by
  rw [codeCount]
  norm_num only [count_7_5, count_8_4, count_6_5]

theorem count_8_6 : codeCount 8 6 = 33705 := by
  rw [codeCount]
  norm_num only [count_7_6, count_8_5, count_6_6]

theorem count_8_7 : codeCount 8 7 = 64449 := by
  rw [codeCount]
  norm_num only [count_7_7, count_8_6, count_6_7]

theorem count_8_8 : codeCount 8 8 = 116325 := by
  rw [codeCount]
  norm_num only [count_7_8, count_8_7, count_6_8]

theorem count_9_0 : codeCount 9 0 = 55 := by
  rw [codeCount]
  norm_num only [count_8_0, count_7_0]

theorem count_9_1 : codeCount 9 1 = 420 := by
  rw [codeCount]
  norm_num only [count_8_1, count_9_0, count_7_1]

theorem count_9_2 : codeCount 9 2 = 1836 := by
  rw [codeCount]
  norm_num only [count_8_2, count_9_1, count_7_2]

theorem count_9_3 : codeCount 9 3 = 6020 := by
  rw [codeCount]
  norm_num only [count_8_3, count_9_2, count_7_3]

theorem count_9_4 : codeCount 9 4 = 16435 := by
  rw [codeCount]
  norm_num only [count_8_4, count_9_3, count_7_4]

theorem count_9_5 : codeCount 9 5 = 39430 := by
  rw [codeCount]
  norm_num only [count_8_5, count_9_4, count_7_5]

theorem count_9_6 : codeCount 9 6 = 85855 := by
  rw [codeCount]
  norm_num only [count_8_6, count_9_5, count_7_6]

theorem count_9_7 : codeCount 9 7 = 173272 := by
  rw [codeCount]
  norm_num only [count_8_7, count_9_6, count_7_7]

theorem count_9_8 : codeCount 9 8 = 328900 := by
  rw [codeCount]
  norm_num only [count_8_8, count_9_7, count_7_8]

theorem count_10_0 : codeCount 10 0 = 89 := by
  rw [codeCount]
  norm_num only [count_9_0, count_8_0]

theorem count_10_1 : codeCount 10 1 = 744 := by
  rw [codeCount]
  norm_num only [count_9_1, count_10_0, count_8_1]

theorem count_10_2 : codeCount 10 2 = 3522 := by
  rw [codeCount]
  norm_num only [count_9_2, count_10_1, count_8_2]

theorem count_10_3 : codeCount 10 3 = 12402 := by
  rw [codeCount]
  norm_num only [count_9_3, count_10_2, count_8_3]

theorem count_10_4 : codeCount 10 4 = 36122 := by
  rw [codeCount]
  norm_num only [count_9_4, count_10_3, count_8_4]

theorem count_10_5 : codeCount 10 5 = 91959 := by
  rw [codeCount]
  norm_num only [count_9_5, count_10_4, count_8_5]

theorem count_10_6 : codeCount 10 6 = 211519 := by
  rw [codeCount]
  norm_num only [count_9_6, count_10_5, count_8_6]

theorem count_10_7 : codeCount 10 7 = 449240 := by
  rw [codeCount]
  norm_num only [count_9_7, count_10_6, count_8_7]

theorem count_10_8 : codeCount 10 8 = 894465 := by
  rw [codeCount]
  norm_num only [count_9_8, count_10_7, count_8_8]

theorem count_11_0 : codeCount 11 0 = 144 := by
  rw [codeCount]
  norm_num only [count_10_0, count_9_0]

theorem count_11_1 : codeCount 11 1 = 1308 := by
  rw [codeCount]
  norm_num only [count_10_1, count_11_0, count_9_1]

theorem count_11_2 : codeCount 11 2 = 6666 := by
  rw [codeCount]
  norm_num only [count_10_2, count_11_1, count_9_2]

theorem count_11_3 : codeCount 11 3 = 25088 := by
  rw [codeCount]
  norm_num only [count_10_3, count_11_2, count_9_3]

theorem count_11_4 : codeCount 11 4 = 77645 := by
  rw [codeCount]
  norm_num only [count_10_4, count_11_3, count_9_4]

theorem count_11_5 : codeCount 11 5 = 209034 := by
  rw [codeCount]
  norm_num only [count_10_5, count_11_4, count_9_5]

theorem count_11_6 : codeCount 11 6 = 506408 := by
  rw [codeCount]
  norm_num only [count_10_6, count_11_5, count_9_6]

theorem count_11_7 : codeCount 11 7 = 1128920 := by
  rw [codeCount]
  norm_num only [count_10_7, count_11_6, count_9_7]

theorem count_11_8 : codeCount 11 8 = 2352285 := by
  rw [codeCount]
  norm_num only [count_10_8, count_11_7, count_9_8]

theorem count_12_0 : codeCount 12 0 = 233 := by
  rw [codeCount]
  norm_num only [count_11_0, count_10_0]

theorem count_12_1 : codeCount 12 1 = 2285 := by
  rw [codeCount]
  norm_num only [count_11_1, count_12_0, count_10_1]

theorem count_12_2 : codeCount 12 2 = 12473 := by
  rw [codeCount]
  norm_num only [count_11_2, count_12_1, count_10_2]

theorem count_12_3 : codeCount 12 3 = 49963 := by
  rw [codeCount]
  norm_num only [count_11_3, count_12_2, count_10_3]

theorem count_12_4 : codeCount 12 4 = 163730 := by
  rw [codeCount]
  norm_num only [count_11_4, count_12_3, count_10_4]

theorem count_12_5 : codeCount 12 5 = 464723 := by
  rw [codeCount]
  norm_num only [count_11_5, count_12_4, count_10_5]

theorem count_12_6 : codeCount 12 6 = 1182650 := by
  rw [codeCount]
  norm_num only [count_11_6, count_12_5, count_10_6]

theorem count_12_7 : codeCount 12 7 = 2760810 := by
  rw [codeCount]
  norm_num only [count_11_7, count_12_6, count_10_7]

theorem count_12_8 : codeCount 12 8 = 6007560 := by
  rw [codeCount]
  norm_num only [count_11_8, count_12_7, count_10_8]

theorem count_13_0 : codeCount 13 0 = 377 := by
  rw [codeCount]
  norm_num only [count_12_0, count_11_0]

theorem count_13_1 : codeCount 13 1 = 3970 := by
  rw [codeCount]
  norm_num only [count_12_1, count_13_0, count_11_1]

theorem count_13_2 : codeCount 13 2 = 23109 := by
  rw [codeCount]
  norm_num only [count_12_2, count_13_1, count_11_2]

theorem count_13_3 : codeCount 13 3 = 98160 := by
  rw [codeCount]
  norm_num only [count_12_3, count_13_2, count_11_3]

theorem count_13_4 : codeCount 13 4 = 339535 := by
  rw [codeCount]
  norm_num only [count_12_4, count_13_3, count_11_4]

theorem count_13_5 : codeCount 13 5 = 1013292 := by
  rw [codeCount]
  norm_num only [count_12_5, count_13_4, count_11_5]

theorem count_13_6 : codeCount 13 6 = 2702350 := by
  rw [codeCount]
  norm_num only [count_12_6, count_13_5, count_11_6]

theorem count_13_7 : codeCount 13 7 = 6592080 := by
  rw [codeCount]
  norm_num only [count_12_7, count_13_6, count_11_7]

theorem count_13_8 : codeCount 13 8 = 14951925 := by
  rw [codeCount]
  norm_num only [count_12_8, count_13_7, count_11_8]

theorem count_14_0 : codeCount 14 0 = 610 := by
  rw [codeCount]
  norm_num only [count_13_0, count_12_0]

theorem count_14_1 : codeCount 14 1 = 6865 := by
  rw [codeCount]
  norm_num only [count_13_1, count_14_0, count_12_1]

theorem count_14_2 : codeCount 14 2 = 42447 := by
  rw [codeCount]
  norm_num only [count_13_2, count_14_1, count_12_2]

theorem count_14_3 : codeCount 14 3 = 190570 := by
  rw [codeCount]
  norm_num only [count_13_3, count_14_2, count_12_3]

theorem count_14_4 : codeCount 14 4 = 693835 := by
  rw [codeCount]
  norm_num only [count_13_4, count_14_3, count_12_4]

theorem count_14_5 : codeCount 14 5 = 2171850 := by
  rw [codeCount]
  norm_num only [count_13_5, count_14_4, count_12_5]

theorem count_14_6 : codeCount 14 6 = 6056850 := by
  rw [codeCount]
  norm_num only [count_13_6, count_14_5, count_12_6]

theorem count_14_7 : codeCount 14 7 = 15409740 := by
  rw [codeCount]
  norm_num only [count_13_7, count_14_6, count_12_7]

theorem count_14_8 : codeCount 14 8 = 36369225 := by
  rw [codeCount]
  norm_num only [count_13_8, count_14_7, count_12_8]

theorem count_15_0 : codeCount 15 0 = 987 := by
  rw [codeCount]
  norm_num only [count_14_0, count_13_0]

theorem count_15_1 : codeCount 15 1 = 11822 := by
  rw [codeCount]
  norm_num only [count_14_1, count_15_0, count_13_1]

theorem count_15_2 : codeCount 15 2 = 77378 := by
  rw [codeCount]
  norm_num only [count_14_2, count_15_1, count_13_2]

theorem count_15_3 : codeCount 15 3 = 366108 := by
  rw [codeCount]
  norm_num only [count_14_3, count_15_2, count_13_3]

theorem count_15_4 : codeCount 15 4 = 1399478 := by
  rw [codeCount]
  norm_num only [count_14_4, count_15_3, count_13_4]

theorem count_15_5 : codeCount 15 5 = 4584620 := by
  rw [codeCount]
  norm_num only [count_14_5, count_15_4, count_13_5]

theorem count_15_6 : codeCount 15 6 = 13343820 := by
  rw [codeCount]
  norm_num only [count_14_6, count_15_5, count_13_6]

theorem count_15_7 : codeCount 15 7 = 35345640 := by
  rw [codeCount]
  norm_num only [count_14_7, count_15_6, count_13_7]

theorem count_15_8 : codeCount 15 8 = 86666790 := by
  rw [codeCount]
  norm_num only [count_14_8, count_15_7, count_13_8]

theorem count_16_0 : codeCount 16 0 = 1597 := by
  rw [codeCount]
  norm_num only [count_15_0, count_14_0]

theorem count_16_1 : codeCount 16 1 = 20284 := by
  rw [codeCount]
  norm_num only [count_15_1, count_16_0, count_14_1]

theorem count_16_2 : codeCount 16 2 = 140109 := by
  rw [codeCount]
  norm_num only [count_15_2, count_16_1, count_14_2]

theorem count_16_3 : codeCount 16 3 = 696787 := by
  rw [codeCount]
  norm_num only [count_15_3, count_16_2, count_14_3]

theorem count_16_4 : codeCount 16 4 = 2790100 := by
  rw [codeCount]
  norm_num only [count_15_4, count_16_3, count_14_4]

theorem count_16_5 : codeCount 16 5 = 9546570 := by
  rw [codeCount]
  norm_num only [count_15_5, count_16_4, count_14_5]

theorem count_16_6 : codeCount 16 6 = 28947240 := by
  rw [codeCount]
  norm_num only [count_15_6, count_16_5, count_14_6]

theorem count_16_7 : codeCount 16 7 = 79702620 := by
  rw [codeCount]
  norm_num only [count_15_7, count_16_6, count_14_7]

theorem count_16_8 : codeCount 16 8 = 202738635 := by
  rw [codeCount]
  norm_num only [count_15_8, count_16_7, count_14_8]

theorem count_17_0 : codeCount 17 0 = 2584 := by
  rw [codeCount]
  norm_num only [count_16_0, count_15_0]

theorem count_17_1 : codeCount 17 1 = 34690 := by
  rw [codeCount]
  norm_num only [count_16_1, count_17_0, count_15_1]

theorem count_17_2 : codeCount 17 2 = 252177 := by
  rw [codeCount]
  norm_num only [count_16_2, count_17_1, count_15_2]

theorem count_17_3 : codeCount 17 3 = 1315072 := by
  rw [codeCount]
  norm_num only [count_16_3, count_17_2, count_15_3]

theorem count_17_4 : codeCount 17 4 = 5504650 := by
  rw [codeCount]
  norm_num only [count_16_4, count_17_3, count_15_4]

theorem count_17_5 : codeCount 17 5 = 19635840 := by
  rw [codeCount]
  norm_num only [count_16_5, count_17_4, count_15_5]

theorem count_17_6 : codeCount 17 6 = 61926900 := by
  rw [codeCount]
  norm_num only [count_16_6, count_17_5, count_15_6]

theorem count_17_7 : codeCount 17 7 = 176975160 := by
  rw [codeCount]
  norm_num only [count_16_7, count_17_6, count_15_7]

theorem count_17_8 : codeCount 17 8 = 466380585 := by
  rw [codeCount]
  norm_num only [count_16_8, count_17_7, count_15_8]

theorem count_18_0 : codeCount 18 0 = 4181 := by
  rw [codeCount]
  norm_num only [count_17_0, count_16_0]

theorem count_18_1 : codeCount 18 1 = 59155 := by
  rw [codeCount]
  norm_num only [count_17_1, count_18_0, count_16_1]

theorem count_18_2 : codeCount 18 2 = 451441 := by
  rw [codeCount]
  norm_num only [count_17_2, count_18_1, count_16_2]

theorem count_18_3 : codeCount 18 3 = 2463300 := by
  rw [codeCount]
  norm_num only [count_17_3, count_18_2, count_16_3]

theorem count_18_4 : codeCount 18 4 = 10758050 := by
  rw [codeCount]
  norm_num only [count_17_4, count_18_3, count_16_4]

theorem count_18_5 : codeCount 18 5 = 39940460 := by
  rw [codeCount]
  norm_num only [count_17_5, count_18_4, count_16_5]

theorem count_18_6 : codeCount 18 6 = 130814600 := by
  rw [codeCount]
  norm_num only [count_17_6, count_18_5, count_16_6]

theorem count_18_7 : codeCount 18 7 = 387492380 := by
  rw [codeCount]
  norm_num only [count_17_7, count_18_6, count_16_7]

theorem count_18_8 : codeCount 18 8 = 1056611600 := by
  rw [codeCount]
  norm_num only [count_17_8, count_18_7, count_16_8]

theorem count_19_0 : codeCount 19 0 = 6765 := by
  rw [codeCount]
  norm_num only [count_18_0, count_17_0]

theorem count_19_1 : codeCount 19 1 = 100610 := by
  rw [codeCount]
  norm_num only [count_18_1, count_19_0, count_17_1]

theorem count_19_2 : codeCount 19 2 = 804228 := by
  rw [codeCount]
  norm_num only [count_18_2, count_19_1, count_17_2]

theorem count_19_3 : codeCount 19 3 = 4582600 := by
  rw [codeCount]
  norm_num only [count_18_3, count_19_2, count_17_3]

theorem count_19_4 : codeCount 19 4 = 20845300 := by
  rw [codeCount]
  norm_num only [count_18_4, count_19_3, count_17_4]

theorem count_19_5 : codeCount 19 5 = 80421600 := by
  rw [codeCount]
  norm_num only [count_18_5, count_19_4, count_17_5]

theorem count_19_6 : codeCount 19 6 = 273163100 := by
  rw [codeCount]
  norm_num only [count_18_6, count_19_5, count_17_6]

theorem count_19_7 : codeCount 19 7 = 837630640 := by
  rw [codeCount]
  norm_num only [count_18_7, count_19_6, count_17_7]

theorem count_19_8 : codeCount 19 8 = 2360622825 := by
  rw [codeCount]
  norm_num only [count_18_8, count_19_7, count_17_8]

theorem count_20_0 : codeCount 20 0 = 10946 := by
  rw [codeCount]
  norm_num only [count_19_0, count_18_0]

theorem count_20_1 : codeCount 20 1 = 170711 := by
  rw [codeCount]
  norm_num only [count_19_1, count_20_0, count_18_1]

theorem count_20_2 : codeCount 20 2 = 1426380 := by
  rw [codeCount]
  norm_num only [count_19_2, count_20_1, count_18_2]

theorem count_20_3 : codeCount 20 3 = 8472280 := by
  rw [codeCount]
  norm_num only [count_19_3, count_20_2, count_18_3]

theorem count_20_4 : codeCount 20 4 = 40075630 := by
  rw [codeCount]
  norm_num only [count_19_4, count_20_3, count_18_4]

theorem count_20_5 : codeCount 20 5 = 160437690 := by
  rw [codeCount]
  norm_num only [count_19_5, count_20_4, count_18_5]

theorem count_20_6 : codeCount 20 6 = 564415390 := by
  rw [codeCount]
  norm_num only [count_19_6, count_20_5, count_18_6]

theorem count_20_7 : codeCount 20 7 = 1789538410 := by
  rw [codeCount]
  norm_num only [count_19_7, count_20_6, count_18_7]

theorem count_20_8 : codeCount 20 8 = 5206772835 := by
  rw [codeCount]
  norm_num only [count_19_8, count_20_7, count_18_8]

theorem count_21_0 : codeCount 21 0 = 17711 := by
  rw [codeCount]
  norm_num only [count_20_0, count_19_0]

theorem count_21_1 : codeCount 21 1 = 289032 := by
  rw [codeCount]
  norm_num only [count_20_1, count_21_0, count_19_1]

theorem count_21_2 : codeCount 21 2 = 2519640 := by
  rw [codeCount]
  norm_num only [count_20_2, count_21_1, count_19_2]

theorem count_21_3 : codeCount 21 3 = 15574520 := by
  rw [codeCount]
  norm_num only [count_20_3, count_21_2, count_19_3]

theorem count_21_4 : codeCount 21 4 = 76495450 := by
  rw [codeCount]
  norm_num only [count_20_4, count_21_3, count_19_4]

theorem count_21_5 : codeCount 21 5 = 317354740 := by
  rw [codeCount]
  norm_num only [count_20_5, count_21_4, count_19_5]

theorem count_21_6 : codeCount 21 6 = 1154933230 := by
  rw [codeCount]
  norm_num only [count_20_6, count_21_5, count_19_6]

theorem count_21_7 : codeCount 21 7 = 3782102280 := by
  rw [codeCount]
  norm_num only [count_20_7, count_21_6, count_19_7]

theorem count_21_8 : codeCount 21 8 = 11349497940 := by
  rw [codeCount]
  norm_num only [count_20_8, count_21_7, count_19_8]

theorem count_22_0 : codeCount 22 0 = 28657 := by
  rw [codeCount]
  norm_num only [count_21_0, count_20_0]

theorem count_22_1 : codeCount 22 1 = 488400 := by
  rw [codeCount]
  norm_num only [count_21_1, count_22_0, count_20_1]

theorem count_22_2 : codeCount 22 2 = 4434420 := by
  rw [codeCount]
  norm_num only [count_21_2, count_22_1, count_20_2]

theorem count_22_3 : codeCount 22 3 = 28481220 := by
  rw [codeCount]
  norm_num only [count_21_3, count_22_2, count_20_3]

theorem count_22_4 : codeCount 22 4 = 145052300 := by
  rw [codeCount]
  norm_num only [count_21_4, count_22_3, count_20_4]

theorem count_22_5 : codeCount 22 5 = 622844730 := by
  rw [codeCount]
  norm_num only [count_21_5, count_22_4, count_20_5]

theorem count_22_6 : codeCount 22 6 = 2342193350 := by
  rw [codeCount]
  norm_num only [count_21_6, count_22_5, count_20_6]

theorem count_22_7 : codeCount 22 7 = 7913834040 := by
  rw [codeCount]
  norm_num only [count_21_7, count_22_6, count_20_7]

theorem count_22_8 : codeCount 22 8 = 24470104815 := by
  rw [codeCount]
  norm_num only [count_21_8, count_22_7, count_20_8]

theorem count_23_0 : codeCount 23 0 = 46368 := by
  rw [codeCount]
  norm_num only [count_22_0, count_21_0]

theorem count_23_1 : codeCount 23 1 = 823800 := by
  rw [codeCount]
  norm_num only [count_22_1, count_23_0, count_21_1]

theorem count_23_2 : codeCount 23 2 = 7777860 := by
  rw [codeCount]
  norm_num only [count_22_2, count_23_1, count_21_2]

theorem count_23_3 : codeCount 23 3 = 51833600 := by
  rw [codeCount]
  norm_num only [count_22_3, count_23_2, count_21_3]

theorem count_23_4 : codeCount 23 4 = 273381350 := by
  rw [codeCount]
  norm_num only [count_22_4, count_23_3, count_21_4]

theorem count_23_5 : codeCount 23 5 = 1213580820 := by
  rw [codeCount]
  norm_num only [count_22_5, count_23_4, count_21_5]

theorem count_23_6 : codeCount 23 6 = 4710707400 := by
  rw [codeCount]
  norm_num only [count_22_6, count_23_5, count_21_6]

theorem count_23_7 : codeCount 23 7 = 16406643720 := by
  rw [codeCount]
  norm_num only [count_22_7, count_23_6, count_21_7]

theorem count_23_8 : codeCount 23 8 = 52226246475 := by
  rw [codeCount]
  norm_num only [count_22_8, count_23_7, count_21_8]

theorem count_24_0 : codeCount 24 0 = 75025 := by
  rw [codeCount]
  norm_num only [count_23_0, count_22_0]

theorem count_24_1 : codeCount 24 1 = 1387225 := by
  rw [codeCount]
  norm_num only [count_23_1, count_24_0, count_22_1]

theorem count_24_2 : codeCount 24 2 = 13599505 := by
  rw [codeCount]
  norm_num only [count_23_2, count_24_1, count_22_2]

theorem count_24_3 : codeCount 24 3 = 93914325 := by
  rw [codeCount]
  norm_num only [count_23_3, count_24_2, count_22_3]

theorem count_24_4 : codeCount 24 4 = 512347975 := by
  rw [codeCount]
  norm_num only [count_23_4, count_24_3, count_22_4]

theorem count_24_5 : codeCount 24 5 = 2348773525 := by
  rw [codeCount]
  norm_num only [count_23_5, count_24_4, count_22_5]

theorem count_24_6 : codeCount 24 6 = 9401674275 := by
  rw [codeCount]
  norm_num only [count_23_6, count_24_5, count_22_6]

theorem count_24_7 : codeCount 24 7 = 33722152035 := by
  rw [codeCount]
  norm_num only [count_23_7, count_24_6, count_22_7]

theorem count_24_8 : codeCount 24 8 = 110418503325 := by
  rw [codeCount]
  norm_num only [count_23_8, count_24_7, count_22_8]

theorem block_card : Fintype.card Block = blockCount := Fintype.card_fin _

noncomputable def blockWord : Block → List ℕ := indexedWord 24 8 blockCount count_24_8

theorem block_allowed (x : Block) : Allowed (blockWord x) :=
  indexedWord_allowed 24 8 blockCount count_24_8 x

theorem block_injective : Function.Injective blockWord :=
  indexedWord_injective 24 8 blockCount count_24_8

theorem block_excess : blockProduct + 1 ≤ blockCount := by
  norm_num [blockProduct, blockCount]

theorem block_product (x : Block) : (blockWord x).prod = blockProduct := by
  simpa [blockWord, blockProduct] using indexedWord_product 24 8 blockCount count_24_8 x

noncomputable def towerWord : (n : ℕ) → Tower n → List ℕ
  | 0, _ => []
  | n + 1, x => blockWord x.1 ++ towerWord n x.2

theorem tower_card (n : ℕ) : Fintype.card (Tower n) = blockCount ^ n := by
  induction n with
  | zero =>
      calc
        Fintype.card (Tower 0) = Fintype.card Unit := Fintype.card_congr (Equiv.refl _)
        _ = blockCount ^ 0 := by simp
  | succ n ih =>
      calc
        Fintype.card (Tower (n + 1)) = Fintype.card (Block × Tower n) :=
          Fintype.card_congr (Equiv.refl _)
        _ = blockCount ^ (n + 1) := by
          rw [Fintype.card_prod, block_card, ih, pow_succ]
          exact Nat.mul_comm _ _

end CollessObstruction
