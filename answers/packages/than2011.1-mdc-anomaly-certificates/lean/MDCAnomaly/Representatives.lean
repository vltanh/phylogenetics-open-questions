module

public import MDCAnomaly.FiveWeights
public import MDCAnomaly.Minimum

@[expose] public section
namespace MDCAnomaly
open MDCAnomaly.Tree

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxSize 20000

private def r1_0 : Tree := (leaf 0)
private def r2_0 : Tree := (leaf 1)
private def r3_0 : Tree := (fork (leaf 0) (leaf 1))
private def r4_0 : Tree := (leaf 2)
private def r5_0 : Tree := (fork (leaf 0) (leaf 2))
private def r6_0 : Tree := (fork (leaf 1) (leaf 2))
private def r7_0 : Tree := (fork (fork (leaf 1) (leaf 2)) (leaf 0))
private def r7_1 : Tree := (fork (fork (leaf 0) (leaf 1)) (leaf 2))
private def r7_2 : Tree := (fork (fork (leaf 0) (leaf 2)) (leaf 1))
private def r8_0 : Tree := (leaf 3)
private def r9_0 : Tree := (fork (leaf 0) (leaf 3))
private def r10_0 : Tree := (fork (leaf 1) (leaf 3))
private def r11_0 : Tree := (fork (fork (leaf 1) (leaf 3)) (leaf 0))
private def r11_1 : Tree := (fork (fork (leaf 0) (leaf 1)) (leaf 3))
private def r11_2 : Tree := (fork (fork (leaf 0) (leaf 3)) (leaf 1))
private def r12_0 : Tree := (fork (leaf 2) (leaf 3))
private def r13_0 : Tree := (fork (fork (leaf 2) (leaf 3)) (leaf 0))
private def r13_1 : Tree := (fork (fork (leaf 0) (leaf 2)) (leaf 3))
private def r13_2 : Tree := (fork (fork (leaf 0) (leaf 3)) (leaf 2))
private def r14_0 : Tree := (fork (fork (leaf 2) (leaf 3)) (leaf 1))
private def r14_1 : Tree := (fork (fork (leaf 1) (leaf 2)) (leaf 3))
private def r14_2 : Tree := (fork (fork (leaf 1) (leaf 3)) (leaf 2))
private def r15_0 : Tree := (fork (fork (fork (leaf 2) (leaf 3)) (leaf 1)) (leaf 0))
private def r15_1 : Tree := (fork (fork (fork (leaf 1) (leaf 2)) (leaf 3)) (leaf 0))
private def r15_2 : Tree := (fork (fork (fork (leaf 1) (leaf 3)) (leaf 2)) (leaf 0))
private def r15_3 : Tree := (fork (fork (leaf 0) (leaf 1)) (fork (leaf 2) (leaf 3)))
private def r15_4 : Tree := (fork (fork (leaf 0) (leaf 2)) (fork (leaf 1) (leaf 3)))
private def r15_5 : Tree := (fork (fork (leaf 0) (leaf 3)) (fork (leaf 1) (leaf 2)))
private def r15_6 : Tree := (fork (fork (fork (leaf 1) (leaf 2)) (leaf 0)) (leaf 3))
private def r15_7 : Tree := (fork (fork (fork (leaf 0) (leaf 1)) (leaf 2)) (leaf 3))
private def r15_8 : Tree := (fork (fork (fork (leaf 0) (leaf 2)) (leaf 1)) (leaf 3))
private def r15_9 : Tree := (fork (fork (fork (leaf 1) (leaf 3)) (leaf 0)) (leaf 2))
private def r15_10 : Tree := (fork (fork (fork (leaf 0) (leaf 1)) (leaf 3)) (leaf 2))
private def r15_11 : Tree := (fork (fork (fork (leaf 0) (leaf 3)) (leaf 1)) (leaf 2))
private def r15_12 : Tree := (fork (fork (fork (leaf 2) (leaf 3)) (leaf 0)) (leaf 1))
private def r15_13 : Tree := (fork (fork (fork (leaf 0) (leaf 2)) (leaf 3)) (leaf 1))
private def r15_14 : Tree := (fork (fork (fork (leaf 0) (leaf 3)) (leaf 2)) (leaf 1))
private def r16_0 : Tree := (leaf 4)
private def r17_0 : Tree := (fork (leaf 0) (leaf 4))
private def r18_0 : Tree := (fork (leaf 1) (leaf 4))
private def r19_0 : Tree := (fork (fork (leaf 1) (leaf 4)) (leaf 0))
private def r19_1 : Tree := (fork (fork (leaf 0) (leaf 1)) (leaf 4))
private def r19_2 : Tree := (fork (fork (leaf 0) (leaf 4)) (leaf 1))
private def r20_0 : Tree := (fork (leaf 2) (leaf 4))
private def r21_0 : Tree := (fork (fork (leaf 2) (leaf 4)) (leaf 0))
private def r21_1 : Tree := (fork (fork (leaf 0) (leaf 2)) (leaf 4))
private def r21_2 : Tree := (fork (fork (leaf 0) (leaf 4)) (leaf 2))
private def r22_0 : Tree := (fork (fork (leaf 2) (leaf 4)) (leaf 1))
private def r22_1 : Tree := (fork (fork (leaf 1) (leaf 2)) (leaf 4))
private def r22_2 : Tree := (fork (fork (leaf 1) (leaf 4)) (leaf 2))
private def r23_0 : Tree := (fork (fork (fork (leaf 2) (leaf 4)) (leaf 1)) (leaf 0))
private def r23_1 : Tree := (fork (fork (fork (leaf 1) (leaf 2)) (leaf 4)) (leaf 0))
private def r23_2 : Tree := (fork (fork (fork (leaf 1) (leaf 4)) (leaf 2)) (leaf 0))
private def r23_3 : Tree := (fork (fork (leaf 0) (leaf 1)) (fork (leaf 2) (leaf 4)))
private def r23_4 : Tree := (fork (fork (leaf 0) (leaf 2)) (fork (leaf 1) (leaf 4)))
private def r23_5 : Tree := (fork (fork (leaf 0) (leaf 4)) (fork (leaf 1) (leaf 2)))
private def r23_6 : Tree := (fork (fork (fork (leaf 1) (leaf 2)) (leaf 0)) (leaf 4))
private def r23_7 : Tree := (fork (fork (fork (leaf 0) (leaf 1)) (leaf 2)) (leaf 4))
private def r23_8 : Tree := (fork (fork (fork (leaf 0) (leaf 2)) (leaf 1)) (leaf 4))
private def r23_9 : Tree := (fork (fork (fork (leaf 1) (leaf 4)) (leaf 0)) (leaf 2))
private def r23_10 : Tree := (fork (fork (fork (leaf 0) (leaf 1)) (leaf 4)) (leaf 2))
private def r23_11 : Tree := (fork (fork (fork (leaf 0) (leaf 4)) (leaf 1)) (leaf 2))
private def r23_12 : Tree := (fork (fork (fork (leaf 2) (leaf 4)) (leaf 0)) (leaf 1))
private def r23_13 : Tree := (fork (fork (fork (leaf 0) (leaf 2)) (leaf 4)) (leaf 1))
private def r23_14 : Tree := (fork (fork (fork (leaf 0) (leaf 4)) (leaf 2)) (leaf 1))
private def r24_0 : Tree := (fork (leaf 3) (leaf 4))
private def r25_0 : Tree := (fork (fork (leaf 3) (leaf 4)) (leaf 0))
private def r25_1 : Tree := (fork (fork (leaf 0) (leaf 3)) (leaf 4))
private def r25_2 : Tree := (fork (fork (leaf 0) (leaf 4)) (leaf 3))
private def r26_0 : Tree := (fork (fork (leaf 3) (leaf 4)) (leaf 1))
private def r26_1 : Tree := (fork (fork (leaf 1) (leaf 3)) (leaf 4))
private def r26_2 : Tree := (fork (fork (leaf 1) (leaf 4)) (leaf 3))
private def r27_0 : Tree := (fork (fork (fork (leaf 3) (leaf 4)) (leaf 1)) (leaf 0))
private def r27_1 : Tree := (fork (fork (fork (leaf 1) (leaf 3)) (leaf 4)) (leaf 0))
private def r27_2 : Tree := (fork (fork (fork (leaf 1) (leaf 4)) (leaf 3)) (leaf 0))
private def r27_3 : Tree := (fork (fork (leaf 0) (leaf 1)) (fork (leaf 3) (leaf 4)))
private def r27_4 : Tree := (fork (fork (leaf 0) (leaf 3)) (fork (leaf 1) (leaf 4)))
private def r27_5 : Tree := (fork (fork (leaf 0) (leaf 4)) (fork (leaf 1) (leaf 3)))
private def r27_6 : Tree := (fork (fork (fork (leaf 1) (leaf 3)) (leaf 0)) (leaf 4))
private def r27_7 : Tree := (fork (fork (fork (leaf 0) (leaf 1)) (leaf 3)) (leaf 4))
private def r27_8 : Tree := (fork (fork (fork (leaf 0) (leaf 3)) (leaf 1)) (leaf 4))
private def r27_9 : Tree := (fork (fork (fork (leaf 1) (leaf 4)) (leaf 0)) (leaf 3))
private def r27_10 : Tree := (fork (fork (fork (leaf 0) (leaf 1)) (leaf 4)) (leaf 3))
private def r27_11 : Tree := (fork (fork (fork (leaf 0) (leaf 4)) (leaf 1)) (leaf 3))
private def r27_12 : Tree := (fork (fork (fork (leaf 3) (leaf 4)) (leaf 0)) (leaf 1))
private def r27_13 : Tree := (fork (fork (fork (leaf 0) (leaf 3)) (leaf 4)) (leaf 1))
private def r27_14 : Tree := (fork (fork (fork (leaf 0) (leaf 4)) (leaf 3)) (leaf 1))
private def r28_0 : Tree := (fork (fork (leaf 3) (leaf 4)) (leaf 2))
private def r28_1 : Tree := (fork (fork (leaf 2) (leaf 3)) (leaf 4))
private def r28_2 : Tree := (fork (fork (leaf 2) (leaf 4)) (leaf 3))
private def r29_0 : Tree := (fork (fork (fork (leaf 3) (leaf 4)) (leaf 2)) (leaf 0))
private def r29_1 : Tree := (fork (fork (fork (leaf 2) (leaf 3)) (leaf 4)) (leaf 0))
private def r29_2 : Tree := (fork (fork (fork (leaf 2) (leaf 4)) (leaf 3)) (leaf 0))
private def r29_3 : Tree := (fork (fork (leaf 0) (leaf 2)) (fork (leaf 3) (leaf 4)))
private def r29_4 : Tree := (fork (fork (leaf 0) (leaf 3)) (fork (leaf 2) (leaf 4)))
private def r29_5 : Tree := (fork (fork (leaf 0) (leaf 4)) (fork (leaf 2) (leaf 3)))
private def r29_6 : Tree := (fork (fork (fork (leaf 2) (leaf 3)) (leaf 0)) (leaf 4))
private def r29_7 : Tree := (fork (fork (fork (leaf 0) (leaf 2)) (leaf 3)) (leaf 4))
private def r29_8 : Tree := (fork (fork (fork (leaf 0) (leaf 3)) (leaf 2)) (leaf 4))
private def r29_9 : Tree := (fork (fork (fork (leaf 2) (leaf 4)) (leaf 0)) (leaf 3))
private def r29_10 : Tree := (fork (fork (fork (leaf 0) (leaf 2)) (leaf 4)) (leaf 3))
private def r29_11 : Tree := (fork (fork (fork (leaf 0) (leaf 4)) (leaf 2)) (leaf 3))
private def r29_12 : Tree := (fork (fork (fork (leaf 3) (leaf 4)) (leaf 0)) (leaf 2))
private def r29_13 : Tree := (fork (fork (fork (leaf 0) (leaf 3)) (leaf 4)) (leaf 2))
private def r29_14 : Tree := (fork (fork (fork (leaf 0) (leaf 4)) (leaf 3)) (leaf 2))
private def r30_0 : Tree := (fork (fork (fork (leaf 3) (leaf 4)) (leaf 2)) (leaf 1))
private def r30_1 : Tree := (fork (fork (fork (leaf 2) (leaf 3)) (leaf 4)) (leaf 1))
private def r30_2 : Tree := (fork (fork (fork (leaf 2) (leaf 4)) (leaf 3)) (leaf 1))
private def r30_3 : Tree := (fork (fork (leaf 1) (leaf 2)) (fork (leaf 3) (leaf 4)))
private def r30_4 : Tree := (fork (fork (leaf 1) (leaf 3)) (fork (leaf 2) (leaf 4)))
private def r30_5 : Tree := (fork (fork (leaf 1) (leaf 4)) (fork (leaf 2) (leaf 3)))
private def r30_6 : Tree := (fork (fork (fork (leaf 2) (leaf 3)) (leaf 1)) (leaf 4))
private def r30_7 : Tree := (fork (fork (fork (leaf 1) (leaf 2)) (leaf 3)) (leaf 4))
private def r30_8 : Tree := (fork (fork (fork (leaf 1) (leaf 3)) (leaf 2)) (leaf 4))
private def r30_9 : Tree := (fork (fork (fork (leaf 2) (leaf 4)) (leaf 1)) (leaf 3))
private def r30_10 : Tree := (fork (fork (fork (leaf 1) (leaf 2)) (leaf 4)) (leaf 3))
private def r30_11 : Tree := (fork (fork (fork (leaf 1) (leaf 4)) (leaf 2)) (leaf 3))
private def r30_12 : Tree := (fork (fork (fork (leaf 3) (leaf 4)) (leaf 1)) (leaf 2))
private def r30_13 : Tree := (fork (fork (fork (leaf 1) (leaf 3)) (leaf 4)) (leaf 2))
private def r30_14 : Tree := (fork (fork (fork (leaf 1) (leaf 4)) (leaf 3)) (leaf 2))
private def r31_0 : Tree := (fork (fork (fork (fork (leaf 3) (leaf 4)) (leaf 2)) (leaf 1)) (leaf 0))
private def r31_1 : Tree := (fork (fork (fork (fork (leaf 2) (leaf 3)) (leaf 4)) (leaf 1)) (leaf 0))
private def r31_2 : Tree := (fork (fork (fork (fork (leaf 2) (leaf 4)) (leaf 3)) (leaf 1)) (leaf 0))
private def r31_3 : Tree := (fork (fork (fork (leaf 1) (leaf 2)) (fork (leaf 3) (leaf 4))) (leaf 0))
private def r31_4 : Tree := (fork (fork (fork (leaf 1) (leaf 3)) (fork (leaf 2) (leaf 4))) (leaf 0))
private def r31_5 : Tree := (fork (fork (fork (leaf 1) (leaf 4)) (fork (leaf 2) (leaf 3))) (leaf 0))
private def r31_6 : Tree := (fork (fork (fork (fork (leaf 2) (leaf 3)) (leaf 1)) (leaf 4)) (leaf 0))
private def r31_7 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 2)) (leaf 3)) (leaf 4)) (leaf 0))
private def r31_8 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 3)) (leaf 2)) (leaf 4)) (leaf 0))
private def r31_9 : Tree := (fork (fork (fork (fork (leaf 2) (leaf 4)) (leaf 1)) (leaf 3)) (leaf 0))
private def r31_10 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 2)) (leaf 4)) (leaf 3)) (leaf 0))
private def r31_11 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 4)) (leaf 2)) (leaf 3)) (leaf 0))
private def r31_12 : Tree := (fork (fork (fork (fork (leaf 3) (leaf 4)) (leaf 1)) (leaf 2)) (leaf 0))
private def r31_13 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 3)) (leaf 4)) (leaf 2)) (leaf 0))
private def r31_14 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 4)) (leaf 3)) (leaf 2)) (leaf 0))
private def r31_15 : Tree := (fork (fork (fork (leaf 3) (leaf 4)) (leaf 2)) (fork (leaf 0) (leaf 1)))
private def r31_16 : Tree := (fork (fork (fork (leaf 2) (leaf 3)) (leaf 4)) (fork (leaf 0) (leaf 1)))
private def r31_17 : Tree := (fork (fork (fork (leaf 2) (leaf 4)) (leaf 3)) (fork (leaf 0) (leaf 1)))
private def r31_18 : Tree := (fork (fork (fork (leaf 3) (leaf 4)) (leaf 1)) (fork (leaf 0) (leaf 2)))
private def r31_19 : Tree := (fork (fork (fork (leaf 1) (leaf 3)) (leaf 4)) (fork (leaf 0) (leaf 2)))
private def r31_20 : Tree := (fork (fork (fork (leaf 1) (leaf 4)) (leaf 3)) (fork (leaf 0) (leaf 2)))
private def r31_21 : Tree := (fork (fork (fork (leaf 2) (leaf 4)) (leaf 1)) (fork (leaf 0) (leaf 3)))
private def r31_22 : Tree := (fork (fork (fork (leaf 1) (leaf 2)) (leaf 4)) (fork (leaf 0) (leaf 3)))
private def r31_23 : Tree := (fork (fork (fork (leaf 1) (leaf 4)) (leaf 2)) (fork (leaf 0) (leaf 3)))
private def r31_24 : Tree := (fork (fork (fork (leaf 2) (leaf 3)) (leaf 1)) (fork (leaf 0) (leaf 4)))
private def r31_25 : Tree := (fork (fork (fork (leaf 1) (leaf 2)) (leaf 3)) (fork (leaf 0) (leaf 4)))
private def r31_26 : Tree := (fork (fork (fork (leaf 1) (leaf 3)) (leaf 2)) (fork (leaf 0) (leaf 4)))
private def r31_27 : Tree := (fork (fork (fork (leaf 1) (leaf 2)) (leaf 0)) (fork (leaf 3) (leaf 4)))
private def r31_28 : Tree := (fork (fork (fork (leaf 0) (leaf 1)) (leaf 2)) (fork (leaf 3) (leaf 4)))
private def r31_29 : Tree := (fork (fork (fork (leaf 0) (leaf 2)) (leaf 1)) (fork (leaf 3) (leaf 4)))
private def r31_30 : Tree := (fork (fork (fork (leaf 1) (leaf 3)) (leaf 0)) (fork (leaf 2) (leaf 4)))
private def r31_31 : Tree := (fork (fork (fork (leaf 0) (leaf 1)) (leaf 3)) (fork (leaf 2) (leaf 4)))
private def r31_32 : Tree := (fork (fork (fork (leaf 0) (leaf 3)) (leaf 1)) (fork (leaf 2) (leaf 4)))
private def r31_33 : Tree := (fork (fork (fork (leaf 1) (leaf 4)) (leaf 0)) (fork (leaf 2) (leaf 3)))
private def r31_34 : Tree := (fork (fork (fork (leaf 0) (leaf 1)) (leaf 4)) (fork (leaf 2) (leaf 3)))
private def r31_35 : Tree := (fork (fork (fork (leaf 0) (leaf 4)) (leaf 1)) (fork (leaf 2) (leaf 3)))
private def r31_36 : Tree := (fork (fork (fork (leaf 2) (leaf 3)) (leaf 0)) (fork (leaf 1) (leaf 4)))
private def r31_37 : Tree := (fork (fork (fork (leaf 0) (leaf 2)) (leaf 3)) (fork (leaf 1) (leaf 4)))
private def r31_38 : Tree := (fork (fork (fork (leaf 0) (leaf 3)) (leaf 2)) (fork (leaf 1) (leaf 4)))
private def r31_39 : Tree := (fork (fork (fork (leaf 2) (leaf 4)) (leaf 0)) (fork (leaf 1) (leaf 3)))
private def r31_40 : Tree := (fork (fork (fork (leaf 0) (leaf 2)) (leaf 4)) (fork (leaf 1) (leaf 3)))
private def r31_41 : Tree := (fork (fork (fork (leaf 0) (leaf 4)) (leaf 2)) (fork (leaf 1) (leaf 3)))
private def r31_42 : Tree := (fork (fork (fork (leaf 3) (leaf 4)) (leaf 0)) (fork (leaf 1) (leaf 2)))
private def r31_43 : Tree := (fork (fork (fork (leaf 0) (leaf 3)) (leaf 4)) (fork (leaf 1) (leaf 2)))
private def r31_44 : Tree := (fork (fork (fork (leaf 0) (leaf 4)) (leaf 3)) (fork (leaf 1) (leaf 2)))
private def r31_45 : Tree := (fork (fork (fork (fork (leaf 2) (leaf 3)) (leaf 1)) (leaf 0)) (leaf 4))
private def r31_46 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 2)) (leaf 3)) (leaf 0)) (leaf 4))
private def r31_47 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 3)) (leaf 2)) (leaf 0)) (leaf 4))
private def r31_48 : Tree := (fork (fork (fork (leaf 0) (leaf 1)) (fork (leaf 2) (leaf 3))) (leaf 4))
private def r31_49 : Tree := (fork (fork (fork (leaf 0) (leaf 2)) (fork (leaf 1) (leaf 3))) (leaf 4))
private def r31_50 : Tree := (fork (fork (fork (leaf 0) (leaf 3)) (fork (leaf 1) (leaf 2))) (leaf 4))
private def r31_51 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 2)) (leaf 0)) (leaf 3)) (leaf 4))
private def r31_52 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 1)) (leaf 2)) (leaf 3)) (leaf 4))
private def r31_53 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 2)) (leaf 1)) (leaf 3)) (leaf 4))
private def r31_54 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 3)) (leaf 0)) (leaf 2)) (leaf 4))
private def r31_55 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 1)) (leaf 3)) (leaf 2)) (leaf 4))
private def r31_56 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 3)) (leaf 1)) (leaf 2)) (leaf 4))
private def r31_57 : Tree := (fork (fork (fork (fork (leaf 2) (leaf 3)) (leaf 0)) (leaf 1)) (leaf 4))
private def r31_58 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 2)) (leaf 3)) (leaf 1)) (leaf 4))
private def r31_59 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 3)) (leaf 2)) (leaf 1)) (leaf 4))
private def r31_60 : Tree := (fork (fork (fork (fork (leaf 2) (leaf 4)) (leaf 1)) (leaf 0)) (leaf 3))
private def r31_61 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 2)) (leaf 4)) (leaf 0)) (leaf 3))
private def r31_62 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 4)) (leaf 2)) (leaf 0)) (leaf 3))
private def r31_63 : Tree := (fork (fork (fork (leaf 0) (leaf 1)) (fork (leaf 2) (leaf 4))) (leaf 3))
private def r31_64 : Tree := (fork (fork (fork (leaf 0) (leaf 2)) (fork (leaf 1) (leaf 4))) (leaf 3))
private def r31_65 : Tree := (fork (fork (fork (leaf 0) (leaf 4)) (fork (leaf 1) (leaf 2))) (leaf 3))
private def r31_66 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 2)) (leaf 0)) (leaf 4)) (leaf 3))
private def r31_67 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 1)) (leaf 2)) (leaf 4)) (leaf 3))
private def r31_68 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 2)) (leaf 1)) (leaf 4)) (leaf 3))
private def r31_69 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 4)) (leaf 0)) (leaf 2)) (leaf 3))
private def r31_70 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 1)) (leaf 4)) (leaf 2)) (leaf 3))
private def r31_71 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 4)) (leaf 1)) (leaf 2)) (leaf 3))
private def r31_72 : Tree := (fork (fork (fork (fork (leaf 2) (leaf 4)) (leaf 0)) (leaf 1)) (leaf 3))
private def r31_73 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 2)) (leaf 4)) (leaf 1)) (leaf 3))
private def r31_74 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 4)) (leaf 2)) (leaf 1)) (leaf 3))
private def r31_75 : Tree := (fork (fork (fork (fork (leaf 3) (leaf 4)) (leaf 1)) (leaf 0)) (leaf 2))
private def r31_76 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 3)) (leaf 4)) (leaf 0)) (leaf 2))
private def r31_77 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 4)) (leaf 3)) (leaf 0)) (leaf 2))
private def r31_78 : Tree := (fork (fork (fork (leaf 0) (leaf 1)) (fork (leaf 3) (leaf 4))) (leaf 2))
private def r31_79 : Tree := (fork (fork (fork (leaf 0) (leaf 3)) (fork (leaf 1) (leaf 4))) (leaf 2))
private def r31_80 : Tree := (fork (fork (fork (leaf 0) (leaf 4)) (fork (leaf 1) (leaf 3))) (leaf 2))
private def r31_81 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 3)) (leaf 0)) (leaf 4)) (leaf 2))
private def r31_82 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 1)) (leaf 3)) (leaf 4)) (leaf 2))
private def r31_83 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 3)) (leaf 1)) (leaf 4)) (leaf 2))
private def r31_84 : Tree := (fork (fork (fork (fork (leaf 1) (leaf 4)) (leaf 0)) (leaf 3)) (leaf 2))
private def r31_85 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 1)) (leaf 4)) (leaf 3)) (leaf 2))
private def r31_86 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 4)) (leaf 1)) (leaf 3)) (leaf 2))
private def r31_87 : Tree := (fork (fork (fork (fork (leaf 3) (leaf 4)) (leaf 0)) (leaf 1)) (leaf 2))
private def r31_88 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 3)) (leaf 4)) (leaf 1)) (leaf 2))
private def r31_89 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 4)) (leaf 3)) (leaf 1)) (leaf 2))
private def r31_90 : Tree := (fork (fork (fork (fork (leaf 3) (leaf 4)) (leaf 2)) (leaf 0)) (leaf 1))
private def r31_91 : Tree := (fork (fork (fork (fork (leaf 2) (leaf 3)) (leaf 4)) (leaf 0)) (leaf 1))
private def r31_92 : Tree := (fork (fork (fork (fork (leaf 2) (leaf 4)) (leaf 3)) (leaf 0)) (leaf 1))
private def r31_93 : Tree := (fork (fork (fork (leaf 0) (leaf 2)) (fork (leaf 3) (leaf 4))) (leaf 1))
private def r31_94 : Tree := (fork (fork (fork (leaf 0) (leaf 3)) (fork (leaf 2) (leaf 4))) (leaf 1))
private def r31_95 : Tree := (fork (fork (fork (leaf 0) (leaf 4)) (fork (leaf 2) (leaf 3))) (leaf 1))
private def r31_96 : Tree := (fork (fork (fork (fork (leaf 2) (leaf 3)) (leaf 0)) (leaf 4)) (leaf 1))
private def r31_97 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 2)) (leaf 3)) (leaf 4)) (leaf 1))
private def r31_98 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 3)) (leaf 2)) (leaf 4)) (leaf 1))
private def r31_99 : Tree := (fork (fork (fork (fork (leaf 2) (leaf 4)) (leaf 0)) (leaf 3)) (leaf 1))
private def r31_100 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 2)) (leaf 4)) (leaf 3)) (leaf 1))
private def r31_101 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 4)) (leaf 2)) (leaf 3)) (leaf 1))
private def r31_102 : Tree := (fork (fork (fork (fork (leaf 3) (leaf 4)) (leaf 0)) (leaf 2)) (leaf 1))
private def r31_103 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 3)) (leaf 4)) (leaf 2)) (leaf 1))
private def r31_104 : Tree := (fork (fork (fork (fork (leaf 0) (leaf 4)) (leaf 3)) (leaf 2)) (leaf 1))

private def reps : ℕ → List Tree
  | 1 => [r1_0]
  | 2 => [r2_0]
  | 3 => [r3_0]
  | 4 => [r4_0]
  | 5 => [r5_0]
  | 6 => [r6_0]
  | 7 => [r7_0, r7_1, r7_2]
  | 8 => [r8_0]
  | 9 => [r9_0]
  | 10 => [r10_0]
  | 11 => [r11_0, r11_1, r11_2]
  | 12 => [r12_0]
  | 13 => [r13_0, r13_1, r13_2]
  | 14 => [r14_0, r14_1, r14_2]
  | 15 => [r15_0, r15_1, r15_2, r15_3, r15_4, r15_5, r15_6, r15_7, r15_8, r15_9, r15_10, r15_11, r15_12, r15_13, r15_14]
  | 16 => [r16_0]
  | 17 => [r17_0]
  | 18 => [r18_0]
  | 19 => [r19_0, r19_1, r19_2]
  | 20 => [r20_0]
  | 21 => [r21_0, r21_1, r21_2]
  | 22 => [r22_0, r22_1, r22_2]
  | 23 => [r23_0, r23_1, r23_2, r23_3, r23_4, r23_5, r23_6, r23_7, r23_8, r23_9, r23_10, r23_11, r23_12, r23_13, r23_14]
  | 24 => [r24_0]
  | 25 => [r25_0, r25_1, r25_2]
  | 26 => [r26_0, r26_1, r26_2]
  | 27 => [r27_0, r27_1, r27_2, r27_3, r27_4, r27_5, r27_6, r27_7, r27_8, r27_9, r27_10, r27_11, r27_12, r27_13, r27_14]
  | 28 => [r28_0, r28_1, r28_2]
  | 29 => [r29_0, r29_1, r29_2, r29_3, r29_4, r29_5, r29_6, r29_7, r29_8, r29_9, r29_10, r29_11, r29_12, r29_13, r29_14]
  | 30 => [r30_0, r30_1, r30_2, r30_3, r30_4, r30_5, r30_6, r30_7, r30_8, r30_9, r30_10, r30_11, r30_12, r30_13, r30_14]
  | 31 => [r31_0, r31_1, r31_2, r31_3, r31_4, r31_5, r31_6, r31_7, r31_8, r31_9, r31_10, r31_11, r31_12, r31_13, r31_14, r31_15, r31_16, r31_17, r31_18, r31_19, r31_20, r31_21, r31_22, r31_23, r31_24, r31_25, r31_26, r31_27, r31_28, r31_29, r31_30, r31_31, r31_32, r31_33, r31_34, r31_35, r31_36, r31_37, r31_38, r31_39, r31_40, r31_41, r31_42, r31_43, r31_44, r31_45, r31_46, r31_47, r31_48, r31_49, r31_50, r31_51, r31_52, r31_53, r31_54, r31_55, r31_56, r31_57, r31_58, r31_59, r31_60, r31_61, r31_62, r31_63, r31_64, r31_65, r31_66, r31_67, r31_68, r31_69, r31_70, r31_71, r31_72, r31_73, r31_74, r31_75, r31_76, r31_77, r31_78, r31_79, r31_80, r31_81, r31_82, r31_83, r31_84, r31_85, r31_86, r31_87, r31_88, r31_89, r31_90, r31_91, r31_92, r31_93, r31_94, r31_95, r31_96, r31_97, r31_98, r31_99, r31_100, r31_101, r31_102, r31_103, r31_104]
  | _ => []

private theorem rep_leaves :
    ∀ i ∈ taxa reference, leaf i ∈ reps (code {i}) := by
  decide +kernel

private theorem rep_join :
    ∀ X ∈ (taxa reference).powerset, ∀ Y ∈ (taxa reference).powerset,
      Disjoint X Y → ∀ u ∈ reps (code X), ∀ v ∈ reps (code Y),
       fork u v ∈ reps (code (X ∪ Y)) ∨ fork v u ∈ reps (code (X ∪ Y)) := by
  decide +kernel

private theorem representative (t : Tree) (ht : valid t) (hx : taxa t ⊆ taxa reference)
    (w : ℕ → ℝ) :
    ∃ u ∈ reps (code (taxa t)), mask u = mask t ∧ taxa u = taxa t ∧
      score w u = score w t ∧ sameTopology u t := by
  induction t with
  | leaf i => exact ⟨_, rep_leaves i (hx (by simp [taxa])), rfl, rfl, rfl, rfl⟩
  | fork a b ih jh =>
    rw [taxa] at hx
    have ha : taxa a ⊆ taxa reference := Finset.Subset.trans Finset.subset_union_left hx
    have hb : taxa b ⊆ taxa reference := Finset.Subset.trans Finset.subset_union_right hx
    obtain ⟨u, hu, mu, tu, eu, su⟩ := ih ht.1 ha
    obtain ⟨v, hv, mv, tv, ev, sv⟩ := jh ht.2.1 hb
    rcases rep_join _ (Finset.mem_powerset.mpr ha) _ (Finset.mem_powerset.mpr hb)
        ht.2.2 _ hu _ hv with h | h
    · have em : mask (fork u v) = mask (fork a b) := by rw [mask, mask, mu, mv]
      refine ⟨_, h, em, by rw [taxa, taxa, tu, tv], ?_, ?_⟩
      · rw [score, score, em, eu, ev]
      · rw [sameTopology]
        exact Or.inl ⟨tu, su, sv⟩
    · have em : mask (fork v u) = mask (fork a b) := by rw [mask, mask, mu, mv, Nat.or_comm]
      refine ⟨_, h, em, by rw [taxa, taxa, tu, tv, Finset.union_comm], ?_, ?_⟩
      · rw [score, score, em, eu, ev, add_comm (score w b)]
      · rw [sameTopology]
        exact Or.inr ⟨tv, sv, su⟩

private def permitted (x y z d : ℝ) : Prop := 0 < d ∨ closest x y z ≤ d

private theorem positive0 (x y z : ℝ) (h : interior x y z) :
    0 < withinCore x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show withinCore x y z =
      (7/18) * y +
      (1/9) * y * z^3 +
      (1-x) +
      (5/18) * (1-x) * y +
      (2/27) * x * y * z^3 +
      (1/108) * x * y * z^6 by
    unfold withinCore
    ring]
  positivity

private theorem allowed0 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (withinCore x y z) := by
  exact Or.inl (positive0 x y z h)

private noncomputable def D1 (x y z : ℝ) : ℝ :=
  (1080 - 540*x - 330*x*y + 100*x*y*z^3 + 5*x*y*z^6)/540

private theorem positive1 (x y z : ℝ) (h : interior x y z) :
    0 < D1 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D1 x y z =
      (7/18) +
      (29/18) * (1-x) +
      (11/18) * x * (1-y) +
      (5/27) * x * y * z^3 +
      (1/108) * x * y * z^6 by
    unfold D1
    ring]
  positivity

private theorem allowed1 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D1 x y z) := by
  exact Or.inl (positive1 x y z h)

private noncomputable def D3 (x y z : ℝ) : ℝ :=
  (1080 - 360*y - 60*y*z^3 - 360*x - 60*x*z^3 - 360*x*y + 120*x*y*z^3)/540

private theorem positive3 (x y z : ℝ) (h : interior x y z) :
    0 < D3 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D3 x y z =
      (7/9) * (1-y) +
      (11/9) * (1-x) +
      (1/9) * (1-x) * y * (1-z) +
      (1/9) * (1-x) * y * z * (1-z) +
      (1/9) * (1-x) * y * z^2 * (1-z) +
      (4/9) * x * (1-y) +
      (1/9) * x * (1-y) * (1-z) +
      (1/9) * x * (1-y) * z * (1-z) +
      (1/9) * x * (1-y) * z^2 * (1-z) by
    unfold D3
    ring]
  positivity

private theorem allowed3 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D3 x y z) := by
  exact Or.inl (positive3 x y z h)

private noncomputable def D4 (x y z : ℝ) : ℝ :=
  (1080 - 540*y - 330*x*y + 100*x*y*z^3 + 5*x*y*z^6)/540

private theorem positive4 (x y z : ℝ) (h : interior x y z) :
    0 < D4 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D4 x y z =
      (7/18) +
      (1-y) +
      (11/18) * (1-x) +
      (11/18) * x * (1-y) +
      (5/27) * x * y * z^3 +
      (1/108) * x * y * z^6 by
    unfold D4
    ring]
  positivity

private theorem allowed4 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D4 x y z) := by
  exact Or.inl (positive4 x y z h)

private theorem positive5 (x y z : ℝ) (h : interior x y z) :
    0 < withinCore y x z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show withinCore y x z =
      (1-y) +
      (7/18) * x +
      (1/9) * x * z^3 +
      (5/18) * x * (1-y) +
      (2/27) * x * y * z^3 +
      (1/108) * x * y * z^6 by
    unfold withinCore
    ring]
  positivity

private theorem allowed5 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (withinCore y x z) := by
  exact Or.inl (positive5 x y z h)

private theorem allowed6 (x y z : ℝ) (_h : interior x y z) :
    permitted x y z (remote y x z) := by
  exact Or.inr ((min_le_right _ _).trans (min_le_right _ _))

private noncomputable def D7 (x y z : ℝ) : ℝ :=
  (1620 - 360*z - 180*y*z - 90*y*z^3 - 540*x - 270*x*z - 120*x*z^3 - 330*x*y + 108*x*y*z + 100*x*y*z^3 - 19*x*y*z^6)/540

private theorem positive7 (x y z : ℝ) (h : interior x y z) :
    0 < D7 x y z - remote y x z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D7 x y z - remote y x z =
      (7/9) * (1-y) +
      (2/9) * (1-x) +
      (1/9) * (1-x) * y * (1-z) +
      (1/9) * (1-x) * y * z * (1-z) +
      (1/9) * (1-x) * y * z^2 * (1-z) +
      (2/9) * x * (1-y) by
    unfold D7 remote
    ring]
  positivity

private theorem allowed7 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D7 x y z) := by
  have hl : closest x y z ≤ remote y x z := (min_le_right _ _).trans (min_le_right _ _)
  exact Or.inr (hl.trans (sub_pos.mp (positive7 x y z h)).le)

private noncomputable def D8 (x y z : ℝ) : ℝ :=
  (1620 - 360*z - 540*y - 270*y*z - 120*y*z^3 - 180*x*z - 90*x*z^3 - 330*x*y + 108*x*y*z + 100*x*y*z^3 - 19*x*y*z^6)/540

private theorem positive8 (x y z : ℝ) (h : interior x y z) :
    0 < D8 x y z - remote x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D8 x y z - remote x y z =
      (1-x) +
      (2/9) * x * (1-y) +
      (1/9) * x * (1-y) * (1-z) +
      (1/9) * x * (1-y) * z * (1-z) +
      (1/9) * x * (1-y) * z^2 * (1-z) by
    unfold D8 remote
    ring]
  positivity

private theorem allowed8 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D8 x y z) := by
  have hl : closest x y z ≤ remote x y z := (min_le_right _ _).trans (min_le_left _ _)
  exact Or.inr (hl.trans (sub_pos.mp (positive8 x y z h)).le)

private theorem allowed9 (x y z : ℝ) (_h : interior x y z) :
    permitted x y z (remote x y z) := by
  exact Or.inr ((min_le_right _ _).trans (min_le_left _ _))

private theorem allowed10 (x y z : ℝ) (_h : interior x y z) :
    permitted x y z (adjacent x y z) := by
  exact Or.inr ((min_le_left _ _).trans (min_le_left _ _))

private noncomputable def D11 (x y z : ℝ) : ℝ :=
  (1080 - 540*z - 90*y*z - 120*y*z^3 - 360*x*z - 180*x*z^3 + 144*x*y*z + 20*x*y*z^3 - 35*x*y*z^6)/540

private theorem positive11 (x y z : ℝ) (h : interior x y z) :
    0 < D11 x y z - adjacent x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D11 x y z - adjacent x y z =
      (91/810) * (1-z) +
      (91/810) * z * (1-z) +
      (719/810) * (1-x) +
      (91/810) * (1-x) * z^2 +
      (89/810) * x * (1-z) +
      (41/270) * x * z^2 * (1-z) +
      (1/9) * x * (1-y) * (1-z) +
      (22/405) * x * (1-y) * z * (1-z) +
      (2/135) * x * (1-y) * z^2 * (1-z) +
      (4/405) * x * y * z * (1-z)^4 +
      (16/405) * x * y * z^4 * (1-z) +
      (4/135) * x * y * z^5 * (1-z) by
    unfold D11 adjacent
    ring]
  positivity

private theorem allowed11 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D11 x y z) := by
  have hl : closest x y z ≤ adjacent x y z := (min_le_left _ _).trans (min_le_left _ _)
  exact Or.inr (hl.trans (sub_pos.mp (positive11 x y z h)).le)

private noncomputable def D12 (x y z : ℝ) : ℝ :=
  (2160 - 360*z - 360*y - 270*y*z - 180*y*z^3 - 360*x - 270*x*z - 180*x*z^3 - 480*x*y + 108*x*y*z + 130*x*y*z^3 - 19*x*y*z^6)/540

private theorem positive12 (x y z : ℝ) (h : interior x y z) :
    0 < D12 x y z - adjacent x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D12 x y z - adjacent x y z =
      (7/9) * (1-y) +
      (1/6) * (1-y) * z +
      (1/6) * (1-y) * z * (1-z) +
      (20/9) * (1-x) +
      (1/6) * (1-x) * (1-y) * z^2 +
      (1/9) * (1-x) * y * (1-z) +
      (1/9) * (1-x) * y * z * (1-z) +
      (1/9) * (1-x) * y * z^2 * (1-z) +
      (8/9) * x * (1-y) +
      (1/6) * x * (1-y) * z^2 * (1-z) by
    unfold D12 adjacent
    ring]
  positivity

private theorem allowed12 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D12 x y z) := by
  have hl : closest x y z ≤ adjacent x y z := (min_le_left _ _).trans (min_le_left _ _)
  exact Or.inr (hl.trans (sub_pos.mp (positive12 x y z h)).le)

private noncomputable def D13 (x y z : ℝ) : ℝ :=
  (2160 - 360*z - 360*y - 270*y*z - 180*y*z^3 - 360*x - 360*x*z - 210*x*z^3 - 360*x*y + 144*x*y*z + 110*x*y*z^3 - 35*x*y*z^6)/540

private theorem positive13 (x y z : ℝ) (h : interior x y z) :
    0 < D13 x y z - adjacent x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D13 x y z - adjacent x y z =
      (1/405) * (1-z) +
      (2/9) * z * (1-z) +
      (1/9) * z^2 * (1-z) +
      (629/810) * (1-y) +
      (46/405) * (1-y) * z +
      (89/810) * y * (1-z)^2 +
      (1799/810) * (1-x) +
      (1/810) * (1-x) * z^2 +
      (89/810) * (1-x) * (1-y) * z^2 +
      (1/9) * (1-x) * (1-y) * z^3 +
      (89/810) * x * (1-z) +
      (11/270) * x * z^2 * (1-z) +
      (292/405) * x * (1-y) +
      (23/405) * x * (1-y) * (1-z) +
      (19/270) * x * (1-y) * z^2 * (1-z) +
      (4/405) * x * y * z * (1-z)^4 +
      (16/405) * x * y * z^4 * (1-z) +
      (4/135) * x * y * z^5 * (1-z) by
    unfold D13 adjacent
    ring]
  positivity

private theorem allowed13 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D13 x y z) := by
  have hl : closest x y z ≤ adjacent x y z := (min_le_left _ _).trans (min_le_left _ _)
  exact Or.inr (hl.trans (sub_pos.mp (positive13 x y z h)).le)

private noncomputable def D14 (x y z : ℝ) : ℝ :=
  (2160 - 360*z - 360*y - 360*y*z - 210*y*z^3 - 360*x - 270*x*z - 180*x*z^3 - 360*x*y + 144*x*y*z + 110*x*y*z^3 - 35*x*y*z^6)/540

private theorem positive14 (x y z : ℝ) (h : interior x y z) :
    0 < D14 x y z - adjacent x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D14 x y z - adjacent x y z =
      (64/405) * (1-z) +
      (1/6) * z * (1-z) +
      (1/6) * z^2 * (1-z) +
      (341/405) * (1-y) +
      (263/810) * (1-y) * z +
      (26/405) * y * (1-z)^2 +
      (2) * (1-x) +
      (1/6) * (1-x) * (1-y) * z^3 +
      (1/9) * (1-x) * y * (1-z) +
      (26/405) * (1-x) * y * z * (1-z) +
      (2/3) * x * (1-y) +
      (2/135) * x * y * z * (1-z)^3 +
      (2/405) * x * y * z * (1-z)^4 +
      (14/405) * x * y * z^4 * (1-z) +
      (4/135) * x * y * z^5 * (1-z) by
    unfold D14 adjacent
    ring]
  positivity

private theorem allowed14 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D14 x y z) := by
  have hl : closest x y z ≤ adjacent x y z := (min_le_left _ _).trans (min_le_left _ _)
  exact Or.inr (hl.trans (sub_pos.mp (positive14 x y z h)).le)

private theorem allowed15 (x y z : ℝ) (_h : interior x y z) :
    permitted x y z (adjacent y x z) := by
  exact Or.inr ((min_le_left _ _).trans (min_le_right _ _))

private noncomputable def D16 (x y z : ℝ) : ℝ :=
  (1080 - 540*z - 360*y*z - 180*y*z^3 - 90*x*z - 120*x*z^3 + 144*x*y*z + 20*x*y*z^3 - 35*x*y*z^6)/540

private theorem positive16 (x y z : ℝ) (h : interior x y z) :
    0 < D16 x y z - adjacent x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D16 x y z - adjacent x y z =
      (2/9) * (1-z) +
      (2/45) * z * (1-z) +
      (2/45) * z^2 * (1-z) +
      (1/15) * (1-y) +
      (1/2) * (1-y) * z +
      (1/15) * y * z * (1-z) +
      (1/15) * y * z^2 * (1-z) +
      (7/18) * (1-x) +
      (29/90) * (1-x) * (1-z) +
      (2/45) * (1-x) * (1-y) * z^3 +
      (1/15) * (1-x) * y * (1-z) +
      (1/90) * x * z * (1-z) +
      (1/90) * x * z^2 * (1-z) +
      (2/45) * x * (1-y) +
      (4/135) * x * y * z^3 * (1-z) +
      (4/135) * x * y * z^4 * (1-z) +
      (4/135) * x * y * z^5 * (1-z) by
    unfold D16 adjacent
    ring]
  positivity

private theorem allowed16 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D16 x y z) := by
  have hl : closest x y z ≤ adjacent x y z := (min_le_left _ _).trans (min_le_left _ _)
  exact Or.inr (hl.trans (sub_pos.mp (positive16 x y z h)).le)

private noncomputable def D17 (x y z : ℝ) : ℝ :=
  (2160 - 540*z - 720*y - 270*y*z - 90*y*z^3 + 360*x - 270*x*z - 90*x*z^3 - 420*x*y + 108*x*y*z + 100*x*y*z^3 - 13*x*y*z^6)/540

private theorem positive17 (x y z : ℝ) (h : interior x y z) :
    0 < D17 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D17 x y z =
      (7/12) +
      (301/180) * (1-z) +
      (1/6) * z * (1-z) +
      (29/180) * z^2 * (1-z) +
      (4/3) * (1-y) +
      (91/180) * (1-y) * z +
      (1/180) * y * z * (1-z) +
      (1/180) * y * z^2 * (1-z) +
      (37/90) * (1-x) +
      (1/180) * (1-x) * z^2 +
      (29/180) * (1-x) * (1-y) * z^3 +
      (3/10) * x * (1-z) +
      (1/180) * x * z^2 * (1-z) +
      (26/45) * x * (1-y) +
      (1/5) * x * (1-y) * (1-z) +
      (13/540) * x * y * z^3 * (1-z) +
      (13/540) * x * y * z^4 * (1-z) +
      (13/540) * x * y * z^5 * (1-z) by
    unfold D17
    ring]
  positivity

private theorem allowed17 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D17 x y z) := by
  exact Or.inl (positive17 x y z h)

private noncomputable def D18 (x y z : ℝ) : ℝ :=
  (1620 - 540*z - 720*y - 270*y*z - 90*y*z^3 + 720*x - 270*x*z - 30*x*z^3 - 240*x*y + 108*x*y*z + 40*x*y*z^3 - 13*x*y*z^6)/540

private theorem positive18 (x y z : ℝ) (h : interior x y z) :
    0 < D18 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D18 x y z =
      (5/3) * (1-z) +
      (1/20) * z * (1-z) +
      (1/20) * z^2 * (1-z) +
      (4/3) * (1-y) +
      (37/60) * (1-y) * z +
      (7/60) * y * z * (1-z) +
      (7/60) * y * z^2 * (1-z) +
      (1/20) * (1-x) * (1-y) * z^3 +
      (7/12) * x +
      (11/36) * x * (1-z) +
      (1/180) * x * z * (1-z) +
      (1/180) * x * z^2 * (1-z) +
      (11/45) * x * (1-y) +
      (1/5) * x * (1-y) * (1-z) +
      (13/540) * x * y * z^3 * (1-z) +
      (13/540) * x * y * z^4 * (1-z) +
      (13/540) * x * y * z^5 * (1-z) by
    unfold D18
    ring]
  positivity

private theorem allowed18 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D18 x y z) := by
  exact Or.inl (positive18 x y z h)

private noncomputable def D19 (x y z : ℝ) : ℝ :=
  (2160 - 540*z - 540*y - 270*y*z - 150*y*z^3 - 360*x*z - 180*x*z^3 - 330*x*y + 144*x*y*z + 100*x*y*z^3 - 34*x*y*z^6)/540

private theorem positive19 (x y z : ℝ) (h : interior x y z) :
    0 < D19 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D19 x y z =
      (179/90) * (1-z) +
      (1/3) * z * (1-z) +
      (11/90) * z^2 * (1-z) +
      (1-y) +
      (59/90) * (1-y) * z +
      (7/45) * y * z * (1-z) +
      (7/45) * y * z^2 * (1-z) +
      (91/90) * (1-x) +
      (19/90) * (1-x) * z^2 +
      (11/90) * (1-x) * (1-y) * z^3 +
      (2/5) * x * (1-z) +
      (19/90) * x * z^2 * (1-z) +
      (31/90) * x * (1-y) +
      (4/15) * x * (1-y) * (1-z) +
      (17/270) * x * y * z^3 * (1-z) +
      (17/270) * x * y * z^4 * (1-z) +
      (17/270) * x * y * z^5 * (1-z) by
    unfold D19
    ring]
  positivity

private theorem allowed19 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D19 x y z) := by
  exact Or.inl (positive19 x y z h)

private noncomputable def D20 (x y z : ℝ) : ℝ :=
  (1620 - 540*z - 540*y - 360*y*z - 180*y*z^3 + 360*x - 270*x*z - 90*x*z^3 - 150*x*y + 144*x*y*z + 40*x*y*z^3 - 34*x*y*z^6)/540

private theorem positive20 (x y z : ℝ) (h : interior x y z) :
    0 < D20 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D20 x y z =
      (2) * (1-z) +
      (1/90) * z * (1-z) +
      (1/90) * z^2 * (1-z) +
      (1-y) +
      (89/90) * (1-y) * z +
      (29/90) * y * z * (1-z) +
      (29/90) * y * z^2 * (1-z) +
      (1/90) * (1-x) * (1-y) * z^3 +
      (7/18) * x * (1-z) +
      (7/45) * x * z * (1-z) +
      (7/45) * x * z^2 * (1-z) +
      (1/90) * x * (1-y) +
      (4/15) * x * (1-y) * (1-z) +
      (17/270) * x * y * z^3 * (1-z) +
      (17/270) * x * y * z^4 * (1-z) +
      (17/270) * x * y * z^5 * (1-z) by
    unfold D20
    ring]
  positivity

private theorem allowed20 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D20 x y z) := by
  exact Or.inl (positive20 x y z h)

private noncomputable def D21 (x y z : ℝ) : ℝ :=
  (1620 - 720*z - 540*y - 180*y*z - 180*y*z^3 + 720*x - 360*x*z - 90*x*z^3 - 90*x*y + 144*x*y*z + 20*x*y*z^3 - 29*x*y*z^6)/540

private theorem positive21 (x y z : ℝ) (h : interior x y z) :
    0 < D21 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D21 x y z =
      (2) * (1-z) +
      (1-y) +
      (7/12) * (1-y) * z +
      (1/3) * y * z * (1-z) +
      (1/3) * y * z^2 * (1-z) +
      (1/12) * (1-x) * (1-y) * z +
      (7/12) * x +
      (7/12) * x * (1-z) +
      (1/6) * x * z * (1-z) +
      (1/6) * x * z^2 * (1-z) +
      (1/6) * x * (1-y) * (1-z) +
      (1/60) * x * y * z * (1-z) +
      (1/60) * x * y * z^2 * (1-z) +
      (29/540) * x * y * z^3 * (1-z) +
      (29/540) * x * y * z^4 * (1-z) +
      (29/540) * x * y * z^5 * (1-z) by
    unfold D21
    ring]
  positivity

private theorem allowed21 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D21 x y z) := by
  exact Or.inl (positive21 x y z h)

private noncomputable def D22 (x y z : ℝ) : ℝ :=
  (2160 - 720*z - 540*y - 180*y*z - 180*y*z^3 + 360*x - 450*x*z - 180*x*z^3 - 150*x*y + 180*x*y*z + 60*x*y*z^3 - 45*x*y*z^6)/540

private theorem positive22 (x y z : ℝ) (h : interior x y z) :
    0 < D22 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D22 x y z =
      (7/12) +
      (83/36) * (1-z) +
      (1/3) * z * (1-z) +
      (1/36) * z^2 * (1-z) +
      (1-y) +
      (7/12) * (1-y) * z +
      (11/36) * y * z * (1-z) +
      (11/36) * y * z^2 * (1-z) +
      (1/9) * (1-x) +
      (11/36) * (1-x) * z^2 +
      (1/18) * (1-x) * (1-y) * z +
      (1/36) * (1-x) * (1-y) * z^3 +
      (1/2) * x * (1-z) +
      (11/36) * x * z^2 * (1-z) +
      (5/18) * x * (1-y) * (1-z) +
      (1/12) * x * y * z^3 * (1-z) +
      (1/12) * x * y * z^4 * (1-z) +
      (1/12) * x * y * z^5 * (1-z) by
    unfold D22
    ring]
  positivity

private theorem allowed22 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D22 x y z) := by
  exact Or.inl (positive22 x y z h)

private noncomputable def D23 (x y z : ℝ) : ℝ :=
  (2700 - 540*z - 540*y - 360*y*z - 180*y*z^3 - 360*x*z - 180*x*z^3 - 450*x*y + 144*x*y*z + 110*x*y*z^3 - 29*x*y*z^6)/540

private theorem positive23 (x y z : ℝ) (h : interior x y z) :
    0 < D23 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D23 x y z =
      (7/12) +
      (131/60) * (1-z) +
      (1/3) * z * (1-z) +
      (3/20) * z^2 * (1-z) +
      (1-y) +
      (17/20) * (1-y) * z +
      (11/60) * y * z * (1-z) +
      (11/60) * y * z^2 * (1-z) +
      (37/30) * (1-x) +
      (11/60) * (1-x) * z^2 +
      (3/20) * (1-x) * (1-y) * z^3 +
      (2/5) * x * (1-z) +
      (11/60) * x * z^2 * (1-z) +
      (17/30) * x * (1-y) +
      (4/15) * x * (1-y) * (1-z) +
      (29/540) * x * y * z^3 * (1-z) +
      (29/540) * x * y * z^4 * (1-z) +
      (29/540) * x * y * z^5 * (1-z) by
    unfold D23
    ring]
  positivity

private theorem allowed23 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D23 x y z) := by
  exact Or.inl (positive23 x y z h)

private noncomputable def D24 (x y z : ℝ) : ℝ :=
  (2700 - 540*z - 540*y - 360*y*z - 180*y*z^3 - 450*x*z - 210*x*z^3 - 330*x*y + 180*x*y*z + 90*x*y*z^3 - 45*x*y*z^6)/540

private theorem positive24 (x y z : ℝ) (h : interior x y z) :
    0 < D24 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D24 x y z =
      (7/12) +
      (83/36) * (1-z) +
      (7/18) * z * (1-z) +
      (1/12) * z^2 * (1-z) +
      (1-y) +
      (11/12) * (1-y) * z +
      (1/4) * y * z * (1-z) +
      (1/4) * y * z^2 * (1-z) +
      (10/9) * (1-x) +
      (11/36) * (1-x) * z^2 +
      (1/12) * (1-x) * (1-y) * z^3 +
      (1/2) * x * (1-z) +
      (11/36) * x * z^2 * (1-z) +
      (5/18) * x * (1-y) +
      (1/3) * x * (1-y) * (1-z) +
      (1/12) * x * y * z^3 * (1-z) +
      (1/12) * x * y * z^4 * (1-z) +
      (1/12) * x * y * z^5 * (1-z) by
    unfold D24
    ring]
  positivity

private theorem allowed24 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D24 x y z) := by
  exact Or.inl (positive24 x y z h)

private noncomputable def D25 (x y z : ℝ) : ℝ :=
  (2700 - 540*z - 540*y - 450*y*z - 210*y*z^3 - 360*x*z - 180*x*z^3 - 330*x*y + 180*x*y*z + 90*x*y*z^3 - 45*x*y*z^6)/540

private theorem positive25 (x y z : ℝ) (h : interior x y z) :
    0 < D25 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D25 x y z =
      (7/12) +
      (89/36) * (1-z) +
      (1/3) * z * (1-z) +
      (1/12) * z^2 * (1-z) +
      (1-y) +
      (41/36) * (1-y) * z +
      (11/36) * y * z * (1-z) +
      (11/36) * y * z^2 * (1-z) +
      (17/18) * (1-x) +
      (1/4) * (1-x) * z^2 +
      (1/12) * (1-x) * (1-y) * z^3 +
      (1/3) * x * (1-z) +
      (1/4) * x * z^2 * (1-z) +
      (5/18) * x * (1-y) +
      (1/3) * x * (1-y) * (1-z) +
      (1/12) * x * y * z^3 * (1-z) +
      (1/12) * x * y * z^4 * (1-z) +
      (1/12) * x * y * z^5 * (1-z) by
    unfold D25
    ring]
  positivity

private theorem allowed25 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D25 x y z) := by
  exact Or.inl (positive25 x y z h)

private noncomputable def D26 (x y z : ℝ) : ℝ :=
  (1620 - 540*z + 720*y - 270*y*z - 30*y*z^3 - 720*x - 270*x*z - 90*x*z^3 - 240*x*y + 108*x*y*z + 40*x*y*z^3 - 13*x*y*z^6)/540

private theorem positive26 (x y z : ℝ) (h : interior x y z) :
    0 < D26 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D26 x y z =
      (7/6) * (1-z) +
      (1/6) * z * (1-z) +
      (1/20) * z^2 * (1-z) +
      (7/12) * y +
      (91/180) * y * (1-z) +
      (1/180) * y * z * (1-z) +
      (1/180) * y * z^2 * (1-z) +
      (11/6) * (1-x) +
      (7/60) * (1-x) * z^2 +
      (1/20) * (1-x) * (1-y) * z^3 +
      (11/45) * (1-x) * y +
      (3/10) * x * (1-z) +
      (7/60) * x * z^2 * (1-z) +
      (1/5) * x * (1-y) * (1-z) +
      (13/540) * x * y * z^3 * (1-z) +
      (13/540) * x * y * z^4 * (1-z) +
      (13/540) * x * y * z^5 * (1-z) by
    unfold D26
    ring]
  positivity

private theorem allowed26 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D26 x y z) := by
  exact Or.inl (positive26 x y z h)

private noncomputable def D27 (x y z : ℝ) : ℝ :=
  (2160 - 540*z + 360*y - 270*y*z - 90*y*z^3 - 720*x - 270*x*z - 90*x*z^3 - 420*x*y + 108*x*y*z + 100*x*y*z^3 - 13*x*y*z^6)/540

private theorem positive27 (x y z : ℝ) (h : interior x y z) :
    0 < D27 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D27 x y z =
      (7/12) +
      (7/6) * (1-z) +
      (1/6) * z * (1-z) +
      (29/180) * z^2 * (1-z) +
      (91/180) * y * (1-z) +
      (1/180) * y * z * (1-z) +
      (1/180) * y * z^2 * (1-z) +
      (9/4) * (1-x) +
      (1/180) * (1-x) * z^2 +
      (29/180) * (1-x) * (1-y) * z^3 +
      (29/180) * (1-x) * y +
      (3/10) * x * (1-z) +
      (1/180) * x * z^2 * (1-z) +
      (5/12) * x * (1-y) +
      (1/5) * x * (1-y) * (1-z) +
      (13/540) * x * y * z^3 * (1-z) +
      (13/540) * x * y * z^4 * (1-z) +
      (13/540) * x * y * z^5 * (1-z) by
    unfold D27
    ring]
  positivity

private theorem allowed27 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D27 x y z) := by
  exact Or.inl (positive27 x y z h)

private noncomputable def D28 (x y z : ℝ) : ℝ :=
  (1620 - 540*z + 360*y - 270*y*z - 90*y*z^3 - 540*x - 360*x*z - 180*x*z^3 - 150*x*y + 144*x*y*z + 40*x*y*z^3 - 34*x*y*z^6)/540

private theorem positive28 (x y z : ℝ) (h : interior x y z) :
    0 < D28 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D28 x y z =
      (4/3) * (1-z) +
      (1/3) * z * (1-z) +
      (1/90) * z^2 * (1-z) +
      (59/90) * y * (1-z) +
      (7/45) * y * z * (1-z) +
      (7/45) * y * z^2 * (1-z) +
      (5/3) * (1-x) +
      (29/90) * (1-x) * z^2 +
      (1/90) * (1-x) * (1-y) * z^3 +
      (1/90) * (1-x) * y +
      (2/5) * x * (1-z) +
      (29/90) * x * z^2 * (1-z) +
      (4/15) * x * (1-y) * (1-z) +
      (17/270) * x * y * z^3 * (1-z) +
      (17/270) * x * y * z^4 * (1-z) +
      (17/270) * x * y * z^5 * (1-z) by
    unfold D28
    ring]
  positivity

private theorem allowed28 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D28 x y z) := by
  exact Or.inl (positive28 x y z h)

private noncomputable def D29 (x y z : ℝ) : ℝ :=
  (2160 - 540*z - 360*y*z - 180*y*z^3 - 540*x - 270*x*z - 150*x*z^3 - 330*x*y + 144*x*y*z + 100*x*y*z^3 - 34*x*y*z^6)/540

private theorem positive29 (x y z : ℝ) (h : interior x y z) :
    0 < D29 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D29 x y z =
      (97/45) * (1-z) +
      (5/18) * z * (1-z) +
      (11/90) * z^2 * (1-z) +
      (79/90) * (1-y) * z +
      (19/90) * y * z * (1-z) +
      (19/90) * y * z^2 * (1-z) +
      (83/45) * (1-x) +
      (7/45) * (1-x) * z^2 +
      (11/90) * (1-x) * (1-y) * z^3 +
      (7/30) * x * (1-z) +
      (7/45) * x * z^2 * (1-z) +
      (31/90) * x * (1-y) +
      (4/15) * x * (1-y) * (1-z) +
      (17/270) * x * y * z^3 * (1-z) +
      (17/270) * x * y * z^4 * (1-z) +
      (17/270) * x * y * z^5 * (1-z) by
    unfold D29
    ring]
  positivity

private theorem allowed29 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D29 x y z) := by
  exact Or.inl (positive29 x y z h)

private noncomputable def D30 (x y z : ℝ) : ℝ :=
  (2700 - 540*z - 360*y*z - 180*y*z^3 - 540*x - 360*x*z - 180*x*z^3 - 450*x*y + 144*x*y*z + 110*x*y*z^3 - 29*x*y*z^6)/540

private theorem positive30 (x y z : ℝ) (h : interior x y z) :
    0 < D30 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D30 x y z =
      (7/12) +
      (131/60) * (1-z) +
      (1/3) * z * (1-z) +
      (3/20) * z^2 * (1-z) +
      (17/20) * (1-y) * z +
      (11/60) * y * z * (1-z) +
      (11/60) * y * z^2 * (1-z) +
      (67/30) * (1-x) +
      (11/60) * (1-x) * z^2 +
      (3/20) * (1-x) * (1-y) * z^3 +
      (2/5) * x * (1-z) +
      (11/60) * x * z^2 * (1-z) +
      (17/30) * x * (1-y) +
      (4/15) * x * (1-y) * (1-z) +
      (29/540) * x * y * z^3 * (1-z) +
      (29/540) * x * y * z^4 * (1-z) +
      (29/540) * x * y * z^5 * (1-z) by
    unfold D30
    ring]
  positivity

private theorem allowed30 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D30 x y z) := by
  exact Or.inl (positive30 x y z h)

private noncomputable def D31 (x y z : ℝ) : ℝ :=
  (2700 - 540*z - 360*y*z - 180*y*z^3 - 540*x - 450*x*z - 210*x*z^3 - 330*x*y + 180*x*y*z + 90*x*y*z^3 - 45*x*y*z^6)/540

private theorem positive31 (x y z : ℝ) (h : interior x y z) :
    0 < D31 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D31 x y z =
      (7/12) +
      (83/36) * (1-z) +
      (7/18) * z * (1-z) +
      (1/12) * z^2 * (1-z) +
      (11/12) * (1-y) * z +
      (1/4) * y * z * (1-z) +
      (1/4) * y * z^2 * (1-z) +
      (19/9) * (1-x) +
      (11/36) * (1-x) * z^2 +
      (1/12) * (1-x) * (1-y) * z^3 +
      (1/2) * x * (1-z) +
      (11/36) * x * z^2 * (1-z) +
      (5/18) * x * (1-y) +
      (1/3) * x * (1-y) * (1-z) +
      (1/12) * x * y * z^3 * (1-z) +
      (1/12) * x * y * z^4 * (1-z) +
      (1/12) * x * y * z^5 * (1-z) by
    unfold D31
    ring]
  positivity

private theorem allowed31 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D31 x y z) := by
  exact Or.inl (positive31 x y z h)

private noncomputable def D32 (x y z : ℝ) : ℝ :=
  (2700 - 540*z - 450*y*z - 210*y*z^3 - 540*x - 360*x*z - 180*x*z^3 - 330*x*y + 180*x*y*z + 90*x*y*z^3 - 45*x*y*z^6)/540

private theorem positive32 (x y z : ℝ) (h : interior x y z) :
    0 < D32 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D32 x y z =
      (7/12) +
      (89/36) * (1-z) +
      (1/3) * z * (1-z) +
      (1/12) * z^2 * (1-z) +
      (41/36) * (1-y) * z +
      (11/36) * y * z * (1-z) +
      (11/36) * y * z^2 * (1-z) +
      (35/18) * (1-x) +
      (1/4) * (1-x) * z^2 +
      (1/12) * (1-x) * (1-y) * z^3 +
      (1/3) * x * (1-z) +
      (1/4) * x * z^2 * (1-z) +
      (5/18) * x * (1-y) +
      (1/3) * x * (1-y) * (1-z) +
      (1/12) * x * y * z^3 * (1-z) +
      (1/12) * x * y * z^4 * (1-z) +
      (1/12) * x * y * z^5 * (1-z) by
    unfold D32
    ring]
  positivity

private theorem allowed32 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D32 x y z) := by
  exact Or.inl (positive32 x y z h)

private noncomputable def D33 (x y z : ℝ) : ℝ :=
  (1620 - 720*z + 720*y - 360*y*z - 90*y*z^3 - 540*x - 180*x*z - 180*x*z^3 - 90*x*y + 144*x*y*z + 20*x*y*z^3 - 29*x*y*z^6)/540

private theorem positive33 (x y z : ℝ) (h : interior x y z) :
    0 < D33 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D33 x y z =
      (7/4) * (1-z) +
      (1/3) * z * (1-z) +
      (7/12) * y +
      (3/4) * y * (1-z) +
      (1/6) * y * z * (1-z) +
      (1/6) * y * z^2 * (1-z) +
      (5/4) * (1-x) +
      (1/3) * (1-x) * z^2 +
      (1/12) * (1-x) * (1-y) * z +
      (1/12) * x * (1-z) +
      (1/3) * x * z^2 * (1-z) +
      (1/6) * x * (1-y) * (1-z) +
      (1/60) * x * y * z * (1-z) +
      (1/60) * x * y * z^2 * (1-z) +
      (29/540) * x * y * z^3 * (1-z) +
      (29/540) * x * y * z^4 * (1-z) +
      (29/540) * x * y * z^5 * (1-z) by
    unfold D33
    ring]
  positivity

private theorem allowed33 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D33 x y z) := by
  exact Or.inl (positive33 x y z h)

private noncomputable def D34 (x y z : ℝ) : ℝ :=
  (2160 - 720*z + 360*y - 450*y*z - 180*y*z^3 - 540*x - 180*x*z - 180*x*z^3 - 150*x*y + 180*x*y*z + 60*x*y*z^3 - 45*x*y*z^6)/540

private theorem positive34 (x y z : ℝ) (h : interior x y z) :
    0 < D34 x y z := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := h
  have a := sub_pos.mpr hx'
  have b := sub_pos.mpr hy'
  have c := sub_pos.mpr hz'
  rw [show D34 x y z =
      (7/12) +
      (77/36) * (1-z) +
      (1/3) * z * (1-z) +
      (1/36) * z^2 * (1-z) +
      (5/12) * (1-y) * z +
      (2/3) * y * (1-z) +
      (11/36) * y * z * (1-z) +
      (11/36) * y * z^2 * (1-z) +
      (23/18) * (1-x) +
      (11/36) * (1-x) * z^2 +
      (1/18) * (1-x) * (1-y) * z +
      (1/36) * (1-x) * (1-y) * z^3 +
      (11/36) * x * z^2 * (1-z) +
      (5/18) * x * (1-y) * (1-z) +
      (1/12) * x * y * z^3 * (1-z) +
      (1/12) * x * y * z^4 * (1-z) +
      (1/12) * x * y * z^5 * (1-z) by
    unfold D34
    ring]
  positivity

private theorem allowed34 (x y z : ℝ) (h : interior x y z) :
    permitted x y z (D34 x y z) := by
  exact Or.inl (positive34 x y z h)

private theorem gap_from_weights (x y z : ℝ) (t : Tree) :
    gap x y z t = score (weight x y z) t - score (weight x y z) reference := by
  rw [gap, expected_score, expected_score]
  rfl

private theorem gap_r31_0 (x y z : ℝ) :
    gap x y z r31_0 = withinCore x y z := by
  have h (w : ℕ → ℝ) : score w r31_0 - score w reference =
      (w 31 + ((w 30 + ((w 28 + ((w 24 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight24, weight28, weight30]
  unfold withinCore
  ring

private theorem gap_r31_1 (x y z : ℝ) :
    gap x y z r31_1 = D1 x y z := by
  have h (w : ℕ → ℝ) : score w r31_1 - score w reference =
      (w 31 + ((w 30 + ((w 28 + ((w 12 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight12, weight24, weight28, weight30]
  unfold D1
  ring

private theorem gap_r31_2 (x y z : ℝ) :
    gap x y z r31_2 = D1 x y z := by
  have h (w : ℕ → ℝ) : score w r31_2 - score w reference =
      (w 31 + ((w 30 + ((w 28 + ((w 20 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight20, weight24, weight28, weight30]
  unfold D1
  ring

private theorem gap_r31_4 (x y z : ℝ) :
    gap x y z r31_4 = D3 x y z := by
  have h (w : ℕ → ℝ) : score w r31_4 - score w reference =
      (w 31 + ((w 30 + ((w 10 + (0 + 0)) + (w 20 + (0 + 0)))) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight10, weight20, weight24, weight30]
  unfold D3
  ring

private theorem gap_r31_5 (x y z : ℝ) :
    gap x y z r31_5 = D3 x y z := by
  have h (w : ℕ → ℝ) : score w r31_5 - score w reference =
      (w 31 + ((w 30 + ((w 18 + (0 + 0)) + (w 12 + (0 + 0)))) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight12, weight18, weight24, weight30]
  unfold D3
  ring

private theorem gap_r31_6 (x y z : ℝ) :
    gap x y z r31_6 = D4 x y z := by
  have h (w : ℕ → ℝ) : score w r31_6 - score w reference =
      (w 31 + ((w 30 + ((w 14 + ((w 12 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight12, weight14, weight24, weight30]
  unfold D4
  ring

private theorem gap_r31_7 (x y z : ℝ) :
    gap x y z r31_7 = withinCore y x z := by
  have h (w : ℕ → ℝ) : score w r31_7 - score w reference =
      (w 31 + ((w 30 + ((w 14 + ((w 6 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight14, weight24, weight30]
  unfold withinCore
  ring

private theorem gap_r31_8 (x y z : ℝ) :
    gap x y z r31_8 = D4 x y z := by
  have h (w : ℕ → ℝ) : score w r31_8 - score w reference =
      (w 31 + ((w 30 + ((w 14 + ((w 10 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight10, weight14, weight24, weight30]
  unfold D4
  ring

private theorem gap_r31_9 (x y z : ℝ) :
    gap x y z r31_9 = D4 x y z := by
  have h (w : ℕ → ℝ) : score w r31_9 - score w reference =
      (w 31 + ((w 30 + ((w 22 + ((w 20 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight20, weight22, weight24, weight30]
  unfold D4
  ring

private theorem gap_r31_10 (x y z : ℝ) :
    gap x y z r31_10 = withinCore y x z := by
  have h (w : ℕ → ℝ) : score w r31_10 - score w reference =
      (w 31 + ((w 30 + ((w 22 + ((w 6 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight22, weight24, weight30]
  unfold withinCore
  ring

private theorem gap_r31_11 (x y z : ℝ) :
    gap x y z r31_11 = D4 x y z := by
  have h (w : ℕ → ℝ) : score w r31_11 - score w reference =
      (w 31 + ((w 30 + ((w 22 + ((w 18 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight18, weight22, weight24, weight30]
  unfold D4
  ring

private theorem gap_r31_12 (x y z : ℝ) :
    gap x y z r31_12 = withinCore x y z := by
  have h (w : ℕ → ℝ) : score w r31_12 - score w reference =
      (w 31 + ((w 30 + ((w 26 + ((w 24 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight24, weight26, weight30]
  unfold withinCore
  ring

private theorem gap_r31_13 (x y z : ℝ) :
    gap x y z r31_13 = D1 x y z := by
  have h (w : ℕ → ℝ) : score w r31_13 - score w reference =
      (w 31 + ((w 30 + ((w 26 + ((w 10 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight10, weight24, weight26, weight30]
  unfold D1
  ring

private theorem gap_r31_14 (x y z : ℝ) :
    gap x y z r31_14 = D1 x y z := by
  have h (w : ℕ → ℝ) : score w r31_14 - score w reference =
      (w 31 + ((w 30 + ((w 26 + ((w 18 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight18, weight24, weight26, weight30]
  unfold D1
  ring

private theorem gap_r31_15 (x y z : ℝ) :
    gap x y z r31_15 = remote y x z := by
  have h (w : ℕ → ℝ) : score w r31_15 - score w reference =
      (w 31 + ((w 28 + ((w 24 + (0 + 0)) + 0)) + (w 3 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight3, weight6, weight24, weight28, weight30]
  unfold remote
  ring

private theorem gap_r31_16 (x y z : ℝ) :
    gap x y z r31_16 = D7 x y z := by
  have h (w : ℕ → ℝ) : score w r31_16 - score w reference =
      (w 31 + ((w 28 + ((w 12 + (0 + 0)) + 0)) + (w 3 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight3, weight6, weight12, weight24, weight28, weight30]
  unfold D7
  ring

private theorem gap_r31_17 (x y z : ℝ) :
    gap x y z r31_17 = D7 x y z := by
  have h (w : ℕ → ℝ) : score w r31_17 - score w reference =
      (w 31 + ((w 28 + ((w 20 + (0 + 0)) + 0)) + (w 3 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight3, weight6, weight20, weight24, weight28, weight30]
  unfold D7
  ring

private theorem gap_r31_18 (x y z : ℝ) :
    gap x y z r31_18 = remote y x z := by
  have h (w : ℕ → ℝ) : score w r31_18 - score w reference =
      (w 31 + ((w 26 + ((w 24 + (0 + 0)) + 0)) + (w 5 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight5, weight6, weight24, weight26, weight30]
  unfold remote
  ring

private theorem gap_r31_19 (x y z : ℝ) :
    gap x y z r31_19 = D7 x y z := by
  have h (w : ℕ → ℝ) : score w r31_19 - score w reference =
      (w 31 + ((w 26 + ((w 10 + (0 + 0)) + 0)) + (w 5 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight5, weight6, weight10, weight24, weight26, weight30]
  unfold D7
  ring

private theorem gap_r31_20 (x y z : ℝ) :
    gap x y z r31_20 = D7 x y z := by
  have h (w : ℕ → ℝ) : score w r31_20 - score w reference =
      (w 31 + ((w 26 + ((w 18 + (0 + 0)) + 0)) + (w 5 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight5, weight6, weight18, weight24, weight26, weight30]
  unfold D7
  ring

private theorem gap_r31_21 (x y z : ℝ) :
    gap x y z r31_21 = D8 x y z := by
  have h (w : ℕ → ℝ) : score w r31_21 - score w reference =
      (w 31 + ((w 22 + ((w 20 + (0 + 0)) + 0)) + (w 9 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight9, weight20, weight22, weight24, weight30]
  unfold D8
  ring

private theorem gap_r31_22 (x y z : ℝ) :
    gap x y z r31_22 = remote x y z := by
  have h (w : ℕ → ℝ) : score w r31_22 - score w reference =
      (w 31 + ((w 22 + ((w 6 + (0 + 0)) + 0)) + (w 9 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight9, weight22, weight24, weight30]
  unfold remote
  ring

private theorem gap_r31_23 (x y z : ℝ) :
    gap x y z r31_23 = D8 x y z := by
  have h (w : ℕ → ℝ) : score w r31_23 - score w reference =
      (w 31 + ((w 22 + ((w 18 + (0 + 0)) + 0)) + (w 9 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight9, weight18, weight22, weight24, weight30]
  unfold D8
  ring

private theorem gap_r31_24 (x y z : ℝ) :
    gap x y z r31_24 = D8 x y z := by
  have h (w : ℕ → ℝ) : score w r31_24 - score w reference =
      (w 31 + ((w 14 + ((w 12 + (0 + 0)) + 0)) + (w 17 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight12, weight14, weight17, weight24, weight30]
  unfold D8
  ring

private theorem gap_r31_25 (x y z : ℝ) :
    gap x y z r31_25 = remote x y z := by
  have h (w : ℕ → ℝ) : score w r31_25 - score w reference =
      (w 31 + ((w 14 + ((w 6 + (0 + 0)) + 0)) + (w 17 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight14, weight17, weight24, weight30]
  unfold remote
  ring

private theorem gap_r31_26 (x y z : ℝ) :
    gap x y z r31_26 = D8 x y z := by
  have h (w : ℕ → ℝ) : score w r31_26 - score w reference =
      (w 31 + ((w 14 + ((w 10 + (0 + 0)) + 0)) + (w 17 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight10, weight14, weight17, weight24, weight30]
  unfold D8
  ring

private theorem gap_r31_27 (x y z : ℝ) :
    gap x y z r31_27 = adjacent x y z := by
  have h (w : ℕ → ℝ) : score w r31_27 - score w reference =
      (w 31 + ((w 7 + ((w 6 + (0 + 0)) + 0)) + (w 24 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight7, weight24, weight30]
  unfold adjacent
  ring

private theorem gap_r31_28 (x y z : ℝ) :
    gap x y z r31_28 = D11 x y z := by
  have h (w : ℕ → ℝ) : score w r31_28 - score w reference =
      (w 31 + ((w 7 + ((w 3 + (0 + 0)) + 0)) + (w 24 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight3, weight6, weight7, weight24, weight30]
  unfold D11
  ring

private theorem gap_r31_29 (x y z : ℝ) :
    gap x y z r31_29 = D11 x y z := by
  have h (w : ℕ → ℝ) : score w r31_29 - score w reference =
      (w 31 + ((w 7 + ((w 5 + (0 + 0)) + 0)) + (w 24 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight5, weight6, weight7, weight24, weight30]
  unfold D11
  ring

private theorem gap_r31_30 (x y z : ℝ) :
    gap x y z r31_30 = D12 x y z := by
  have h (w : ℕ → ℝ) : score w r31_30 - score w reference =
      (w 31 + ((w 11 + ((w 10 + (0 + 0)) + 0)) + (w 20 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight10, weight11, weight20, weight24, weight30]
  unfold D12
  ring

private theorem gap_r31_31 (x y z : ℝ) :
    gap x y z r31_31 = D13 x y z := by
  have h (w : ℕ → ℝ) : score w r31_31 - score w reference =
      (w 31 + ((w 11 + ((w 3 + (0 + 0)) + 0)) + (w 20 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight3, weight6, weight11, weight20, weight24, weight30]
  unfold D13
  ring

private theorem gap_r31_32 (x y z : ℝ) :
    gap x y z r31_32 = D14 x y z := by
  have h (w : ℕ → ℝ) : score w r31_32 - score w reference =
      (w 31 + ((w 11 + ((w 9 + (0 + 0)) + 0)) + (w 20 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight9, weight11, weight20, weight24, weight30]
  unfold D14
  ring

private theorem gap_r31_33 (x y z : ℝ) :
    gap x y z r31_33 = D12 x y z := by
  have h (w : ℕ → ℝ) : score w r31_33 - score w reference =
      (w 31 + ((w 19 + ((w 18 + (0 + 0)) + 0)) + (w 12 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight12, weight18, weight19, weight24, weight30]
  unfold D12
  ring

private theorem gap_r31_34 (x y z : ℝ) :
    gap x y z r31_34 = D13 x y z := by
  have h (w : ℕ → ℝ) : score w r31_34 - score w reference =
      (w 31 + ((w 19 + ((w 3 + (0 + 0)) + 0)) + (w 12 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight3, weight6, weight12, weight19, weight24, weight30]
  unfold D13
  ring

private theorem gap_r31_35 (x y z : ℝ) :
    gap x y z r31_35 = D14 x y z := by
  have h (w : ℕ → ℝ) : score w r31_35 - score w reference =
      (w 31 + ((w 19 + ((w 17 + (0 + 0)) + 0)) + (w 12 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight12, weight17, weight19, weight24, weight30]
  unfold D14
  ring

private theorem gap_r31_36 (x y z : ℝ) :
    gap x y z r31_36 = D12 x y z := by
  have h (w : ℕ → ℝ) : score w r31_36 - score w reference =
      (w 31 + ((w 13 + ((w 12 + (0 + 0)) + 0)) + (w 18 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight12, weight13, weight18, weight24, weight30]
  unfold D12
  ring

private theorem gap_r31_37 (x y z : ℝ) :
    gap x y z r31_37 = D13 x y z := by
  have h (w : ℕ → ℝ) : score w r31_37 - score w reference =
      (w 31 + ((w 13 + ((w 5 + (0 + 0)) + 0)) + (w 18 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight5, weight6, weight13, weight18, weight24, weight30]
  unfold D13
  ring

private theorem gap_r31_38 (x y z : ℝ) :
    gap x y z r31_38 = D14 x y z := by
  have h (w : ℕ → ℝ) : score w r31_38 - score w reference =
      (w 31 + ((w 13 + ((w 9 + (0 + 0)) + 0)) + (w 18 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight9, weight13, weight18, weight24, weight30]
  unfold D14
  ring

private theorem gap_r31_39 (x y z : ℝ) :
    gap x y z r31_39 = D12 x y z := by
  have h (w : ℕ → ℝ) : score w r31_39 - score w reference =
      (w 31 + ((w 21 + ((w 20 + (0 + 0)) + 0)) + (w 10 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight10, weight20, weight21, weight24, weight30]
  unfold D12
  ring

private theorem gap_r31_40 (x y z : ℝ) :
    gap x y z r31_40 = D13 x y z := by
  have h (w : ℕ → ℝ) : score w r31_40 - score w reference =
      (w 31 + ((w 21 + ((w 5 + (0 + 0)) + 0)) + (w 10 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight5, weight6, weight10, weight21, weight24, weight30]
  unfold D13
  ring

private theorem gap_r31_41 (x y z : ℝ) :
    gap x y z r31_41 = D14 x y z := by
  have h (w : ℕ → ℝ) : score w r31_41 - score w reference =
      (w 31 + ((w 21 + ((w 17 + (0 + 0)) + 0)) + (w 10 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight10, weight17, weight21, weight24, weight30]
  unfold D14
  ring

private theorem gap_r31_42 (x y z : ℝ) :
    gap x y z r31_42 = adjacent y x z := by
  have h (w : ℕ → ℝ) : score w r31_42 - score w reference =
      (w 31 + ((w 25 + ((w 24 + (0 + 0)) + 0)) + (w 6 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight24, weight25, weight30]
  unfold adjacent
  ring

private theorem gap_r31_43 (x y z : ℝ) :
    gap x y z r31_43 = D16 x y z := by
  have h (w : ℕ → ℝ) : score w r31_43 - score w reference =
      (w 31 + ((w 25 + ((w 9 + (0 + 0)) + 0)) + (w 6 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight9, weight24, weight25, weight30]
  unfold D16
  ring

private theorem gap_r31_44 (x y z : ℝ) :
    gap x y z r31_44 = D16 x y z := by
  have h (w : ℕ → ℝ) : score w r31_44 - score w reference =
      (w 31 + ((w 25 + ((w 17 + (0 + 0)) + 0)) + (w 6 + (0 + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight17, weight24, weight25, weight30]
  unfold D16
  ring

private theorem gap_r31_45 (x y z : ℝ) :
    gap x y z r31_45 = D17 x y z := by
  have h (w : ℕ → ℝ) : score w r31_45 - score w reference =
      (w 31 + ((w 15 + ((w 14 + ((w 12 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight12, weight14, weight15, weight24, weight30]
  unfold D17
  ring

private theorem gap_r31_46 (x y z : ℝ) :
    gap x y z r31_46 = D18 x y z := by
  have h (w : ℕ → ℝ) : score w r31_46 - score w reference =
      (w 31 + ((w 15 + ((w 14 + ((w 6 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight14, weight15, weight24, weight30]
  unfold D18
  ring

private theorem gap_r31_47 (x y z : ℝ) :
    gap x y z r31_47 = D17 x y z := by
  have h (w : ℕ → ℝ) : score w r31_47 - score w reference =
      (w 31 + ((w 15 + ((w 14 + ((w 10 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight10, weight14, weight15, weight24, weight30]
  unfold D17
  ring

private theorem gap_r31_48 (x y z : ℝ) :
    gap x y z r31_48 = D19 x y z := by
  have h (w : ℕ → ℝ) : score w r31_48 - score w reference =
      (w 31 + ((w 15 + ((w 3 + (0 + 0)) + (w 12 + (0 + 0)))) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight3, weight6, weight12, weight15, weight24, weight30]
  unfold D19
  ring

private theorem gap_r31_49 (x y z : ℝ) :
    gap x y z r31_49 = D19 x y z := by
  have h (w : ℕ → ℝ) : score w r31_49 - score w reference =
      (w 31 + ((w 15 + ((w 5 + (0 + 0)) + (w 10 + (0 + 0)))) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight5, weight6, weight10, weight15, weight24, weight30]
  unfold D19
  ring

private theorem gap_r31_50 (x y z : ℝ) :
    gap x y z r31_50 = D20 x y z := by
  have h (w : ℕ → ℝ) : score w r31_50 - score w reference =
      (w 31 + ((w 15 + ((w 9 + (0 + 0)) + (w 6 + (0 + 0)))) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight9, weight15, weight24, weight30]
  unfold D20
  ring

private theorem gap_r31_51 (x y z : ℝ) :
    gap x y z r31_51 = D21 x y z := by
  have h (w : ℕ → ℝ) : score w r31_51 - score w reference =
      (w 31 + ((w 15 + ((w 7 + ((w 6 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight7, weight15, weight24, weight30]
  unfold D21
  ring

private theorem gap_r31_52 (x y z : ℝ) :
    gap x y z r31_52 = D22 x y z := by
  have h (w : ℕ → ℝ) : score w r31_52 - score w reference =
      (w 31 + ((w 15 + ((w 7 + ((w 3 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight3, weight6, weight7, weight15, weight24, weight30]
  unfold D22
  ring

private theorem gap_r31_53 (x y z : ℝ) :
    gap x y z r31_53 = D22 x y z := by
  have h (w : ℕ → ℝ) : score w r31_53 - score w reference =
      (w 31 + ((w 15 + ((w 7 + ((w 5 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight5, weight6, weight7, weight15, weight24, weight30]
  unfold D22
  ring

private theorem gap_r31_54 (x y z : ℝ) :
    gap x y z r31_54 = D23 x y z := by
  have h (w : ℕ → ℝ) : score w r31_54 - score w reference =
      (w 31 + ((w 15 + ((w 11 + ((w 10 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight10, weight11, weight15, weight24, weight30]
  unfold D23
  ring

private theorem gap_r31_55 (x y z : ℝ) :
    gap x y z r31_55 = D24 x y z := by
  have h (w : ℕ → ℝ) : score w r31_55 - score w reference =
      (w 31 + ((w 15 + ((w 11 + ((w 3 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight3, weight6, weight11, weight15, weight24, weight30]
  unfold D24
  ring

private theorem gap_r31_56 (x y z : ℝ) :
    gap x y z r31_56 = D25 x y z := by
  have h (w : ℕ → ℝ) : score w r31_56 - score w reference =
      (w 31 + ((w 15 + ((w 11 + ((w 9 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight9, weight11, weight15, weight24, weight30]
  unfold D25
  ring

private theorem gap_r31_57 (x y z : ℝ) :
    gap x y z r31_57 = D23 x y z := by
  have h (w : ℕ → ℝ) : score w r31_57 - score w reference =
      (w 31 + ((w 15 + ((w 13 + ((w 12 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight12, weight13, weight15, weight24, weight30]
  unfold D23
  ring

private theorem gap_r31_58 (x y z : ℝ) :
    gap x y z r31_58 = D24 x y z := by
  have h (w : ℕ → ℝ) : score w r31_58 - score w reference =
      (w 31 + ((w 15 + ((w 13 + ((w 5 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight5, weight6, weight13, weight15, weight24, weight30]
  unfold D24
  ring

private theorem gap_r31_59 (x y z : ℝ) :
    gap x y z r31_59 = D25 x y z := by
  have h (w : ℕ → ℝ) : score w r31_59 - score w reference =
      (w 31 + ((w 15 + ((w 13 + ((w 9 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight9, weight13, weight15, weight24, weight30]
  unfold D25
  ring

private theorem gap_r31_60 (x y z : ℝ) :
    gap x y z r31_60 = D17 x y z := by
  have h (w : ℕ → ℝ) : score w r31_60 - score w reference =
      (w 31 + ((w 23 + ((w 22 + ((w 20 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight20, weight22, weight23, weight24, weight30]
  unfold D17
  ring

private theorem gap_r31_61 (x y z : ℝ) :
    gap x y z r31_61 = D18 x y z := by
  have h (w : ℕ → ℝ) : score w r31_61 - score w reference =
      (w 31 + ((w 23 + ((w 22 + ((w 6 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight22, weight23, weight24, weight30]
  unfold D18
  ring

private theorem gap_r31_62 (x y z : ℝ) :
    gap x y z r31_62 = D17 x y z := by
  have h (w : ℕ → ℝ) : score w r31_62 - score w reference =
      (w 31 + ((w 23 + ((w 22 + ((w 18 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight18, weight22, weight23, weight24, weight30]
  unfold D17
  ring

private theorem gap_r31_63 (x y z : ℝ) :
    gap x y z r31_63 = D19 x y z := by
  have h (w : ℕ → ℝ) : score w r31_63 - score w reference =
      (w 31 + ((w 23 + ((w 3 + (0 + 0)) + (w 20 + (0 + 0)))) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight3, weight6, weight20, weight23, weight24, weight30]
  unfold D19
  ring

private theorem gap_r31_64 (x y z : ℝ) :
    gap x y z r31_64 = D19 x y z := by
  have h (w : ℕ → ℝ) : score w r31_64 - score w reference =
      (w 31 + ((w 23 + ((w 5 + (0 + 0)) + (w 18 + (0 + 0)))) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight5, weight6, weight18, weight23, weight24, weight30]
  unfold D19
  ring

private theorem gap_r31_65 (x y z : ℝ) :
    gap x y z r31_65 = D20 x y z := by
  have h (w : ℕ → ℝ) : score w r31_65 - score w reference =
      (w 31 + ((w 23 + ((w 17 + (0 + 0)) + (w 6 + (0 + 0)))) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight17, weight23, weight24, weight30]
  unfold D20
  ring

private theorem gap_r31_66 (x y z : ℝ) :
    gap x y z r31_66 = D21 x y z := by
  have h (w : ℕ → ℝ) : score w r31_66 - score w reference =
      (w 31 + ((w 23 + ((w 7 + ((w 6 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight7, weight23, weight24, weight30]
  unfold D21
  ring

private theorem gap_r31_67 (x y z : ℝ) :
    gap x y z r31_67 = D22 x y z := by
  have h (w : ℕ → ℝ) : score w r31_67 - score w reference =
      (w 31 + ((w 23 + ((w 7 + ((w 3 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight3, weight6, weight7, weight23, weight24, weight30]
  unfold D22
  ring

private theorem gap_r31_68 (x y z : ℝ) :
    gap x y z r31_68 = D22 x y z := by
  have h (w : ℕ → ℝ) : score w r31_68 - score w reference =
      (w 31 + ((w 23 + ((w 7 + ((w 5 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight5, weight6, weight7, weight23, weight24, weight30]
  unfold D22
  ring

private theorem gap_r31_69 (x y z : ℝ) :
    gap x y z r31_69 = D23 x y z := by
  have h (w : ℕ → ℝ) : score w r31_69 - score w reference =
      (w 31 + ((w 23 + ((w 19 + ((w 18 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight18, weight19, weight23, weight24, weight30]
  unfold D23
  ring

private theorem gap_r31_70 (x y z : ℝ) :
    gap x y z r31_70 = D24 x y z := by
  have h (w : ℕ → ℝ) : score w r31_70 - score w reference =
      (w 31 + ((w 23 + ((w 19 + ((w 3 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight3, weight6, weight19, weight23, weight24, weight30]
  unfold D24
  ring

private theorem gap_r31_71 (x y z : ℝ) :
    gap x y z r31_71 = D25 x y z := by
  have h (w : ℕ → ℝ) : score w r31_71 - score w reference =
      (w 31 + ((w 23 + ((w 19 + ((w 17 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight17, weight19, weight23, weight24, weight30]
  unfold D25
  ring

private theorem gap_r31_72 (x y z : ℝ) :
    gap x y z r31_72 = D23 x y z := by
  have h (w : ℕ → ℝ) : score w r31_72 - score w reference =
      (w 31 + ((w 23 + ((w 21 + ((w 20 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight20, weight21, weight23, weight24, weight30]
  unfold D23
  ring

private theorem gap_r31_73 (x y z : ℝ) :
    gap x y z r31_73 = D24 x y z := by
  have h (w : ℕ → ℝ) : score w r31_73 - score w reference =
      (w 31 + ((w 23 + ((w 21 + ((w 5 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight5, weight6, weight21, weight23, weight24, weight30]
  unfold D24
  ring

private theorem gap_r31_74 (x y z : ℝ) :
    gap x y z r31_74 = D25 x y z := by
  have h (w : ℕ → ℝ) : score w r31_74 - score w reference =
      (w 31 + ((w 23 + ((w 21 + ((w 17 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight17, weight21, weight23, weight24, weight30]
  unfold D25
  ring

private theorem gap_r31_75 (x y z : ℝ) :
    gap x y z r31_75 = D26 x y z := by
  have h (w : ℕ → ℝ) : score w r31_75 - score w reference =
      (w 31 + ((w 27 + ((w 26 + ((w 24 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight24, weight26, weight27, weight30]
  unfold D26
  ring

private theorem gap_r31_76 (x y z : ℝ) :
    gap x y z r31_76 = D27 x y z := by
  have h (w : ℕ → ℝ) : score w r31_76 - score w reference =
      (w 31 + ((w 27 + ((w 26 + ((w 10 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight10, weight24, weight26, weight27, weight30]
  unfold D27
  ring

private theorem gap_r31_77 (x y z : ℝ) :
    gap x y z r31_77 = D27 x y z := by
  have h (w : ℕ → ℝ) : score w r31_77 - score w reference =
      (w 31 + ((w 27 + ((w 26 + ((w 18 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight18, weight24, weight26, weight27, weight30]
  unfold D27
  ring

private theorem gap_r31_78 (x y z : ℝ) :
    gap x y z r31_78 = D28 x y z := by
  have h (w : ℕ → ℝ) : score w r31_78 - score w reference =
      (w 31 + ((w 27 + ((w 3 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight3, weight6, weight24, weight27, weight30]
  unfold D28
  ring

private theorem gap_r31_79 (x y z : ℝ) :
    gap x y z r31_79 = D29 x y z := by
  have h (w : ℕ → ℝ) : score w r31_79 - score w reference =
      (w 31 + ((w 27 + ((w 9 + (0 + 0)) + (w 18 + (0 + 0)))) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight9, weight18, weight24, weight27, weight30]
  unfold D29
  ring

private theorem gap_r31_80 (x y z : ℝ) :
    gap x y z r31_80 = D29 x y z := by
  have h (w : ℕ → ℝ) : score w r31_80 - score w reference =
      (w 31 + ((w 27 + ((w 17 + (0 + 0)) + (w 10 + (0 + 0)))) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight10, weight17, weight24, weight27, weight30]
  unfold D29
  ring

private theorem gap_r31_81 (x y z : ℝ) :
    gap x y z r31_81 = D30 x y z := by
  have h (w : ℕ → ℝ) : score w r31_81 - score w reference =
      (w 31 + ((w 27 + ((w 11 + ((w 10 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight10, weight11, weight24, weight27, weight30]
  unfold D30
  ring

private theorem gap_r31_82 (x y z : ℝ) :
    gap x y z r31_82 = D31 x y z := by
  have h (w : ℕ → ℝ) : score w r31_82 - score w reference =
      (w 31 + ((w 27 + ((w 11 + ((w 3 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight3, weight6, weight11, weight24, weight27, weight30]
  unfold D31
  ring

private theorem gap_r31_83 (x y z : ℝ) :
    gap x y z r31_83 = D32 x y z := by
  have h (w : ℕ → ℝ) : score w r31_83 - score w reference =
      (w 31 + ((w 27 + ((w 11 + ((w 9 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight9, weight11, weight24, weight27, weight30]
  unfold D32
  ring

private theorem gap_r31_84 (x y z : ℝ) :
    gap x y z r31_84 = D30 x y z := by
  have h (w : ℕ → ℝ) : score w r31_84 - score w reference =
      (w 31 + ((w 27 + ((w 19 + ((w 18 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight18, weight19, weight24, weight27, weight30]
  unfold D30
  ring

private theorem gap_r31_85 (x y z : ℝ) :
    gap x y z r31_85 = D31 x y z := by
  have h (w : ℕ → ℝ) : score w r31_85 - score w reference =
      (w 31 + ((w 27 + ((w 19 + ((w 3 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight3, weight6, weight19, weight24, weight27, weight30]
  unfold D31
  ring

private theorem gap_r31_86 (x y z : ℝ) :
    gap x y z r31_86 = D32 x y z := by
  have h (w : ℕ → ℝ) : score w r31_86 - score w reference =
      (w 31 + ((w 27 + ((w 19 + ((w 17 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight17, weight19, weight24, weight27, weight30]
  unfold D32
  ring

private theorem gap_r31_87 (x y z : ℝ) :
    gap x y z r31_87 = D33 x y z := by
  have h (w : ℕ → ℝ) : score w r31_87 - score w reference =
      (w 31 + ((w 27 + ((w 25 + ((w 24 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight24, weight25, weight27, weight30]
  unfold D33
  ring

private theorem gap_r31_88 (x y z : ℝ) :
    gap x y z r31_88 = D34 x y z := by
  have h (w : ℕ → ℝ) : score w r31_88 - score w reference =
      (w 31 + ((w 27 + ((w 25 + ((w 9 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight9, weight24, weight25, weight27, weight30]
  unfold D34
  ring

private theorem gap_r31_89 (x y z : ℝ) :
    gap x y z r31_89 = D34 x y z := by
  have h (w : ℕ → ℝ) : score w r31_89 - score w reference =
      (w 31 + ((w 27 + ((w 25 + ((w 17 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight17, weight24, weight25, weight27, weight30]
  unfold D34
  ring

private theorem gap_r31_90 (x y z : ℝ) :
    gap x y z r31_90 = D26 x y z := by
  have h (w : ℕ → ℝ) : score w r31_90 - score w reference =
      (w 31 + ((w 29 + ((w 28 + ((w 24 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight24, weight28, weight29, weight30]
  unfold D26
  ring

private theorem gap_r31_91 (x y z : ℝ) :
    gap x y z r31_91 = D27 x y z := by
  have h (w : ℕ → ℝ) : score w r31_91 - score w reference =
      (w 31 + ((w 29 + ((w 28 + ((w 12 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight12, weight24, weight28, weight29, weight30]
  unfold D27
  ring

private theorem gap_r31_92 (x y z : ℝ) :
    gap x y z r31_92 = D27 x y z := by
  have h (w : ℕ → ℝ) : score w r31_92 - score w reference =
      (w 31 + ((w 29 + ((w 28 + ((w 20 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight20, weight24, weight28, weight29, weight30]
  unfold D27
  ring

private theorem gap_r31_93 (x y z : ℝ) :
    gap x y z r31_93 = D28 x y z := by
  have h (w : ℕ → ℝ) : score w r31_93 - score w reference =
      (w 31 + ((w 29 + ((w 5 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight5, weight6, weight24, weight29, weight30]
  unfold D28
  ring

private theorem gap_r31_94 (x y z : ℝ) :
    gap x y z r31_94 = D29 x y z := by
  have h (w : ℕ → ℝ) : score w r31_94 - score w reference =
      (w 31 + ((w 29 + ((w 9 + (0 + 0)) + (w 20 + (0 + 0)))) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight9, weight20, weight24, weight29, weight30]
  unfold D29
  ring

private theorem gap_r31_95 (x y z : ℝ) :
    gap x y z r31_95 = D29 x y z := by
  have h (w : ℕ → ℝ) : score w r31_95 - score w reference =
      (w 31 + ((w 29 + ((w 17 + (0 + 0)) + (w 12 + (0 + 0)))) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight12, weight17, weight24, weight29, weight30]
  unfold D29
  ring

private theorem gap_r31_96 (x y z : ℝ) :
    gap x y z r31_96 = D30 x y z := by
  have h (w : ℕ → ℝ) : score w r31_96 - score w reference =
      (w 31 + ((w 29 + ((w 13 + ((w 12 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight12, weight13, weight24, weight29, weight30]
  unfold D30
  ring

private theorem gap_r31_97 (x y z : ℝ) :
    gap x y z r31_97 = D31 x y z := by
  have h (w : ℕ → ℝ) : score w r31_97 - score w reference =
      (w 31 + ((w 29 + ((w 13 + ((w 5 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight5, weight6, weight13, weight24, weight29, weight30]
  unfold D31
  ring

private theorem gap_r31_98 (x y z : ℝ) :
    gap x y z r31_98 = D32 x y z := by
  have h (w : ℕ → ℝ) : score w r31_98 - score w reference =
      (w 31 + ((w 29 + ((w 13 + ((w 9 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight9, weight13, weight24, weight29, weight30]
  unfold D32
  ring

private theorem gap_r31_99 (x y z : ℝ) :
    gap x y z r31_99 = D30 x y z := by
  have h (w : ℕ → ℝ) : score w r31_99 - score w reference =
      (w 31 + ((w 29 + ((w 21 + ((w 20 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight20, weight21, weight24, weight29, weight30]
  unfold D30
  ring

private theorem gap_r31_100 (x y z : ℝ) :
    gap x y z r31_100 = D31 x y z := by
  have h (w : ℕ → ℝ) : score w r31_100 - score w reference =
      (w 31 + ((w 29 + ((w 21 + ((w 5 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight5, weight6, weight21, weight24, weight29, weight30]
  unfold D31
  ring

private theorem gap_r31_101 (x y z : ℝ) :
    gap x y z r31_101 = D32 x y z := by
  have h (w : ℕ → ℝ) : score w r31_101 - score w reference =
      (w 31 + ((w 29 + ((w 21 + ((w 17 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight17, weight21, weight24, weight29, weight30]
  unfold D32
  ring

private theorem gap_r31_102 (x y z : ℝ) :
    gap x y z r31_102 = D33 x y z := by
  have h (w : ℕ → ℝ) : score w r31_102 - score w reference =
      (w 31 + ((w 29 + ((w 25 + ((w 24 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight24, weight25, weight29, weight30]
  unfold D33
  ring

private theorem gap_r31_103 (x y z : ℝ) :
    gap x y z r31_103 = D34 x y z := by
  have h (w : ℕ → ℝ) : score w r31_103 - score w reference =
      (w 31 + ((w 29 + ((w 25 + ((w 9 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight9, weight24, weight25, weight29, weight30]
  unfold D34
  ring

private theorem gap_r31_104 (x y z : ℝ) :
    gap x y z r31_104 = D34 x y z := by
  have h (w : ℕ → ℝ) : score w r31_104 - score w reference =
      (w 31 + ((w 29 + ((w 25 + ((w 17 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight17, weight24, weight25, weight29, weight30]
  unfold D34
  ring

private theorem classification (x y z : ℝ) (h : interior x y z) (u : Tree)
    (hu : u ∈ reps 31) : u = reference ∨ permitted x y z (gap x y z u) := by
  change u ∈ [r31_0, r31_1, r31_2, r31_3, r31_4, r31_5, r31_6, r31_7, r31_8, r31_9, r31_10, r31_11, r31_12, r31_13, r31_14, r31_15, r31_16, r31_17, r31_18, r31_19, r31_20, r31_21, r31_22, r31_23, r31_24, r31_25, r31_26, r31_27, r31_28, r31_29, r31_30, r31_31, r31_32, r31_33, r31_34, r31_35, r31_36, r31_37, r31_38, r31_39, r31_40, r31_41, r31_42, r31_43, r31_44, r31_45, r31_46, r31_47, r31_48, r31_49, r31_50, r31_51, r31_52, r31_53, r31_54, r31_55, r31_56, r31_57, r31_58, r31_59, r31_60, r31_61, r31_62, r31_63, r31_64, r31_65, r31_66, r31_67, r31_68, r31_69, r31_70, r31_71, r31_72, r31_73, r31_74, r31_75, r31_76, r31_77, r31_78, r31_79, r31_80, r31_81, r31_82, r31_83, r31_84, r31_85, r31_86, r31_87, r31_88, r31_89, r31_90, r31_91, r31_92, r31_93, r31_94, r31_95, r31_96, r31_97, r31_98, r31_99, r31_100, r31_101, r31_102, r31_103, r31_104] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · right; rw [gap_r31_0]; exact allowed0 x y z h
  · right; rw [gap_r31_1]; exact allowed1 x y z h
  · right; rw [gap_r31_2]; exact allowed1 x y z h
  · exact Or.inl rfl
  · right; rw [gap_r31_4]; exact allowed3 x y z h
  · right; rw [gap_r31_5]; exact allowed3 x y z h
  · right; rw [gap_r31_6]; exact allowed4 x y z h
  · right; rw [gap_r31_7]; exact allowed5 x y z h
  · right; rw [gap_r31_8]; exact allowed4 x y z h
  · right; rw [gap_r31_9]; exact allowed4 x y z h
  · right; rw [gap_r31_10]; exact allowed5 x y z h
  · right; rw [gap_r31_11]; exact allowed4 x y z h
  · right; rw [gap_r31_12]; exact allowed0 x y z h
  · right; rw [gap_r31_13]; exact allowed1 x y z h
  · right; rw [gap_r31_14]; exact allowed1 x y z h
  · right; rw [gap_r31_15]; exact allowed6 x y z h
  · right; rw [gap_r31_16]; exact allowed7 x y z h
  · right; rw [gap_r31_17]; exact allowed7 x y z h
  · right; rw [gap_r31_18]; exact allowed6 x y z h
  · right; rw [gap_r31_19]; exact allowed7 x y z h
  · right; rw [gap_r31_20]; exact allowed7 x y z h
  · right; rw [gap_r31_21]; exact allowed8 x y z h
  · right; rw [gap_r31_22]; exact allowed9 x y z h
  · right; rw [gap_r31_23]; exact allowed8 x y z h
  · right; rw [gap_r31_24]; exact allowed8 x y z h
  · right; rw [gap_r31_25]; exact allowed9 x y z h
  · right; rw [gap_r31_26]; exact allowed8 x y z h
  · right; rw [gap_r31_27]; exact allowed10 x y z h
  · right; rw [gap_r31_28]; exact allowed11 x y z h
  · right; rw [gap_r31_29]; exact allowed11 x y z h
  · right; rw [gap_r31_30]; exact allowed12 x y z h
  · right; rw [gap_r31_31]; exact allowed13 x y z h
  · right; rw [gap_r31_32]; exact allowed14 x y z h
  · right; rw [gap_r31_33]; exact allowed12 x y z h
  · right; rw [gap_r31_34]; exact allowed13 x y z h
  · right; rw [gap_r31_35]; exact allowed14 x y z h
  · right; rw [gap_r31_36]; exact allowed12 x y z h
  · right; rw [gap_r31_37]; exact allowed13 x y z h
  · right; rw [gap_r31_38]; exact allowed14 x y z h
  · right; rw [gap_r31_39]; exact allowed12 x y z h
  · right; rw [gap_r31_40]; exact allowed13 x y z h
  · right; rw [gap_r31_41]; exact allowed14 x y z h
  · right; rw [gap_r31_42]; exact allowed15 x y z h
  · right; rw [gap_r31_43]; exact allowed16 x y z h
  · right; rw [gap_r31_44]; exact allowed16 x y z h
  · right; rw [gap_r31_45]; exact allowed17 x y z h
  · right; rw [gap_r31_46]; exact allowed18 x y z h
  · right; rw [gap_r31_47]; exact allowed17 x y z h
  · right; rw [gap_r31_48]; exact allowed19 x y z h
  · right; rw [gap_r31_49]; exact allowed19 x y z h
  · right; rw [gap_r31_50]; exact allowed20 x y z h
  · right; rw [gap_r31_51]; exact allowed21 x y z h
  · right; rw [gap_r31_52]; exact allowed22 x y z h
  · right; rw [gap_r31_53]; exact allowed22 x y z h
  · right; rw [gap_r31_54]; exact allowed23 x y z h
  · right; rw [gap_r31_55]; exact allowed24 x y z h
  · right; rw [gap_r31_56]; exact allowed25 x y z h
  · right; rw [gap_r31_57]; exact allowed23 x y z h
  · right; rw [gap_r31_58]; exact allowed24 x y z h
  · right; rw [gap_r31_59]; exact allowed25 x y z h
  · right; rw [gap_r31_60]; exact allowed17 x y z h
  · right; rw [gap_r31_61]; exact allowed18 x y z h
  · right; rw [gap_r31_62]; exact allowed17 x y z h
  · right; rw [gap_r31_63]; exact allowed19 x y z h
  · right; rw [gap_r31_64]; exact allowed19 x y z h
  · right; rw [gap_r31_65]; exact allowed20 x y z h
  · right; rw [gap_r31_66]; exact allowed21 x y z h
  · right; rw [gap_r31_67]; exact allowed22 x y z h
  · right; rw [gap_r31_68]; exact allowed22 x y z h
  · right; rw [gap_r31_69]; exact allowed23 x y z h
  · right; rw [gap_r31_70]; exact allowed24 x y z h
  · right; rw [gap_r31_71]; exact allowed25 x y z h
  · right; rw [gap_r31_72]; exact allowed23 x y z h
  · right; rw [gap_r31_73]; exact allowed24 x y z h
  · right; rw [gap_r31_74]; exact allowed25 x y z h
  · right; rw [gap_r31_75]; exact allowed26 x y z h
  · right; rw [gap_r31_76]; exact allowed27 x y z h
  · right; rw [gap_r31_77]; exact allowed27 x y z h
  · right; rw [gap_r31_78]; exact allowed28 x y z h
  · right; rw [gap_r31_79]; exact allowed29 x y z h
  · right; rw [gap_r31_80]; exact allowed29 x y z h
  · right; rw [gap_r31_81]; exact allowed30 x y z h
  · right; rw [gap_r31_82]; exact allowed31 x y z h
  · right; rw [gap_r31_83]; exact allowed32 x y z h
  · right; rw [gap_r31_84]; exact allowed30 x y z h
  · right; rw [gap_r31_85]; exact allowed31 x y z h
  · right; rw [gap_r31_86]; exact allowed32 x y z h
  · right; rw [gap_r31_87]; exact allowed33 x y z h
  · right; rw [gap_r31_88]; exact allowed34 x y z h
  · right; rw [gap_r31_89]; exact allowed34 x y z h
  · right; rw [gap_r31_90]; exact allowed26 x y z h
  · right; rw [gap_r31_91]; exact allowed27 x y z h
  · right; rw [gap_r31_92]; exact allowed27 x y z h
  · right; rw [gap_r31_93]; exact allowed28 x y z h
  · right; rw [gap_r31_94]; exact allowed29 x y z h
  · right; rw [gap_r31_95]; exact allowed29 x y z h
  · right; rw [gap_r31_96]; exact allowed30 x y z h
  · right; rw [gap_r31_97]; exact allowed31 x y z h
  · right; rw [gap_r31_98]; exact allowed32 x y z h
  · right; rw [gap_r31_99]; exact allowed30 x y z h
  · right; rw [gap_r31_100]; exact allowed31 x y z h
  · right; rw [gap_r31_101]; exact allowed32 x y z h
  · right; rw [gap_r31_102]; exact allowed33 x y z h
  · right; rw [gap_r31_103]; exact allowed34 x y z h
  · right; rw [gap_r31_104]; exact allowed34 x y z h

theorem five_alternatives (x y z : ℝ) (h : interior x y z) (t : Tree)
    (ht : valid t) (he : taxa t = taxa reference) :
    (sameTopology reference t ∧ gap x y z t = 0) ∨
      0 < gap x y z t ∨ closest x y z ≤ gap x y z t := by
  obtain ⟨u, hu, _, _, hw, heq⟩ := representative t ht (by rw [he]) (weight x y z)
  rw [he, show code (taxa reference) = 31 by decide +kernel] at hu
  have hd : gap x y z t = gap x y z u := by
    simp only [gap, expected_score]
    unfold weight at hw
    rw [hw]
  rw [hd]
  rcases classification x y z h u hu with rfl | hh
  · exact Or.inl ⟨heq, sub_self _⟩
  · exact Or.inr hh

theorem five_gap_values (x y z : ℝ) :
    gap x y z firstMove = adjacent x y z ∧ gap x y z secondMove = adjacent y x z ∧
    gap x y z rival = remote x y z ∧ gap x y z otherRival = remote y x z := by
  exact ⟨gap_r31_27 x y z, gap_r31_42 x y z, gap_r31_22 x y z, gap_r31_15 x y z⟩

private theorem nni0 (x y z : ℝ) :
    gap x y z (fork (fork (leaf 1) (fork (leaf 2) (fork (leaf 3) (leaf 4)))) (leaf 0)) = withinCore x y z := by
  have h (w : ℕ → ℝ) : score w (fork (fork (leaf 1) (fork (leaf 2) (fork (leaf 3) (leaf 4)))) (leaf 0)) - score w reference =
      (w 31 + ((w 30 + (0 + (w 28 + (0 + (w 24 + (0 + 0)))))) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight24, weight28, weight30]
  unfold withinCore
  ring

private theorem nni1 (x y z : ℝ) :
    gap x y z (fork (fork (leaf 2) (fork (leaf 1) (fork (leaf 3) (leaf 4)))) (leaf 0)) = withinCore x y z := by
  have h (w : ℕ → ℝ) : score w (fork (fork (leaf 2) (fork (leaf 1) (fork (leaf 3) (leaf 4)))) (leaf 0)) - score w reference =
      (w 31 + ((w 30 + (0 + (w 26 + (0 + (w 24 + (0 + 0)))))) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight24, weight26, weight30]
  unfold withinCore
  ring

private theorem nni2 (x y z : ℝ) :
    gap x y z (fork (fork (fork (fork (leaf 1) (leaf 2)) (leaf 3)) (leaf 4)) (leaf 0)) = withinCore y x z := by
  have h (w : ℕ → ℝ) : score w (fork (fork (fork (fork (leaf 1) (leaf 2)) (leaf 3)) (leaf 4)) (leaf 0)) - score w reference =
      (w 31 + ((w 30 + ((w 14 + ((w 6 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight14, weight24, weight30]
  unfold withinCore
  ring

private theorem nni3 (x y z : ℝ) :
    gap x y z (fork (fork (fork (fork (leaf 1) (leaf 2)) (leaf 4)) (leaf 3)) (leaf 0)) = withinCore y x z := by
  have h (w : ℕ → ℝ) : score w (fork (fork (fork (fork (leaf 1) (leaf 2)) (leaf 4)) (leaf 3)) (leaf 0)) - score w reference =
      (w 31 + ((w 30 + ((w 22 + ((w 6 + (0 + 0)) + 0)) + 0)) + 0)) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight22, weight24, weight30]
  unfold withinCore
  ring

private theorem nni4 (x y z : ℝ) :
    gap x y z (fork (fork (leaf 1) (leaf 2)) (fork (fork (leaf 3) (leaf 4)) (leaf 0))) = adjacent y x z := by
  have h (w : ℕ → ℝ) : score w (fork (fork (leaf 1) (leaf 2)) (fork (fork (leaf 3) (leaf 4)) (leaf 0))) - score w reference =
      (w 31 + ((w 6 + (0 + 0)) + (w 25 + ((w 24 + (0 + 0)) + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight24, weight25, weight30]
  unfold adjacent
  ring

private theorem nni5 (x y z : ℝ) :
    gap x y z (fork (fork (leaf 3) (leaf 4)) (fork (fork (leaf 1) (leaf 2)) (leaf 0))) = adjacent x y z := by
  have h (w : ℕ → ℝ) : score w (fork (fork (leaf 3) (leaf 4)) (fork (fork (leaf 1) (leaf 2)) (leaf 0))) - score w reference =
      (w 31 + ((w 24 + (0 + 0)) + (w 7 + ((w 6 + (0 + 0)) + 0)))) -
      (w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0)) := by rfl
  rw [gap_from_weights, h]
  rw [weight6, weight7, weight24, weight30]
  unfold adjacent
  ring

theorem nni_gaps (x y z : ℝ) :
    (nniMoves reference).map (gap x y z) =
      [withinCore x y z, withinCore x y z, withinCore y x z, withinCore y x z,
       adjacent y x z, adjacent x y z] := by
  have he (f : Tree → ℝ) : (nniMoves reference).map f =
    [f (fork (fork (leaf 1) (fork (leaf 2) (fork (leaf 3) (leaf 4)))) (leaf 0)),
    f (fork (fork (leaf 2) (fork (leaf 1) (fork (leaf 3) (leaf 4)))) (leaf 0)),
    f (fork (fork (fork (fork (leaf 1) (leaf 2)) (leaf 3)) (leaf 4)) (leaf 0)),
    f (fork (fork (fork (fork (leaf 1) (leaf 2)) (leaf 4)) (leaf 3)) (leaf 0)),
    f (fork (fork (leaf 1) (leaf 2)) (fork (fork (leaf 3) (leaf 4)) (leaf 0))),
    f (fork (fork (leaf 3) (leaf 4)) (fork (fork (leaf 1) (leaf 2)) (leaf 0)))] := by rfl
  rw [he, nni0, nni1, nni2, nni3, nni4, nni5]

theorem five_local (x y z : ℝ) (h : interior x y z) :
    locallyStrict x y z ↔ 0 < min (adjacent x y z) (adjacent y x z) := by
  have h0 := positive0 x y z h
  have h1 := positive5 x y z h
  have hh : locallyStrict x y z ↔
      ∀ u ∈ (nniMoves reference).map (gap x y z), 0 < u := by
    simp [locallyStrict]
  rw [hh, nni_gaps]
  simp [h0, h1, lt_min_iff, and_comm]

end MDCAnomaly
