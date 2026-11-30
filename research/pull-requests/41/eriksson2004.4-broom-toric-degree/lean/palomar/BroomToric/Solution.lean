import BroomToric.Symmetry

/-! The Challenge signatures, verbatim, with source-reviewed uncompiled proofs. -/

namespace BroomToricChallenge

open BroomToric

/-- Model consistency: total transition count. -/
theorem transition_total (m : ℕ) (M : Monomial) : Allowed m M →
    score (w00 m) M + score w01 M + score (w10 m) M + score w11 M =
      (m + 1) * M.card := by
  exact BroomToric.transition_total m M

/-- Model consistency: redundant degree coordinate. -/
theorem degree_determined (m : ℕ) (M N : Monomial)
    (hM : Allowed m M) (hN : Allowed m N)
    (h00 : score (w00 m) M = score (w00 m) N)
    (h01 : score w01 M = score w01 N)
    (h10 : score (w10 m) M = score (w10 m) N)
    (h11 : score w11 M = score w11 N) : M.card = N.card := by
  exact BroomToric.degree_determined m M N hM hN h00 h01 h10 h11

/-- Theorem 1: right witness. -/
theorem right_in_fiber (m q : ℕ) (hq : q ≤ m) :
    InFiber m q (rightMonomial m q) := by
  exact BroomToric.right_in_fiber m q hq

/-- Theorem 1: left witnesses. -/
theorem left_in_fiber (m q i j : ℕ) (hq : q ≤ m) (hij : i + j + 1 = q) :
    InFiber m q (leftMonomial m i j) := by
  exact BroomToric.left_in_fiber m q i j hq hij

/-- Theorem 1: complete fiber. -/
theorem fiber_classification (m q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (M : Monomial) :
    InFiber m q M ↔ M = rightMonomial m q ∨
      ∃ i j : ℕ, i + j + 1 = q ∧ M = leftMonomial m i j := by
  exact BroomToric.fiber_classification m q hq1 hqm M

/-- Theorem 2(1): no small departure. -/
theorem small_step_from_right (m q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (Y : Monomial) (h : SmallStep m (rightMonomial m q) Y) :
    Y = rightMonomial m q := by
  exact BroomToric.small_step_from_right m q hq1 hqm Y h

/-- Theorem 2(2): no small-chain departure. -/
theorem small_chain_from_right (m q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (Y : Monomial) (h : SmallChain m (rightMonomial m q) Y) :
    Y = rightMonomial m q := by
  exact BroomToric.small_chain_from_right m q hq1 hqm Y h

/-- Theorem 2(3): separation. -/
theorem no_small_chain (m q i j : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hij : i + j + 1 = q) :
    ¬SmallChain m (rightMonomial m q) (leftMonomial m i j) := by
  exact BroomToric.no_small_chain m q i j hq1 hqm hij

/-- Theorem 2(4): left component. -/
theorem left_small_step (m q i j k l : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hij : i + j + 1 = q) (hkl : k + l + 1 = q) :
    SmallStep m (leftMonomial m i j) (leftMonomial m k l) := by
  exact BroomToric.left_small_step m q i j k l hq1 hqm hij hkl

/-- Section 3: first two-point fiber. -/
theorem two_point_fiber (m : ℕ) (hm : 1 ≤ m) (M : Monomial) :
    InFiber m 1 M ↔ M = rightMonomial m 1 ∨ M = leftMonomial m 0 0 := by
  exact BroomToric.two_point_fiber m hm M

/-- Section 3: second two-point fiber. -/
theorem second_two_point_fiber (m : ℕ) (hm : 2 ≤ m) (M : Monomial) :
    InFiber m 2 M ↔ M = rightMonomial m 2 ∨ M = leftMonomial m 0 1 := by
  exact BroomToric.second_two_point_fiber m hm M

/-- Theorem 3: full-variable fiber. -/
theorem raw_fiber_classification (m q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (M : RawMonomial m) :
    rawGrade M = target m q ↔ collapse M = rightMonomial m q ∨
      ∃ i j : ℕ, i + j + 1 = q ∧ collapse M = leftMonomial m i j := by
  exact BroomToric.raw_fiber_classification m q hq1 hqm M

/-- Theorem 3: full-variable witnesses. -/
theorem raw_witness_grades (m : ℕ) (S T U : Finset (Fin m))
    (hTU : T.card + U.card + 1 = S.card) :
    rawGrade (rawRight m S) = target m S.card ∧
      rawGrade (rawLeft m T U) = target m S.card := by
  exact BroomToric.raw_witness_grades m S T U hTU

/-- Theorem 3: full-variable obstruction. -/
theorem no_raw_small_chain (m : ℕ) (S T U : Finset (Fin m))
    (hS : 1 ≤ S.card) (hTU : T.card + U.card + 1 = S.card) :
    ¬RawSmallChain m (rawRight m S) (rawLeft m T U) := by
  exact BroomToric.no_raw_small_chain m S T U hS hTU

/-- Theorem 3: right-side linear moves. -/
theorem raw_right_linear_step (m : ℕ) (S T : Finset (Fin m)) (hST : S.card = T.card) :
    RawSmallStep m (rawRight m S) (rawRight m T) := by
  exact BroomToric.raw_right_linear_step m S T hST

/-- Theorem 3: left-side quadratic moves. -/
theorem raw_left_quadratic_step (m q : ℕ) (S T U V : Finset (Fin m))
    (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hST : S.card + T.card + 1 = q) (hUV : U.card + V.card + 1 = q) :
    RawSmallStep m (rawLeft m S T) (rawLeft m U V) := by
  exact BroomToric.raw_left_quadratic_step m q S T U V hq1 hqm hST hUV

/-- Theorem 4: state-swapped obstruction. -/
theorem no_flipped_small_chain (m q i j : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hij : i + j + 1 = q) :
    ¬SmallChain m (flipMonomial m (rightMonomial m q))
      (flipMonomial m (leftMonomial m i j)) := by
  exact BroomToric.no_flipped_small_chain m q i j hq1 hqm hij

/-- Theorem 4: distinct original grades. -/
theorem target_injective (m : ℕ) : Function.Injective (target m) := by
  exact BroomToric.target_injective m

/-- Theorem 4: disjoint symmetric grades. -/
theorem target_ne_flipped (m q r : ℕ) (hr : r ≤ m) :
    target m q ≠ flipGrade (target m r) := by
  exact BroomToric.target_ne_flipped m q r hr

/-- Theorem 4: exactly 2m grades. -/
theorem obstruction_grades_card (m : ℕ) : (obstructionGrades m).card = 2 * m := by
  exact BroomToric.obstruction_grades_card m

/-- Theorem 2(4): exact degree-two witness. -/
theorem left_degree_two_step (m q i j k l : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hij : i + j + 1 = q) (hkl : k + l + 1 = q) :
    StepAtDegree m 2 (leftMonomial m i j) (leftMonomial m k l) := by
  exact BroomToric.left_degree_two_step m q i j k l hq1 hqm hij hkl

/-- Theorem 3: exact degree-one witness. -/
theorem raw_right_degree_one_step (m : ℕ) (S T : Finset (Fin m)) (hST : S.card = T.card) :
    RawStepAtDegree m 1 (rawRight m S) (rawRight m T) := by
  exact BroomToric.raw_right_degree_one_step m S T hST

/-- Theorem 3: exact degree-two witness. -/
theorem raw_left_degree_two_step (m q : ℕ) (S T U V : Finset (Fin m))
    (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hST : S.card + T.card + 1 = q) (hUV : U.card + V.card + 1 = q) :
    RawStepAtDegree m 2 (rawLeft m S T) (rawLeft m U V) := by
  exact BroomToric.raw_left_degree_two_step m q S T U V hq1 hqm hST hUV

end BroomToricChallenge
