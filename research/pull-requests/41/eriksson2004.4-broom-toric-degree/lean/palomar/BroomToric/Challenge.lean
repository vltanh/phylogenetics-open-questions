import Mathlib

/-! Independent Palomar challenge. Deliberate placeholders occur only here. -/

-- BEGIN SHARED DEFINITIONS
namespace BroomToric

inductive Atom where
  | A (k : ℕ)
  | B (k : ℕ)
  | C (k : ℕ)
  | D (k : ℕ)
  deriving DecidableEq, Repr

abbrev Monomial := Multiset Atom
abbrev Grade := ℕ × ℕ × ℕ × ℕ × ℕ

def index : Atom → ℕ
  | .A k | .B k | .C k | .D k => k

def Allowed (m : ℕ) (M : Monomial) : Prop :=
  ∀ x ∈ M, index x ≤ m

def w00 (m : ℕ) : Atom → ℕ
  | .A k => m + 1 - k
  | .B k => m - k
  | .C _ | .D _ => 0

def w01 : Atom → ℕ
  | .A k | .B k => k
  | .C _ => 1
  | .D _ => 0

def w10 (m : ℕ) : Atom → ℕ
  | .A _ => 0
  | .B _ => 1
  | .C k | .D k => m - k

def w11 : Atom → ℕ
  | .A _ | .B _ => 0
  | .C k => k
  | .D k => k + 1

def score {α : Type*} (f : α → ℕ) (M : Multiset α) : ℕ :=
  (M.map f).sum

/-- Total degree is included as a redundant first coordinate.
For allowed columns the other four coordinates already determine it. -/
def grade (m : ℕ) (M : Monomial) : Grade :=
  (M.card, score (w00 m) M, score w01 M, score (w10 m) M, score w11 M)

def target (m q : ℕ) : Grade :=
  (m + 2, m * (m + 1), 0, 2 * m - q + 1, q + 1)

def InFiber (m q : ℕ) (M : Monomial) : Prop :=
  Allowed m M ∧ grade m M = target m q

def rightMonomial (m q : ℕ) : Monomial :=
  Multiset.replicate (m + 1) (.B 0) + {.D q}

def leftMonomial (m i j : ℕ) : Monomial :=
  Multiset.replicate m (.A 0) + {.D i, .D j}

/-- A replacement with an explicitly specified degree. -/
def StepAtDegree (m d : ℕ) (X Y : Monomial) : Prop :=
  ∃ W U V : Monomial,
    X = W + U ∧ Y = W + V ∧ Allowed m X ∧ Allowed m Y ∧
      grade m U = grade m V ∧ U.card = d

/-- One replacement of degree strictly less than `m + 2`.
Both endpoints are genuine nonnegative monomials in the broom configuration. -/
def SmallStep (m : ℕ) (X Y : Monomial) : Prop :=
  ∃ W U V : Monomial,
    X = W + U ∧ Y = W + V ∧ Allowed m X ∧ Allowed m Y ∧
      grade m U = grade m V ∧ U.card < m + 2

abbrev SmallChain (m : ℕ) := Relation.ReflTransGen (SmallStep m)

/-- Full observed state assignments, with leaf identities retained. -/
inductive RawAtom (m : ℕ) where
  | A (ones : Finset (Fin m))
  | B (ones : Finset (Fin m))
  | C (ones : Finset (Fin m))
  | D (ones : Finset (Fin m))
  deriving DecidableEq

abbrev RawMonomial (m : ℕ) := Multiset (RawAtom m)

def collapseAtom {m : ℕ} : RawAtom m → Atom
  | .A S => .A S.card
  | .B S => .B S.card
  | .C S => .C S.card
  | .D S => .D S.card

def collapse {m : ℕ} (M : RawMonomial m) : Monomial := M.map collapseAtom

def rawGrade {m : ℕ} (M : RawMonomial m) : Grade := grade m (collapse M)

def rawRight (m : ℕ) (S : Finset (Fin m)) : RawMonomial m :=
  Multiset.replicate (m + 1) (.B ∅) + {.D S}

def rawLeft (m : ℕ) (S T : Finset (Fin m)) : RawMonomial m :=
  Multiset.replicate m (.A ∅) + {.D S, .D T}

def RawStepAtDegree (m d : ℕ) (X Y : RawMonomial m) : Prop :=
  ∃ W U V : RawMonomial m,
    X = W + U ∧ Y = W + V ∧ rawGrade U = rawGrade V ∧ U.card = d

def RawSmallStep (m : ℕ) (X Y : RawMonomial m) : Prop :=
  ∃ W U V : RawMonomial m,
    X = W + U ∧ Y = W + V ∧ rawGrade U = rawGrade V ∧ U.card < m + 2

abbrev RawSmallChain (m : ℕ) := Relation.ReflTransGen (RawSmallStep m)

/-- Interchange the state names 0 and 1. -/
def flipAtom (m : ℕ) : Atom → Atom
  | .A k => .D (m - k)
  | .B k => .C (m - k)
  | .C k => .B (m - k)
  | .D k => .A (m - k)

def flipMonomial (m : ℕ) (M : Monomial) : Monomial := M.map (flipAtom m)

def flipGrade (g : Grade) : Grade :=
  (g.1, g.2.2.2.2, g.2.2.2.1, g.2.2.1, g.2.1)

def obstructionGrades (m : ℕ) : Finset Grade :=
  ((Finset.range m).image (fun r => target m (r + 1))) ∪
    ((Finset.range m).image (fun r => flipGrade (target m (r + 1))))

end BroomToric
-- END SHARED DEFINITIONS

namespace BroomToricChallenge

open BroomToric

/-- Model consistency: total transition count. -/
theorem transition_total (m : ℕ) (M : Monomial) : Allowed m M →
    score (w00 m) M + score w01 M + score (w10 m) M + score w11 M =
      (m + 1) * M.card := by
  sorry

/-- Model consistency: redundant degree coordinate. -/
theorem degree_determined (m : ℕ) (M N : Monomial)
    (hM : Allowed m M) (hN : Allowed m N)
    (h00 : score (w00 m) M = score (w00 m) N)
    (h01 : score w01 M = score w01 N)
    (h10 : score (w10 m) M = score (w10 m) N)
    (h11 : score w11 M = score w11 N) : M.card = N.card := by
  sorry

/-- Theorem 1: right witness. -/
theorem right_in_fiber (m q : ℕ) (hq : q ≤ m) :
    InFiber m q (rightMonomial m q) := by
  sorry

/-- Theorem 1: left witnesses. -/
theorem left_in_fiber (m q i j : ℕ) (hq : q ≤ m) (hij : i + j + 1 = q) :
    InFiber m q (leftMonomial m i j) := by
  sorry

/-- Theorem 1: complete fiber. -/
theorem fiber_classification (m q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (M : Monomial) :
    InFiber m q M ↔ M = rightMonomial m q ∨
      ∃ i j : ℕ, i + j + 1 = q ∧ M = leftMonomial m i j := by
  sorry

/-- Theorem 2(1): no small departure. -/
theorem small_step_from_right (m q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (Y : Monomial) (h : SmallStep m (rightMonomial m q) Y) :
    Y = rightMonomial m q := by
  sorry

/-- Theorem 2(2): no small-chain departure. -/
theorem small_chain_from_right (m q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (Y : Monomial) (h : SmallChain m (rightMonomial m q) Y) :
    Y = rightMonomial m q := by
  sorry

/-- Theorem 2(3): separation. -/
theorem no_small_chain (m q i j : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hij : i + j + 1 = q) :
    ¬SmallChain m (rightMonomial m q) (leftMonomial m i j) := by
  sorry

/-- Theorem 2(4): left component. -/
theorem left_small_step (m q i j k l : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hij : i + j + 1 = q) (hkl : k + l + 1 = q) :
    SmallStep m (leftMonomial m i j) (leftMonomial m k l) := by
  sorry

/-- Section 3: first two-point fiber. -/
theorem two_point_fiber (m : ℕ) (hm : 1 ≤ m) (M : Monomial) :
    InFiber m 1 M ↔ M = rightMonomial m 1 ∨ M = leftMonomial m 0 0 := by
  sorry

/-- Section 3: second two-point fiber. -/
theorem second_two_point_fiber (m : ℕ) (hm : 2 ≤ m) (M : Monomial) :
    InFiber m 2 M ↔ M = rightMonomial m 2 ∨ M = leftMonomial m 0 1 := by
  sorry

/-- Theorem 3: full-variable fiber. -/
theorem raw_fiber_classification (m q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (M : RawMonomial m) :
    rawGrade M = target m q ↔ collapse M = rightMonomial m q ∨
      ∃ i j : ℕ, i + j + 1 = q ∧ collapse M = leftMonomial m i j := by
  sorry

/-- Theorem 3: full-variable witnesses. -/
theorem raw_witness_grades (m : ℕ) (S T U : Finset (Fin m))
    (hTU : T.card + U.card + 1 = S.card) :
    rawGrade (rawRight m S) = target m S.card ∧
      rawGrade (rawLeft m T U) = target m S.card := by
  sorry

/-- Theorem 3: full-variable obstruction. -/
theorem no_raw_small_chain (m : ℕ) (S T U : Finset (Fin m))
    (hS : 1 ≤ S.card) (hTU : T.card + U.card + 1 = S.card) :
    ¬RawSmallChain m (rawRight m S) (rawLeft m T U) := by
  sorry

/-- Theorem 3: right-side linear moves. -/
theorem raw_right_linear_step (m : ℕ) (S T : Finset (Fin m)) (hST : S.card = T.card) :
    RawSmallStep m (rawRight m S) (rawRight m T) := by
  sorry

/-- Theorem 3: left-side quadratic moves. -/
theorem raw_left_quadratic_step (m q : ℕ) (S T U V : Finset (Fin m))
    (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hST : S.card + T.card + 1 = q) (hUV : U.card + V.card + 1 = q) :
    RawSmallStep m (rawLeft m S T) (rawLeft m U V) := by
  sorry

/-- Theorem 4: state-swapped obstruction. -/
theorem no_flipped_small_chain (m q i j : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hij : i + j + 1 = q) :
    ¬SmallChain m (flipMonomial m (rightMonomial m q))
      (flipMonomial m (leftMonomial m i j)) := by
  sorry

/-- Theorem 4: distinct original grades. -/
theorem target_injective (m : ℕ) : Function.Injective (target m) := by
  sorry

/-- Theorem 4: disjoint symmetric grades. -/
theorem target_ne_flipped (m q r : ℕ) (hr : r ≤ m) :
    target m q ≠ flipGrade (target m r) := by
  sorry

/-- Theorem 4: exactly 2m grades. -/
theorem obstruction_grades_card (m : ℕ) : (obstructionGrades m).card = 2 * m := by
  sorry

/-- Theorem 2(4): exact degree-two witness. -/
theorem left_degree_two_step (m q i j k l : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hij : i + j + 1 = q) (hkl : k + l + 1 = q) :
    StepAtDegree m 2 (leftMonomial m i j) (leftMonomial m k l) := by
  sorry

/-- Theorem 3: exact degree-one witness. -/
theorem raw_right_degree_one_step (m : ℕ) (S T : Finset (Fin m)) (hST : S.card = T.card) :
    RawStepAtDegree m 1 (rawRight m S) (rawRight m T) := by
  sorry

/-- Theorem 3: exact degree-two witness. -/
theorem raw_left_degree_two_step (m q : ℕ) (S T U V : Finset (Fin m))
    (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hST : S.card + T.card + 1 = q) (hUV : U.card + V.card + 1 = q) :
    RawStepAtDegree m 2 (rawLeft m S T) (rawLeft m U V) := by
  sorry

end BroomToricChallenge
