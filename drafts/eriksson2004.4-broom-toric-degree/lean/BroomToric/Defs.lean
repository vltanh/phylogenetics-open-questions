import Mathlib

/-!
# Degree obstructions for the homogeneous model on a rooted broom

Source-reviewed proof draft. No Lean compilation or kernel verification was run.
The tree has a root, its unique child, and `m` children of that child.
`A k`, `B k`, `C k`, `D k` are the transition-count columns for root/child
states 00, 10, 01, 11, with `k` leaves in state 1. `Allowed` enforces `k ≤ m`.
`RawAtom` retains the identities of those leaves, so duplicate columns are not
silently discarded from the full-model theorem.
-/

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
