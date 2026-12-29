import Mathlib

/-! Exact combinatorial representations.  A peel record `(v,p)` removes the
current leaf v through its sole remaining neighbour p.  Its reversal grows the
same tree by attaching fresh vertices.  The terminal edge has two orientations
in RawTrace and one canonical orientation in ConeTrace. -/
namespace NJConeCounts

variable {α : Type*} [DecidableEq α]

def support (B : Finset α) (xs : List (α × α)) : Finset α :=
  B ∪ (xs.map Prod.fst).toFinset

def Peel (B : Finset α) : List (α × α) → Prop
  | [] => True
  | (v, p) :: xs => v ∉ support B xs ∧ p ∈ support B xs ∧ Peel B xs

def Grow (B : Finset α) : List (α × α) → Prop
  | [] => True
  | (v, p) :: xs => v ∉ B ∧ p ∈ B ∧ Grow (insert v B) xs

def edgeSet (a b : α) : List (α × α) → Finset (α × α)
  | [] => {(a, b), (b, a)}
  | (v, p) :: xs => insert (v, p) (insert (p, v) (edgeSet a b xs))

abbrev Encoding (α : Type*) (k : ℕ) := (α × α) × (Fin k → α × α)

def moves {k : ℕ} (x : Encoding α k) : List (α × α) := List.ofFn x.2

def flip {k : ℕ} (x : Encoding α k) : Encoding α k :=
  ((x.1.2, x.1.1), x.2)

def Valid {k : ℕ} (E : Finset (α × α)) (x : Encoding α k) : Prop :=
  Peel {x.1.1, x.1.2} (moves x) ∧ edgeSet x.1.1 x.1.2 (moves x) = E

abbrev RawTrace [Fintype α] (k : ℕ) (E : Finset (α × α)) :=
  {x : Encoding α k // x.1.1 ≠ x.1.2 ∧ Valid E x}

abbrev ConeTrace [LinearOrder α] [Fintype α] (k : ℕ) (E : Finset (α × α)) :=
  {x : Encoding α k // x.1.1 < x.1.2 ∧ Valid E x}

noncomputable instance rawTraceFintype [Fintype α] (k : ℕ) (E : Finset (α × α)) :
    Fintype (RawTrace k E) := Fintype.ofFinite _

noncomputable instance coneTraceFintype [LinearOrder α] [Fintype α]
    (k : ℕ) (E : Finset (α × α)) : Fintype (ConeTrace k E) := Fintype.ofFinite _

/-- Rooted internal branch; `empty` denotes an external bough. -/
inductive Branch
  | empty
  | node (left right : Branch)
  deriving DecidableEq, Repr

def Branch.size : Branch → ℕ
  | .empty => 0
  | .node a b => a.size + b.size + 1

def Branch.hook : Branch → ℕ
  | .empty => 1
  | .node a b => (a.size + b.size + 1) * a.hook * b.hook

/-- An interleaving is specified by the positions occupied by the left branch. -/
def Slots (a b : ℕ) := {S : Finset (Fin (a + b)) // S.card = a}

/-- Literal shuffle encodings of all descendant-before-parent event orders. -/
def Branch.Schedule : Branch → Type
  | .empty => Unit
  | .node a b => Slots a.size b.size × a.Schedule × b.Schedule

noncomputable instance slotsFintype (a b : ℕ) : Fintype (Slots a b) :=
  inferInstanceAs (Fintype {S : Finset (Fin (a+b)) // S.card = a})

noncomputable instance scheduleFintype (t : Branch) : Fintype t.Schedule := by
  induction t with
  | empty => exact inferInstanceAs (Fintype Unit)
  | node a b ha hb =>
    letI := ha
    letI := hb
    exact inferInstanceAs (Fintype (Slots a.size b.size × a.Schedule × b.Schedule))

noncomputable def Branch.count (t : Branch) : ℕ := Fintype.card t.Schedule

def Branch.recCount : Branch → ℕ
  | .empty => 1
  | .node a b => (a.size + b.size).choose a.size * a.recCount * b.recCount

def rootCount (a b c : Branch) : ℕ :=
  (a.size + b.size + c.size).choose a.size *
  (b.size + c.size).choose b.size * a.recCount * b.recCount * c.recCount

/-- Number of ways to interleave four rooted branches around the terminal edge. -/
def edgeCount (a b c d : Branch) : ℕ :=
  (a.size + b.size + c.size + d.size).choose (a.size + b.size) *
  (a.size + b.size).choose a.size * (c.size + d.size).choose c.size *
  a.recCount * b.recCount * c.recCount * d.recCount

def RootSchedule (a b c : Branch) :=
  Slots a.size (b.size + c.size) × Slots b.size c.size ×
  a.Schedule × b.Schedule × c.Schedule

noncomputable instance rootScheduleFintype (a b c : Branch) :
    Fintype (RootSchedule a b c) :=
  inferInstanceAs (Fintype (Slots a.size (b.size + c.size) ×
    Slots b.size c.size × a.Schedule × b.Schedule × c.Schedule))

/-- Q entries in the lift replacing z by a,b.  There are n other active nodes.
`S` is the sum of z-to-other distances, and `R`,`R'` are the indicated rows
restricted to other nodes.  These are the literal expanded NJ row sums. -/
def qLiftAB (n : ℚ) (t M S : ℚ) :=
  n * (2 * t) - 2 * (2 * t + S + n * (t + M))
def qLiftAK (n t M S z R : ℚ) :=
  n * (z + t + M) - (2 * t + S + n * (t + M)) - (2 * (z + t + M) + R)
def qLiftKL (n t M z z' R R' d : ℚ) :=
  n * d - (2 * (z + t + M) + R) - (2 * (z' + t + M) + R')


/-- Binary words specifying actual order-preserving interleavings. -/
inductive Shuffle : ℕ → ℕ → Type
  | done : Shuffle 0 0
  | left {a b : ℕ} : Shuffle a b → Shuffle (a + 1) b
  | right {a b : ℕ} : Shuffle a b → Shuffle a (b + 1)

def Shuffle.numerator : {a b : ℕ} → Shuffle a b → ℕ
  | _, _, .done => 1
  | a + 1, _, .left w => (a + 1) * w.numerator
  | _, b + 1, .right w => (b + 1) * w.numerator


end NJConeCounts
