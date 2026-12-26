import Mathlib

/-! Literal affine-gap local alignment on `A^(R*k)` and `(A^R C)^k`.

The second coordinate is stored as a block number and a phase.  A legal phase
lies in `0..R`, and the ordinary coordinate is `(R+1)*block + phase`.
The state remembers the preceding operation.  `pair` is also the fresh-start
state.  Thus the first gap pays the opening cost, not the extension cost.
-/

namespace BandLoss

inductive Op where
  | pair
  | del
  | ins
  deriving DecidableEq, Repr

structure Node where
  x : ℕ
  block : ℕ
  phase : ℕ
  mode : Op
  deriving DecidableEq, Repr

def y (R : ℕ) (v : Node) : ℕ := (R + 1) * v.block + v.phase

def diag (R : ℕ) (v : Node) : ℤ := (y R v : ℤ) - (v.x : ℤ)

def nextBlock (R : ℕ) (v : Node) : ℕ :=
  if v.phase = R then v.block + 1 else v.block

def nextPhase (R : ℕ) (v : Node) : ℕ :=
  if v.phase = R then 0 else v.phase + 1

def advance (R : ℕ) (v : Node) : Op → Node
  | .pair => ⟨v.x + 1, nextBlock R v, nextPhase R v, .pair⟩
  | .del => ⟨v.x + 1, v.block, v.phase, .del⟩
  | .ins => ⟨v.x, nextBlock R v, nextPhase R v, .ins⟩

/-- Match +1, mismatch -R, and a gap run of length L costs R+L-2. -/
def weight (R : ℕ) (v : Node) : Op → ℤ
  | .pair => if v.phase = R then -(R : ℤ) else 1
  | .del => if v.mode = .del then -1 else 1 - (R : ℤ)
  | .ins => if v.mode = .ins then -1 else 1 - (R : ℤ)

/-- All vertices, including both endpoints, must satisfy `keep`.
Every finite affine alignment is a walk, with its first mode set to `pair`.
Opposite adjacent gap runs are allowed; the upper bounds therefore also hold
for conventions which forbid them.  The attaining walks have none. -/
inductive Walk (R : ℕ) (keep : Node → Prop) : Node → Node → ℤ → Prop
  | nil (v : Node) (hv : keep v) : Walk R keep v v 0
  | cons (v : Node) (o : Op) {z : Node} {s : ℤ}
      (hv : keep v) (tail : Walk R keep (advance R v o) z s) :
      Walk R keep v z (weight R v o + s)

def Legal (R k : ℕ) (v : Node) : Prop :=
  v.phase ≤ R ∧ v.x ≤ R * k ∧ y R v ≤ (R + 1) * k

def Strip (R k : ℕ) (lo : ℤ) (w : ℕ) (v : Node) : Prop :=
  Legal R k v ∧ lo ≤ diag R v ∧ diag R v ≤ lo + (w : ℤ)

def Scores (R k : ℕ) : Set ℤ :=
  {s | ∃ a b, a.mode = .pair ∧ Walk R (Legal R k) a b s}

/-- Union over every possible translated band of `w+1` diagonals. -/
def BandScores (R k w : ℕ) : Set ℤ :=
  {s | ∃ lo a b, a.mode = .pair ∧ Walk R (Strip R k lo w) a b s}

def phaseValue (v : Node) : ℤ :=
  if v.mode = .ins then 0 else (v.phase : ℤ)

def globalPotential (v : Node) : ℤ := (v.block : ℤ) + phaseValue v

def bandPotential (R : ℕ) (v : Node) : ℤ := diag R v + phaseValue v

def origin : Node := ⟨0, 0, 0, .pair⟩

def blockNode (R b q : ℕ) (mode : Op) : Node := ⟨R * b + q, b, q, mode⟩

def endNode (R t : ℕ) : Node := blockNode R t R .pair

def bestFull (R k : ℕ) : ℤ := (R : ℤ) + (k : ℤ) - 1

def bestBand (R k w : ℕ) : ℤ := (R : ℤ) + (min w (k - 1) : ℕ)

end BandLoss
