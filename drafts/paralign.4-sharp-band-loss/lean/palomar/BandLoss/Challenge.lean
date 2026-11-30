import Mathlib

namespace BandLossChallenge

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

/-- Grid-coordinate equivalence. Intentional independent target hole. -/
theorem coordinates_cover (R j : ℕ) :
    (j % (R + 1) ≤ R) ∧ (R + 1) * (j / (R + 1)) + j % (R + 1) = j := by
  sorry

/-- Literal grid-step interpretation. Intentional independent target hole. -/
theorem advance_coordinates (R : ℕ) (v : Node) (hv : v.phase ≤ R) (o : Op) :
    (advance R v o).phase ≤ R ∧
    (advance R v o).x = v.x + (if o = .ins then 0 else 1) ∧
    y R (advance R v o) = y R v + (if o = .del then 0 else 1) := by
  sorry

/-- Lemma 2.1: telescoping. Intentional independent target hole. -/
theorem walk_potential {R : ℕ} {keep : Node → Prop} (P : Node → ℤ)
    (hstep : ∀ v, keep v → ∀ o, weight R v o ≤ P (advance R v o) - P v)
    {a b : Node} {s : ℤ} (h : Walk R keep a b s) : s ≤ P b - P a := by
  sorry

/-- Lemma 2.1: phase bounds. Intentional independent target hole. -/
theorem phaseValue_bounds {R : ℕ} {v : Node} (hv : v.phase ≤ R) :
    0 ≤ phaseValue v ∧ phaseValue v ≤ (R : ℤ) := by
  sorry

/-- Lemma 2.1: global edge inequality. Intentional independent target hole. -/
theorem global_step {R : ℕ} (hR : 2 ≤ R) (v : Node) (hv : v.phase ≤ R)
    (o : Op) :
    weight R v o ≤ globalPotential (advance R v o) - globalPotential v := by
  sorry

/-- Lemma 2.1: band edge inequality. Intentional independent target hole. -/
theorem band_step {R : ℕ} (hR : 2 ≤ R) (v : Node) (hv : v.phase ≤ R)
    (o : Op) :
    weight R v o ≤ bandPotential R (advance R v o) - bandPotential R v := by
  sorry

/-- Lemma 2.1: potential range. Intentional independent target hole. -/
theorem globalPotential_bounds {R k : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k)
    {v : Node} (hv : Legal R k v) :
    0 ≤ globalPotential v ∧ globalPotential v ≤ bestFull R k := by
  sorry

/-- Corollary 2.2: global bound. Intentional independent target hole. -/
theorem score_full_upper {R k : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k)
    {s : ℤ} (hs : s ∈ Scores R k) : s ≤ bestFull R k := by
  sorry

/-- Corollary 2.2: displacement bound. Intentional independent target hole. -/
theorem score_drift_upper {R k : ℕ} (hR : 2 ≤ R)
    {a b : Node} {s : ℤ} (hw : Walk R (Legal R k) a b s) :
    s ≤ diag R b - diag R a + (R : ℤ) := by
  sorry

/-- Corollary 2.2: strip bound. Intentional independent target hole. -/
theorem score_strip_upper {R k w : ℕ} (hR : 2 ≤ R)
    {lo : ℤ} {a b : Node} {s : ℤ} (hw : Walk R (Strip R k lo w) a b s) :
    s ≤ (w : ℤ) + (R : ℤ) := by
  sorry

/-- Lemma 3.1. Intentional independent target hole. -/
theorem witness_walk {R k w t : ℕ} (hR : 2 ≤ R) (ht : t < k) (hw : t ≤ w) :
    Walk R (Strip R k 0 w) origin (endNode R t) ((R : ℤ) + (t : ℤ)) := by
  sorry

/-- Theorem 1.1: full optimum. Intentional independent target hole. -/
theorem exact_full {R k : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    IsGreatest (Scores R k) (bestFull R k) := by
  sorry

/-- Theorem 1.1: best translated band. Intentional independent target hole. -/
theorem exact_band {R k w : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    IsGreatest (BandScores R k w) (bestBand R k w) := by
  sorry

/-- Corollary 3.2: full recovery. Intentional independent target hole. -/
theorem exact_recovery_iff {R k w : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    bestBand R k w = bestFull R k ↔ k - 1 ≤ w := by
  sorry

/-- Corollary 3.2: target equivalence. Intentional independent target hole. -/
theorem target_iff {R k w : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) (T : ℤ)
    (hT : T ≤ bestFull R k) :
    (∃ s ∈ BandScores R k w, T ≤ s) ↔ T ≤ (R : ℤ) + (w : ℤ) := by
  sorry

/-- Corollary 3.2: least span. Intentional independent target hole. -/
theorem minimum_span {R k T : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k)
    (hT : (T : ℤ) ≤ bestFull R k) :
    IsLeast {w : ℕ | ∃ s ∈ BandScores R k w, (T : ℤ) ≤ s} (T - R) := by
  sorry

/-- Corollary 3.2: fraction equivalence. Intentional independent target hole. -/
theorem retained_fraction_iff {R k w : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k)
    (α : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α * (bestFull R k : ℚ) ≤ (bestBand R k w : ℚ) ↔
      α * (bestFull R k : ℚ) ≤ (R : ℚ) + (w : ℚ) := by
  sorry

/-- Corollary 3.3. Intentional independent target hole. -/
theorem reciprocal_loss (R w N : ℕ) (hR : 2 ≤ R) (hN : 1 ≤ N) :
    let k := N * (w + R) + 1
    (N : ℤ) * bestBand R k w < bestFull R k := by
  sorry

end BandLossChallenge
