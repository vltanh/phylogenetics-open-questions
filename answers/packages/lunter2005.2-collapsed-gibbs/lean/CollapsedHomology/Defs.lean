module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CollapsedHomology

abbrev Label (k : ℕ) := Fin k × ℕ
abbrev Block (k : ℕ) := Finset (Label k)
abbrev Homology (k : ℕ) := Finset (Block k)
abbrev Window (k : ℕ) := Finset (Label k)
abbrev Prefix (k : ℕ) := Fin k → ℕ
abbrev Mask (k : ℕ) := Finset (Fin k)
abbrev Batch (k : ℕ) := Finset (Mask k)

def partitionOf {k : ℕ} (H : Homology k) (R : Finset (Label k)) : Prop :=
  (∀ C ∈ H, C.Nonempty ∧ C ⊆ R) ∧
    (∀ a ∈ R, ∃! C, C ∈ H ∧ a ∈ C)

def legal {k : ℕ} (H : Homology k) (R : Finset (Label k)) : Prop :=
  partitionOf H R ∧ ∃ order : Block k → ℕ,
    ∀ C ∈ H, ∀ D ∈ H, ∀ (i : Fin k) (p q : ℕ),
      (i,p) ∈ C → (i,q) ∈ D → p < q → order C < order D

def locks {k : ℕ} (W : Window k) (H : Homology k) : Homology k :=
  H.filter (fun C => ¬ C ⊆ W)

def allowedBlock {k : ℕ} (L : Homology k) (C : Block k) : Prop :=
  ∀ D ∈ L, Disjoint C D ∨ C = D

def consumed {k : ℕ} (p : Prefix k) (C : Block k) : Prop :=
  ∀ a ∈ C, a.2 ≤ p a.1

def lockedPrefix {k : ℕ} (L : Homology k) (p : Prefix k) : Homology k :=
  L.filter (fun C => ∀ a ∈ C, a.2 ≤ p a.1)

def prefixState {k : ℕ} (R : Finset (Label k)) (L : Homology k) (p : Prefix k) : Prop :=
  (∀ i j, 0 < j → j ≤ p i → (i,j) ∈ R) ∧
    ∀ C ∈ L, consumed p C ∨ ∀ a ∈ C, p a.1 < a.2

def freePrefix {k : ℕ} (R : Finset (Label k)) (L : Homology k) (p : Prefix k) :
    Fin k → ℕ :=
  fun i => (R.filter (fun a => a.1 = i ∧ a.2 ≤ p i ∧ ¬ ∃ C ∈ L, a ∈ C)).card

def neighbors {k : ℕ} (H J : Homology k) : Prop :=
  ∃ W : Window k, (∀ i : Fin k, (W.filter (fun a => a.1 = i)).card ≤ 1) ∧
    locks W H = locks W J

abbrev MatrixOn (S : Type) := Matrix S S ℝ
abbrev Weights (S : Type) := S → ℝ

noncomputable def dot {S : Type} [Fintype S] (a b : Weights S) : ℝ := ∑ s, a s * b s

noncomputable def rowApply {S : Type} [Fintype S] (a : Weights S) (M : MatrixOn S) :
    Weights S :=
  fun t => ∑ s, a s * M s t

noncomputable def silentFold {S : Type} [Fintype S] [DecidableEq S] (E : MatrixOn S) :
    MatrixOn S :=
  fun s t => ∑' n : ℕ, (E^n) s t

noncomputable def chosenWeight {k : ℕ} {S : Type} [Fintype S]
    (advance : Prefix k → Batch k → MatrixOn S)
    (after : Prefix k → Batch k → Prefix k)
    (suffix : Prefix k → Weights S) (p : Prefix k) (alpha : Weights S) (b : Batch k) :
    ℝ :=
  dot (rowApply alpha (advance p b)) (suffix (after p b))

noncomputable def transcriptMass {k : ℕ} {S : Type} [Fintype S]
    (advance : Prefix k → Batch k → MatrixOn S) (after : Prefix k → Batch k → Prefix k)
    (stop : Weights S) : Prefix k → Weights S → List (Batch k) → ℝ
  | _, alpha, [] => dot alpha stop
  | p, alpha, b :: bs =>
    transcriptMass advance after stop (after p b) (rowApply alpha (advance p b)) bs

noncomputable def transcriptProb {k : ℕ} {S : Type} [Fintype S]
    (advance : Prefix k → Batch k → MatrixOn S) (after : Prefix k → Batch k → Prefix k)
    (suffix : Prefix k → Weights S) : Prefix k → Weights S → List (Batch k) → ℝ
  | _, _, [] => 1
  | p, alpha, b :: bs =>
    (chosenWeight advance after suffix p alpha b / dot alpha (suffix p)) *
      transcriptProb advance after suffix (after p b) (rowApply alpha (advance p b)) bs

def feasibleTranscript {k : ℕ} {S : Type} [Fintype S]
    (advance : Prefix k → Batch k → MatrixOn S) (after : Prefix k → Batch k → Prefix k)
    (suffix : Prefix k → Weights S) (last : Prefix k) : Prefix k → Weights S → List (Batch k) → Prop
  | p, alpha, [] => p = last ∧ 0 < dot alpha (suffix p)
  | p, alpha, b :: bs => 0 < dot alpha (suffix p) ∧
     feasibleTranscript advance after suffix last (after p b) (rowApply alpha (advance p b)) bs

noncomputable def fiberMass {H L : Type} [Fintype H] [DecidableEq L]
    (lockOf : H → L) (pi : H → ℝ) (h : H) : ℝ :=
  ∑ j, if lockOf j = lockOf h then pi j else 0

noncomputable def heatBath {H L : Type} [Fintype H] [DecidableEq L]
    (lockOf : H → L) (pi : H → ℝ) (h j : H) : ℝ :=
  if lockOf h = lockOf j then pi j / fiberMass lockOf pi h else 0

end CollapsedHomology
