module
public import Mathlib

@[expose] public section

namespace JointPipSMC
noncomputable section

open scoped BigOperators

inductive Step where
  | oldOnly
  | newOnly
  | both
  deriving DecidableEq

abbrev Column (A : Type) := List (Option A)
abbrev Alignment (A : Type) := List (Column A)

def observed {A : Type} (col : Column A) : Prop :=
  ∃ letter, some letter ∈ col

def restrictOld {A : Type} (a : Alignment A) : Alignment A :=
  a.filterMap fun col =>
    if col.dropLast.any Option.isSome then some col.dropLast else none

def readNew {A : Type} (a : Alignment A) : List A :=
  a.filterMap fun col => col.getLast?.join

def realize {A : Type} (width : ℕ) :
    List Step → Alignment A → List A → Option (Alignment A)
  | [], [], [] => some []
  | .oldOnly :: w, a :: as, bs =>
      (realize width w as bs).map ((a ++ [none]) :: ·)
  | .newOnly :: w, as, b :: bs =>
      (realize width w as bs).map ((List.replicate width none ++ [some b]) :: ·)
  | .both :: w, a :: as, b :: bs =>
      (realize width w as bs).map ((a ++ [some b]) :: ·)
  | _, _, _ => none

structure Weights where
  oldOnly : ℕ → ℝ
  newOnly : ℕ → ℝ
  both : ℕ → ℕ → ℝ

def Weights.Positive (w : Weights) : Prop :=
  (∀ i, 0 < w.oldOnly i) ∧ (∀ j, 0 < w.newOnly j) ∧
    (∀ i j, 0 < w.both i j)

def pathSize : List Step → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | s :: ss =>
      let (i, j, r) := pathSize ss
      match s with
      | .oldOnly => (i + 1, j, r)
      | .newOnly => (i, j + 1, r)
      | .both => (i + 1, j + 1, r + 1)

def pathsWithPairs : ℕ → ℕ → ℕ → List (List Step)
  | 0, 0, 0 => [[]]
  | 0, 0, _ + 1 => []
  | i + 1, 0, r => (pathsWithPairs i 0 r).map (· ++ [.oldOnly])
  | 0, j + 1, r => (pathsWithPairs 0 j r).map (· ++ [.newOnly])
  | i + 1, j + 1, 0 =>
      (pathsWithPairs i (j + 1) 0).map (· ++ [.oldOnly]) ++
      (pathsWithPairs (i + 1) j 0).map (· ++ [.newOnly])
  | i + 1, j + 1, r + 1 =>
      (pathsWithPairs i (j + 1) (r + 1)).map (· ++ [.oldOnly]) ++
      (pathsWithPairs (i + 1) j (r + 1)).map (· ++ [.newOnly]) ++
      (pathsWithPairs i j r).map (· ++ [.both])
termination_by i j _ => i + j
decreasing_by all_goals omega

def paths (i j : ℕ) : List (List Step) :=
  (List.range (min i j + 1)).flatMap (pathsWithPairs i j)

def pathProduct (w : Weights) : List Step → ℕ → ℕ → ℝ
  | [], _, _ => 1
  | .oldOnly :: ss, i, j => w.oldOnly i * pathProduct w ss (i + 1) j
  | .newOnly :: ss, i, j => w.newOnly j * pathProduct w ss i (j + 1)
  | .both :: ss, i, j => w.both i j * pathProduct w ss (i + 1) (j + 1)

def table (w : Weights) : ℕ → ℕ → ℕ → ℝ
  | 0, 0, 0 => 1
  | 0, 0, _ + 1 => 0
  | i + 1, 0, r => table w i 0 r * w.oldOnly i
  | 0, j + 1, r => table w 0 j r * w.newOnly j
  | i + 1, j + 1, 0 =>
      table w i (j + 1) 0 * w.oldOnly i + table w (i + 1) j 0 * w.newOnly j
  | i + 1, j + 1, r + 1 =>
      table w i (j + 1) (r + 1) * w.oldOnly i +
      table w (i + 1) j (r + 1) * w.newOnly j + table w i j r * w.both i j
termination_by i j _ => i + j
decreasing_by all_goals omega

def endpoint (w : Weights) (i j r : ℕ) : ℝ :=
  table w i j r / ((i + j - r).factorial : ℝ)

def extensionMass (w : Weights) (lambda : ℝ) (m l : ℕ) : ℝ :=
  Real.exp (-lambda) *
    ∑ r ∈ Finset.range (min m l + 1), endpoint w m l r

def extensionScore (w : Weights) (lambda : ℝ) (path : List Step) : ℝ :=
  Real.exp (-lambda) * pathProduct w path 0 0 / (path.length.factorial : ℝ)

def backward (w : Weights) : List Step → ℕ → ℕ → ℕ → ℝ
  | [], 0, 0, 0 => 1
  | .oldOnly :: ss, i + 1, j, r =>
      table w i j r * w.oldOnly i / table w (i + 1) j r * backward w ss i j r
  | .newOnly :: ss, i, j + 1, r =>
      table w i j r * w.newOnly j / table w i (j + 1) r * backward w ss i j r
  | .both :: ss, i + 1, j + 1, r + 1 =>
      table w i j r * w.both i j / table w (i + 1) (j + 1) (r + 1) *
        backward w ss i j r
  | _, _, _, _ => 0

/-- The edge split and its inverse in coordinates. -/
def split (coord : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (coord.2.1, coord.1 - coord.2.1, coord.2.2)

def join (coord : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (coord.1 + coord.2.1, coord.1, coord.2.2)

def splitMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 1, -1, 0; 0, 0, 1]

def incrementalWeight (priorOld priorNew qTree h likelihoodOld : ℝ) : ℝ :=
  priorNew / (priorOld * qTree) * (h / likelihoodOld)

end

end JointPipSMC
