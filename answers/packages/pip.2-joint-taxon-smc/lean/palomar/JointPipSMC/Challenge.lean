import Mathlib

/-! Draft statements accompanying "Sequential Monte Carlo for a Poisson indel
tree and alignment." The marked-process argument and particle limit are in
the manuscript. No Lean or Comparator execution has been performed. -/

namespace JointPipSMC

open scoped BigOperators

inductive Step where
  | oldOnly
  | newOnly
  | both
  deriving DecidableEq

abbrev Column (Σ : Type) := List (Option Σ)
abbrev Alignment (Σ : Type) := List (Column Σ)

def observed {Σ : Type} (col : Column Σ) : Prop :=
  ∃ letter, some letter ∈ col

def restrictOld {Σ : Type} (a : Alignment Σ) : Alignment Σ :=
  a.filterMap fun col =>
    if col.dropLast.any Option.isSome then some col.dropLast else none

def readNew {Σ : Type} (a : Alignment Σ) : List Σ :=
  a.filterMap fun col => col.getLast?.join

def realize {Σ : Type} (width : ℕ) :
    List Step → Alignment Σ → List Σ → Option (Alignment Σ)
  | [], [], [] => some []
  | .oldOnly :: w, a :: as, bs =>
      (realize width w as bs).map ((a ++ [none]) :: ·)
  | .newOnly :: w, as, b :: bs =>
      (realize width w as bs).map ((List.replicate width none ++ [some b]) :: ·)
  | .both :: w, a :: as, b :: bs =>
      (realize width w as bs).map ((a ++ [some b]) :: ·)
  | _, _, _ => none

/-- Each admissible ordered extension has a unique three-step path. -/
theorem unique_extension_path {Σ : Type} (k : ℕ) (old new : Alignment Σ)
    (row : List Σ) (hold : ∀ col ∈ old, col.length = k ∧ observed col)
    (hnew : ∀ col ∈ new, col.length = k + 1 ∧ observed col)
    (hp : restrictOld new = old) (hr : readNew new = row) :
    ∃! steps, realize k steps old row = some new := by
  sorry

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

def words : ℕ → List (List Step)
  | 0 => [[]]
  | n + 1 => [Step.oldOnly, Step.newOnly, Step.both].flatMap fun s =>
      (words n).map (s :: ·)

def paths (i j : ℕ) : List (List Step) :=
  (List.range (i + j + 1)).flatMap fun n =>
    (words n).filter fun path =>
      (pathSize path).1 == i && (pathSize path).2.1 == j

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
termination_by i j r => i + j
decreasing_by all_goals omega

theorem table_is_path_sum (w : Weights) (i j r : ℕ) :
    table w i j r =
      (((paths i j).filter fun path => (pathSize path).2.2 == r).map
        (fun path => pathProduct w path 0 0)).sum := by
  sorry

def endpoint (w : Weights) (i j r : ℕ) : ℝ :=
  table w i j r / ((i + j - r).factorial : ℝ)

def extensionMass (w : Weights) (lambda : ℝ) (m l : ℕ) : ℝ :=
  Real.exp (-lambda) *
    ∑ r ∈ Finset.range (min m l + 1), endpoint w m l r

def extensionScore (w : Weights) (lambda : ℝ) (path : List Step) : ℝ :=
  Real.exp (-lambda) * pathProduct w path 0 0 / (path.length.factorial : ℝ)

theorem extension_mass_is_likelihood_sum (w : Weights) (lambda : ℝ) (m l : ℕ) :
    extensionMass w lambda m l =
      ((paths m l).map (extensionScore w lambda)).sum := by
  sorry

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

theorem traceback_probability (w : Weights) (hw : w.Positive) (lambda : ℝ)
    (m l r : ℕ) (path : List Step) (hp : pathSize path = (m, l, r)) :
    (Real.exp (-lambda) * endpoint w m l r / extensionMass w lambda m l) *
      backward w path.reverse m l r =
        extensionScore w lambda path / extensionMass w lambda m l := by
  sorry

/-- The edge split and its inverse in coordinates; other coordinates are unchanged. -/
def split (coord : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (coord.2.1, coord.1 - coord.2.1, coord.2.2)

def join (coord : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (coord.1 + coord.2.1, coord.1, coord.2.2)

theorem split_join_inverse :
    Function.LeftInverse join split ∧ Function.RightInverse join split := by
  sorry

def splitMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 1, -1, 0; 0, 0, 1]

theorem split_jacobian : |splitMatrix.det| = 1 := by
  sorry

def incrementalWeight (priorOld priorNew qTree h likelihoodOld : ℝ) : ℝ :=
  priorNew / (priorOld * qTree) * (h / likelihoodOld)

/-- Pointwise cancellation in the one-step transport theorem, before tree
change of variables, with the proposal probability from the traceback lemma. -/
theorem joint_density_cancellation
    (priorOld priorNew qTree h likelihoodOld likelihoodNew : ℝ)
    (hp : 0 < priorOld) (hq : 0 < qTree) (hh : 0 < h) (hl : 0 < likelihoodOld) :
    (priorOld * likelihoodOld) * qTree * (likelihoodNew / h) *
      incrementalWeight priorOld priorNew qTree h likelihoodOld =
        priorNew * likelihoodNew := by
  sorry

end JointPipSMC
