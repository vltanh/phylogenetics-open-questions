import Mathlib

open scoped BigOperators

/-!
Literal alignment and frontier semantics for a sparse three-row trace instance.
This file contains definitions only and is copied into the independent Challenge.
-/

namespace GreedyTrace

inductive Row | x | y | z deriving DecidableEq, Fintype

abbrev Vertex := Row × ℕ

structure Frontier where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq

def cursor (s : Frontier) : Row → ℕ
  | .x => s.x
  | .y => s.y
  | .z => s.z

def rowLength (n : ℕ) : Row → ℕ
  | .x => n + 1
  | .y => n + 1
  | .z => 2

def Legal (n : ℕ) (s : Frontier) (C : Finset Row) : Prop :=
  C.Nonempty ∧ ∀ r ∈ C, cursor s r < rowLength n r

def advance (s : Frontier) (C : Finset Row) : Frontier :=
  ⟨s.x + if Row.x ∈ C then 1 else 0,
   s.y + if Row.y ∈ C then 1 else 0,
   s.z + if Row.z ∈ C then 1 else 0⟩

def selected (s : Frontier) (C : Finset Row) (v : Vertex) : Prop :=
  v.1 ∈ C ∧ cursor s v.1 = v.2

instance selectedDecidable (s : Frontier) (C : Finset Row) (v : Vertex) :
    Decidable (selected s C v) := by
  unfold selected
  infer_instance

def edgeLoss (s : Frontier) (C : Finset Row) (u v : Vertex) (w : ℕ) : ℕ :=
  if cursor s u.1 ≤ u.2 ∧ cursor s v.1 ≤ v.2 ∧
      ((selected s C u ∧ ¬ selected s C v) ∨
       (selected s C v ∧ ¬ selected s C u)) then w else 0

def edgeGain (s : Frontier) (C : Finset Row) (u v : Vertex) (w : ℕ) : ℕ :=
  if selected s C u ∧ selected s C v then w else 0

/-- Edges: x_i--y_(i+1) of weight 2, x_i--y_0 of weight 1,
    x_n--z_0 and y_0--z_1 of weight 4, and y_0--z_0 of weight 1. -/
def loss (n : ℕ) (s : Frontier) (C : Finset Row) : ℕ :=
  (∑ i ∈ Finset.range n,
    (edgeLoss s C (.x, i) (.y, i + 1) 2 +
    edgeLoss s C (.x, i) (.y, 0) 1)) +
  edgeLoss s C (.x, n) (.z, 0) 4 +
  edgeLoss s C (.y, 0) (.z, 1) 4 +
  edgeLoss s C (.y, 0) (.z, 0) 1

def gain (n : ℕ) (s : Frontier) (C : Finset Row) : ℕ :=
  (∑ i ∈ Finset.range n,
    (edgeGain s C (.x, i) (.y, i + 1) 2 +
    edgeGain s C (.x, i) (.y, 0) 1)) +
  edgeGain s C (.x, n) (.z, 0) 4 +
  edgeGain s C (.y, 0) (.z, 1) 4 +
  edgeGain s C (.y, 0) (.z, 0) 1

def GreedyStep (n : ℕ) (s : Frontier) (C : Finset Row) : Prop :=
  Legal n s C ∧ ∀ D, Legal n s D → loss n s C ≤ loss n s D

/-- A complete run, with its actually retained edge weight. -/
inductive GreedyRun (n : ℕ) : Frontier → ℕ → Prop
  | done : GreedyRun n ⟨n + 1, n + 1, 2⟩ 0
  | step {s : Frontier} {C : Finset Row} {v : ℕ} :
      GreedyStep n s C → GreedyRun n (advance s C) v →
      GreedyRun n s (gain n s C + v)

/-- Columns of an ordinary alignment; only positions 0,...,n are used.
    The unused function values beyond n impose no restrictions. -/
structure Alignment (n : ℕ) where
  x : ℕ → ℕ
  y : ℕ → ℕ
  z0 : ℕ
  z1 : ℕ
  x_mono : ∀ {i j}, i < j → j ≤ n → x i < x j
  y_mono : ∀ {i j}, i < j → j ≤ n → y i < y j
  z_mono : z0 < z1

def localScore {n : ℕ} (A : Alignment n) (i : ℕ) : ℕ :=
  (if A.x i = A.y (i + 1) then 2 else 0) +
  (if A.x i = A.y 0 then 1 else 0)

def score {n : ℕ} (A : Alignment n) : ℕ :=
  (∑ i ∈ Finset.range n, localScore A i) +
  (if A.x n = A.z0 then 4 else 0) +
  (if A.y 0 = A.z1 then 4 else 0) +
  (if A.y 0 = A.z0 then 1 else 0)

def goodAlignment (n : ℕ) : Alignment n where
  x i := i + 1
  y i := i
  z0 := n + 1
  z1 := n + 2
  x_mono := by intros; omega
  y_mono := by intros; omega
  z_mono := by omega

def badAlignment (n : ℕ) : Alignment n where
  x i := i
  y i := n + 1 + i
  z0 := n
  z1 := n + 1
  x_mono := by intros; omega
  y_mono := by intros; omega
  z_mono := by omega

end GreedyTrace

namespace GreedyTraceChallenge

open GreedyTrace

theorem score_bound {n : ℕ} (A : Alignment n) :
    score A ≤ max (2 * n + 4) 8 := by
  sorry

theorem good_score (n : ℕ) : score (goodAlignment n) = 2 * n + 4 := by
  sorry

theorem bad_score (n : ℕ) : score (badAlignment n) = 8 := by
  sorry

theorem exact_optimum (n : ℕ) :
    IsGreatest (Set.range (@score n)) (max (2 * n + 4) 8) := by
  sorry

theorem greedy_before {n i : ℕ} (hi : i < n) (C : Finset Row) :
    GreedyStep n ⟨i, 0, 0⟩ C ↔ C = {Row.x} := by
  sorry

theorem greedy_corner (n : ℕ) (C : Finset Row) :
    GreedyStep n ⟨n, 0, 0⟩ C ↔ C = {Row.x, Row.z} := by
  sorry

theorem greedy_middle (n : ℕ) (C : Finset Row) :
    GreedyStep n ⟨n + 1, 0, 1⟩ C ↔ C = {Row.y, Row.z} := by
  sorry

theorem greedy_tail {n j : ℕ} (C : Finset Row) :
    GreedyStep n ⟨n + 1, j, 2⟩ C ↔ j < n + 1 ∧ C = {Row.y} := by
  sorry

theorem every_greedy_run {n v : ℕ} (h : GreedyRun n ⟨0, 0, 0⟩ v) : v = 8 := by
  sorry

theorem exists_greedy_run (n : ℕ) : GreedyRun n ⟨0, 0, 0⟩ 8 := by
  sorry

theorem no_constant_factor (K : ℕ) :
    ∃ n : ℕ, GreedyRun n ⟨0, 0, 0⟩ 8 ∧
      K * 8 < score (goodAlignment n) := by
  sorry

theorem no_real_factor (c : ℝ) :
    ∃ n : ℕ, GreedyRun n ⟨0, 0, 0⟩ 8 ∧
      ∀ v : ℕ, GreedyRun n ⟨0, 0, 0⟩ v →
        c * (v : ℝ) < (score (goodAlignment n) : ℝ) := by
  sorry

end GreedyTraceChallenge
