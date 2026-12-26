module
/- The canonical tree and labelling definitions are adapted from the companion package,
   commit 6d7b88a6a39edc263b0543400cf017fb90519945, Apache-2.0. -/
public import Mathlib

@[expose] public noncomputable section
namespace SymMoments
open scoped BigOperators
open Classical

inductive Shape where
  | leaf
  | fork (l r : Shape)
deriving DecidableEq

def Shape.size : Shape → ℕ
  | .leaf => 1
  | .fork l r => l.size + r.size

/-- Unordered binary shapes have equal codes exactly when they are isomorphic. -/
def Shape.code : Shape → ℕ
  | .leaf => 0
  | .fork l r => Nat.pair (min l.code r.code) (max l.code r.code) + 1

def Shape.join (l r : Shape) : Shape :=
  if l.code ≤ r.code then .fork l r else .fork r l

def Shape.sym : Shape → ℕ
  | .leaf => 0
  | .fork l r => l.sym + r.sym + if l.code = r.code then 1 else 0

def shapes : ℕ → Finset Shape
  | 0 => ∅
  | 1 => {.leaf}
  | n + 2 =>
    Finset.univ.biUnion fun i : Fin (n + 1) =>
      ((shapes (i.val + 1)).product (shapes (n + 1 - i.val))).image
        fun p => Shape.join p.1 p.2
termination_by n => n
decreasing_by all_goals omega

inductive LabelTree where
  | leaf (label : ℕ)
  | fork (l r : LabelTree)
deriving DecidableEq

/-- An injective encoding of the leaf labels and unordered child codes. -/
def LabelTree.code : LabelTree → ℕ
  | .leaf k => 2 * k
  | .fork l r => 2 * Nat.pair (min l.code r.code) (max l.code r.code) + 1

def LabelTree.join (l r : LabelTree) : LabelTree :=
  if l.code ≤ r.code then .fork l r else .fork r l

def Shape.decorate : Shape → List ℕ → LabelTree
  | .leaf, xs => .leaf (xs.headD 0)
  | .fork l r, xs => LabelTree.join (l.decorate (xs.take l.size)) (r.decorate (xs.drop l.size))

def LabelTree.erase : LabelTree → Shape
  | .leaf _ => .leaf
  | .fork l r => Shape.join l.erase r.erase

def decorations (s : Shape) : Finset LabelTree :=
  ((List.range s.size).permutations.map s.decorate).toFinset

def trees (n : ℕ) : Finset LabelTree := (shapes n).biUnion decorations

def sni (t : LabelTree) : ℕ := t.erase.size - 1 - t.erase.sym

def average (n : ℕ) (f : LabelTree → ℝ) : ℝ :=
  (∑ t ∈ trees n, f t) / (trees n).card

def variance (n : ℕ) (f : LabelTree → ℝ) : ℝ :=
  average n (fun t => (f t - average n f)^2)

def indexVar (n : ℕ) : ℝ := variance n (fun t => (sni t : ℝ))
def symVar (n : ℕ) : ℝ := variance n (fun t => (t.erase.sym : ℝ))

/-- The integer-weighted shape moment in Section 2. -/
def mass (q n k : ℕ) : ℤ :=
  ∑ t ∈ shapes n, (t.sym : ℤ)^k * 2^(q * (n - 1 - t.sym))

def joins (a : ℕ → ℕ → ℤ) (n k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (n-1), ∑ l ∈ Finset.range (k+1),
    (k.choose l : ℤ) * a i l * a (n-i) (k-l)

def diagonal (b : ℕ → ℤ) (q k : ℕ) : ℤ :=
  2 * (∑ l ∈ Finset.range (k+1), (k.choose l : ℤ) * 2^l * b l) -
    2^(q+k) * b k

def doubledStep (f : ℕ → ℕ → ℕ → ℤ) (q n k : ℕ) : ℤ :=
  2^q * joins (f q) n k +
    if 2 ∣ n then diagonal (f (2*q) (n/2)) q k else 0

/-- The recurrence as a pure function; its table evaluation caches smaller cells. -/
def eval : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _ => 0
  | fuel+1, q, n, k =>
    if n = 0 then 0 else if n = 1 then (if k = 0 then 1 else 0)
    else doubledStep (eval fuel) q n k / 2

def row (n k : ℕ) : ℝ := (eval n 1 n k : ℝ)
def indexMean (n : ℕ) : ℝ := average n (fun t => (sni t : ℝ))

/-- Upper count of ordered split visits over all nonempty dyadic levels. -/
def splitVisits (N : ℕ) : ℕ :=
  if N = 0 then 0 else
  (∑ n ∈ Finset.Icc 1 N, (n-1)) + splitVisits (N/2)
termination_by N
decreasing_by omega

def sizeCells (N : ℕ) : ℕ :=
  if N = 0 then 0 else N + sizeCells (N/2)
termination_by N
decreasing_by omega

end SymMoments

namespace SymMomentsChallenge
open SymMoments Filter Topology
open scoped BigOperators

theorem shape_labellings (s : Shape) :
    (decorations s).card * 2 ^ s.sym = s.size.factorial := by
  sorry

theorem singleton (q k : ℕ) : mass q 1 k = (if k = 0 then 1 else 0) := by
  sorry

theorem moment_recurrence (q n k : ℕ) (hn : 2 ≤ n) :
    2 * mass q n k = doubledStep mass q n k := by
  sorry

theorem eval_correct (fuel q n k : ℕ) (hn : 0 < n) (hfuel : n ≤ fuel) :
    eval fuel q n k = mass q n k := by
  sorry

theorem uniform_raw (n k : ℕ) (hn : 0 < n) :
    average n (fun t => (t.erase.sym : ℝ)^k) = row n k / row n 0 := by
  sorry

theorem index_moments (n : ℕ) (hn : 0 < n) :
    indexMean n = (n : ℝ) - 1 - row n 1 / row n 0 ∧
    indexVar n = (row n 2 * row n 0 - (row n 1)^2) / (row n 0)^2 := by
  sorry

theorem all_index_moments (n k : ℕ) (hn : 0 < n) :
    average n (fun t => (sni t : ℝ)^k) =
      ∑ l ∈ Finset.range (k+1), (k.choose l : ℝ) * ((n : ℝ)-1)^(k-l) *
        (-1 : ℝ)^l * row n l / row n 0 := by
  sorry

theorem table_sizes (N : ℕ) : sizeCells N ≤ 2*N ∧ splitVisits N ≤ 2*N^2 := by
  sorry

theorem entry_bound (q n k d : ℕ) (hn : 1 ≤ n) (hk : k ≤ d) :
    0 ≤ mass q n k ∧ mass q n k ≤ (n : ℤ)^d * 2^(q*(n-1)) * 4^(n-1) := by
  sorry

theorem catalan_mass (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) * eval n 1 n 0 = (Nat.choose (2*n-2) (n-1) : ℤ) := by
  sorry
end SymMomentsChallenge
