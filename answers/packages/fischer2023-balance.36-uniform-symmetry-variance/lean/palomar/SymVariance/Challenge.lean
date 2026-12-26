module
public import Mathlib

public noncomputable section
namespace SymVariance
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

/-- The shape coefficient, including the empty sum at size zero. -/
def P (n : ℕ) (u : ℝ) : ℝ := ∑ s ∈ shapes n, u ^ s.sym

/-- Finite-n cumulant computation at marking weight 1/2. -/
def coefficientVariance (n : ℕ) : ℝ :=
  let m := fun j : ℕ =>
    (∑ s ∈ shapes n, (s.sym : ℝ)^j * (1/2 : ℝ)^s.sym) / P n (1/2)
  m 2 - m 1 ^ 2

/-- Leaf-degree contribution to F or its first partial derivatives at (1/4,1/4). -/
def term (weight : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ s ∈ shapes n, weight n s.sym * (1 / 4 : ℝ) ^ (n + s.sym)

def hTerm := term (fun _ _ => 1)
def zTerm := term (fun n _ => 4 * (n : ℝ))
def uTerm := term (fun _ k => 4 * (k : ℝ))
def total (f : ℕ → ℝ) : ℝ := ∑' n, f n
def upto (f : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N+1), f n

def slope : ℝ :=
  total hTerm + (total hTerm)^2 - total hTerm * total zTerm + total uTerm

end SymVariance

namespace SymVarianceChallenge
open SymVariance Filter Topology
open scoped BigOperators

theorem label_count (s : Shape) :
    (decorations s).card * 2 ^ s.sym = s.size.factorial := by
  sorry

theorem complement_variance (n : ℕ) (hn : 0 < n) : indexVar n = symVar n := by
  sorry

theorem coefficient_variance (n : ℕ) (hn : 0 < n) : symVar n = coefficientVariance n := by
  sorry

theorem coefficients (n : ℕ) (hn : 2 ≤ n) (u : ℝ) :
    2 * P n u = (∑ i ∈ Finset.Icc 1 (n-1), P i u * P (n-i) u) +
      (if 2 ∣ n then (2*u-1) * P (n/2) (u^2) else 0) := by
  sorry

theorem coefficient_tails (N : ℕ) :
    let d : ℝ := (1/2 : ℝ)^(N+1)
    let D : ℝ := 2 * ((N : ℝ)+2) * (1/2 : ℝ)^N
    (total hTerm - upto hTerm N ∈ Set.Icc 0 d) ∧
    (total zTerm - upto zTerm N ∈ Set.Icc 0 D) ∧
    (total uTerm - upto uTerm N ∈ Set.Icc 0 D) := by
  sorry

theorem asymptotic_variance :
    ∃ b : ℝ, Tendsto (fun n : ℕ => indexVar n - slope*(n : ℝ) - b) atTop (𝓝 0) := by
  sorry

theorem certified_slope :
    (1049440415313 : ℝ) / 10^13 < slope ∧ slope < (1049440415319 : ℝ) / 10^13 := by
  sorry

theorem residual (p q : ℝ) :
    Tendsto (fun n : ℕ => (indexVar n - (p*(n : ℝ)+q)) / (n : ℝ)) atTop (𝓝 (slope - p)) := by
  sorry

theorem four_leaf_variance : indexVar 4 = 16/25 := by
  sorry
end SymVarianceChallenge
