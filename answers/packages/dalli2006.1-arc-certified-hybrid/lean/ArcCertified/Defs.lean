module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace ArcCertified

open scoped BigOperators

noncomputable section

abbrev Cell := ℕ × ℕ

inductive Move where
  | diagonal
  | left
  | right
  deriving DecidableEq

abbrev Path := List Move

structure Arc where
  first : Cell
  last : Cell
  weight : ℝ

def ordered (a : Arc) : Prop := a.first.1 < a.last.1 ∧ a.first.2 < a.last.2

def advance (c : Cell) (m : Move) : Cell :=
  match m with
  | .diagonal => (c.1 + 1, c.2 + 1)
  | .left => (c.1 + 1, c.2)
  | .right => (c.1, c.2 + 1)

def finish (start : Cell) (path : Path) : Cell := path.foldl advance start

def hits : Cell → Path → Finset Cell
  | _, [] => ∅
  | start, m :: tail =>
      let target := advance start m
      match m with
      | .diagonal => insert target (hits target tail)
      | .left => hits target tail
      | .right => hits target tail

def retained (path : Path) : Finset Cell := hits (0, 0) path

def present (selected : Finset Cell) (c : Cell) : ℝ :=
  if c ∈ selected then 1 else 0

def intact {n : ℕ} (arcs : Fin n → Arc) (selected : Finset Cell) : ℝ :=
  ∑ a, (arcs a).weight * present selected (arcs a).first * present selected (arcs a).last

def endpoints {n : ℕ} (arcs : Fin n → Arc) (selected : Finset Cell) : ℝ :=
  ∑ a, (arcs a).weight * (present selected (arcs a).first + present selected (arcs a).last)

def singlyRetained {n : ℕ} (arcs : Fin n → Arc) (selected : Finset Cell) : ℝ :=
  ∑ a, if present selected (arcs a).first + present selected (arcs a).last = 1
       then (arcs a).weight else 0

def totalWeight {n : ℕ} (arcs : Fin n → Arc) : ℝ := ∑ a, (arcs a).weight

def hybrid {n : ℕ} (arcs : Fin n → Arc) (base : Path → ℝ) (bonus : ℝ) (path : Path) : ℝ :=
  base path + bonus * intact arcs (retained path)

def optimism {n : ℕ} (arcs : Fin n → Arc) (base : Path → ℝ) (bonus : ℝ) (path : Path) : ℝ :=
  base path + bonus * endpoints arcs (retained path) / 2

def live (a : Arc) (leftPrefix : ℕ) : Prop :=
  a.first.1 ≤ leftPrefix ∧ leftPrefix < a.last.1

noncomputable def liveSignature {n : ℕ} (arcs : Fin n → Arc) (path : Path) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun a =>
    live (arcs a) (finish (0,0) path).1 ∧ (arcs a).first ∈ retained path)

abbrev TransitionScore := Cell → Option Move → Move → ℝ

def pathBaseFrom (score : TransitionScore) : Cell → Option Move → Path → ℝ
  | _, _, [] => 0
  | start, previous, m :: tail =>
      score start previous m + pathBaseFrom score (advance start m) (some m) tail

def baseFromGrid (score : TransitionScore) (path : Path) : ℝ :=
  pathBaseFrom score (0, 0) none path

/-- Logarithmic structural scores and additive binary-log terms share one integer scale. -/
def pairLogScore (scale : ℕ) (additiveExponent : ℤ) (ratios : List ℝ) : ℝ :=
  (additiveExponent : ℝ) / scale + (ratios.map (fun r => Real.log r / Real.log 2)).sum

def pairFactor (scale : ℕ) (additiveExponent : ℤ) (ratios : List ℝ) : ℝ :=
  (2 : ℝ)^additiveExponent * (ratios.map (fun r => r^scale)).prod

end

end ArcCertified
