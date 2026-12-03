import Mathlib

set_option autoImplicit false

namespace ArcCertifiedChallenge

open scoped BigOperators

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

def hybrid {n : ℕ} (arcs : Fin n → Arc) (base : Path → ℝ) (λ : ℝ) (path : Path) : ℝ :=
  base path + λ * intact arcs (retained path)

def optimism {n : ℕ} (arcs : Fin n → Arc) (base : Path → ℝ) (λ : ℝ) (path : Path) : ℝ :=
  base path + λ * endpoints arcs (retained path) / 2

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


open scoped BigOperators

/-- Positive exact factors order PMcomp log-scores, including ties. -/
theorem pairScoreOrder (scale : ℕ) (hscale : 0 < scale) (u v : ℤ)
    (ratios more : List ℝ) (hpos : ∀ r ∈ ratios, 0 < r) (hmore : ∀ r ∈ more, 0 < r) :
    pairLogScore scale u ratios ≤ pairLogScore scale v more ↔
      pairFactor scale u ratios ≤ pairFactor scale v more := by
  sorry

/-- The endpoint relaxation charges half the weight of every partial arc. -/
theorem halfEndpointIdentity {n : ℕ} (arcs : Fin n → Arc) (selected : Finset Cell) :
    endpoints arcs selected / 2 - intact arcs selected = singlyRetained arcs selected / 2 := by
  sorry

/-- The optimistic whole-path score yields the exact gap at its maximizer. -/
theorem optimisticBracket {n : ℕ} (arcs : Fin n → Arc) (base : Path → ℝ)
    (λ : ℝ) (hλ : 0 ≤ λ) (hweights : ∀ a, 0 ≤ (arcs a).weight)
    (feasible : Set Path) (winner : Path) (hwin : winner ∈ feasible)
    (hmax : ∀ H ∈ feasible, optimism arcs base λ H ≤ optimism arcs base λ winner) :
    hybrid arcs base λ winner =
      optimism arcs base λ winner - λ * singlyRetained arcs (retained winner) / 2 ∧
    (∀ H ∈ feasible, hybrid arcs base λ H ≤ optimism arcs base λ winner) ∧
    optimism arcs base λ winner - hybrid arcs base λ winner ≤ λ * totalWeight arcs / 2 := by
  sorry

/-- An endpoint-optimal path with no broken arc is an intact-arc optimum. -/
theorem exactWhenNoPartial {n : ℕ} (arcs : Fin n → Arc) (base : Path → ℝ)
    (λ : ℝ) (hλ : 0 ≤ λ) (hweights : ∀ a, 0 ≤ (arcs a).weight)
    (feasible : Set Path) (winner : Path) (hwin : winner ∈ feasible)
    (hmax : ∀ H ∈ feasible, optimism arcs base λ H ≤ optimism arcs base λ winner)
    (hpartial : singlyRetained arcs (retained winner) = 0) :
    ∀ H ∈ feasible, hybrid arcs base λ H ≤ hybrid arcs base λ winner := by
  sorry

/-- The saved live mask controls the additional intact reward of every suffix. -/
theorem sameLiveContinuation {n : ℕ} (arcs : Fin n → Arc)
    (horder : ∀ a, ordered (arcs a)) (prefix other suffix : Path)
    (hposition : finish (0, 0) prefix = finish (0, 0) other)
    (hmask : liveSignature arcs prefix = liveSignature arcs other) :
    intact arcs (retained (prefix ++ suffix)) - intact arcs (retained prefix) =
      intact arcs (retained (other ++ suffix)) - intact arcs (retained other) := by
  sorry

/-- The finite-state merge can discard the lower scored prefix in any common state. -/
theorem discardLesserPrefix {n : ℕ} (arcs : Fin n → Arc)
    (horder : ∀ a, ordered (arcs a)) (score : TransitionScore) (λ : ℝ)
    (prefix other suffix : Path)
    (hposition : finish (0, 0) prefix = finish (0, 0) other)
    (hlast : prefix.getLast? = other.getLast?)
    (hmask : liveSignature arcs prefix = liveSignature arcs other)
    (hscore : hybrid arcs (baseFromGrid score) λ other ≤ hybrid arcs (baseFromGrid score) λ prefix) :
    hybrid arcs (baseFromGrid score) λ (other ++ suffix) ≤
      hybrid arcs (baseFromGrid score) λ (prefix ++ suffix) := by
  sorry

end ArcCertifiedChallenge
