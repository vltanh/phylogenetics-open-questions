module
public import Mathlib
public noncomputable section
namespace RankedBalance
open Filter Topology
open scoped BigOperators

abbrev Parents := List ℕ
abbrev State := List ℕ × Parents
def states : ℕ → List State
  | 0 => [([1,1],[])]
  | d+1 => (states d).flatMap fun st =>
      let a := st.1
      (List.range a.length).map fun i =>
        (a.eraseIdx i ++ [a.length,a.length], st.2 ++ [a[i]?.getD 0])
def paths (n : ℕ) := (states (n-2)).map Prod.snd
def valid (ps : Parents) := ps ∈ paths (ps.length+2)
def pool (ps : Parents) := ps.foldl
  (fun (a : List ℕ) r => a.erase r ++ [a.length,a.length]) [1,1]
def entry (ps : Parents) (i j : ℕ) :=
  if j≤i then ((pool (ps.take (i-1))).filter (·≤j)).length else 0
def rankAt (ps : Parents) (t : ℕ) := ps[t-2]?.getD 0
def cat (n : ℕ) := (List.range (n-2)).map (·+1)
def oldest (n : ℕ) := (List.range (n-2)).map (fun j => j/2+1)
def matrixDist (k : ℕ) (ps qs : Parents) :=
  ∑ i ∈ Finset.Icc 1 (ps.length+1), ∑ j ∈ Finset.Icc 1 i, (Nat.dist (entry ps i j) (entry qs i j))^k
def B (ps : Parents) := matrixDist 1 (cat (ps.length+2)) ps
def score (ps : Parents) := ∑ t ∈ Finset.Icc 2 (ps.length+1),
    (ps.length+2-t)*(t-1-rankAt ps t)
def maximumB (n : ℕ) := ∑ i ∈ Finset.Icc 1 (n-2), (i^2)/4
def diff (ps qs : Parents) (i j : ℕ) : ℤ :=
  (entry ps i j : ℤ)-(entry qs i j : ℤ)
def increment (a b j : ℕ) : ℤ :=
  (if b≤j then 1 else 0)-(if a≤j then 1 else 0 : ℤ)
def mean (n : ℕ) (f : Parents → ℝ) : ℝ :=
  ((paths n).map f).sum / (paths n).length
def mu (n : ℕ) : ℝ := ((n-1).choose 3 : ℝ)/3
def variance (n : ℕ) : ℝ := mean n (fun p => ((B p : ℝ)-mean n (fun q => (B q : ℝ)))^2)
def harm (j : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 j, 1/(i : ℝ)
def w (n u : ℕ) : ℝ := u*(harm (n-1)-harm (u-1))
def eta (u : ℕ) : ℝ := let x : ℝ := u
  (x+1)*(5*x^2-11*x+3)/(90*x)
def cdf (n : ℕ) (x : ℝ) := mean n (fun p =>
    if Real.sqrt 1125*((B p : ℝ)-mu n)/(n : ℝ)^(5/2 : ℝ) ≤ x then 1 else 0)
def normal (x : ℝ) := ((ProbabilityTheory.gaussianReal 0 1) (Set.Iic x)).toReal
end RankedBalance
