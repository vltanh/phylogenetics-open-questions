module
public import Mathlib
public noncomputable section

namespace Centrality

inductive Tree where
  | leaf
  | fork (l r : Tree)
  deriving DecidableEq

abbrev V := List Bool
def verts : Tree → Finset V
  | .leaf => {[]}
  | .fork l r => insert [] (((verts l).image (false :: ·)) ∪ ((verts r).image (true :: ·)))
def tips : Tree → ℕ
  | .leaf => 1
  | .fork l r => tips l + tips r
def comb : ℕ → Tree
  | 0 => .leaf
  | 1 => .leaf
  | k+2 => .fork .leaf (comb (k+1))
def perfect : ℕ → Tree
  | 0 => .leaf
  | k+1 => .fork (perfect k) (perfect k)
def isComb : Tree → Prop
  | .leaf => True
  | .fork l r => (l=.leaf ∧ isComb r) ∨ (r=.leaf ∧ isComb l)

def Balance (f : Tree → ℝ) :=
  (∀ t, f (comb (tips t)) ≤ f t ∧ (f (comb (tips t))=f t ↔ isComb t)) ∧
  ∀ h t, tips t=2^h → f t ≤ f (perfect h) ∧ (f t=f (perfect h) ↔ t=perfect h)
def Imbalance (f : Tree → ℝ) := Balance (fun t => -f t)

def prefix (a b : V) : Prop := ∃ x, a ++ x = b
def child (a b : V) : Prop := ∃ x : Bool, a ++ [x] = b
abbrev Weights := V → ℝ
def unitWeight : Weights := fun _ => 1
def edge (w : Weights) (a b : V) : ℝ := by
  classical
  exact if child a b then w b else if child b a then w a else 0
def distance (t : Tree) (w : Weights) (a b : V) : ℝ := by
  classical
  exact ∑ e ∈ (verts t).erase [], if prefix e a ↔ prefix e b then 0 else w e
def closeness (t : Tree) (w : Weights) (v : V) := (∑ u ∈ verts t, distance t w u v)⁻¹

inductive Metric where | close | euclidean | minimumOne deriving DecidableEq
inductive Agg where | max | min | mean | median | variance deriving DecidableEq
def listVals (t : Tree) (f : V → ℝ) := (verts t).toList.map f
def average (xs : List ℝ) := xs.sum / xs.length
def agg (a : Agg) (xs : List ℝ) : ℝ := by
  classical
  exact match a with
  | .max => xs.max?.getD 0
  | .min => xs.min?.getD 0
  | .mean => average xs
  | .median => ((xs.mergeSort (fun x y => decide (x ≤ y)))[xs.length/2]?).getD 0
  | .variance => average (xs.map fun x => (x - average xs)^2)

def Perron (t : Tree) (w : Weights) (m : Metric) (f : V → ℝ) : Prop :=
  (∀ v ∈ verts t, 0 < f v) ∧
  (∃ lam : ℝ, 0 ≤ lam ∧ ∀ v ∈ verts t, lam*f v = ∑ u ∈ verts t, edge w v u*f u) ∧
  (if m=.minimumOne then agg .min (listVals t f)=1 else (∑ v ∈ verts t, (f v)^2)=1)
def eigen (t : Tree) (w : Weights) (m : Metric) : V → ℝ := by
  classical
  exact if h : ∃ f, Perron t w m f then Classical.choose h else fun _ => 0
def stat (m : Metric) (a : Agg) (w : Weights) (t : Tree) : ℝ :=
  agg a (listVals t (if m=.close then closeness t w else eigen t w m))
def D : ℕ → Tree
  | 0 => perfect 2
  | k+1 => .fork .leaf (D k)
def U := Tree.fork (comb 2) (comb 3)
def W := Tree.fork .leaf (.fork (comb 2) (.fork (comb 2) (comb 3)))
def witness (m : Metric) (a : Agg) (imb : Bool) : Tree :=
  match m,a,imb with
  | .close,.min,false => W
  | .close,.min,true => D 0
  | .close,.median,true => D 2
  | .euclidean,.min,false => D 3
  | .euclidean,.min,true => D 0
  | .euclidean,.mean,false => D 1
  | .euclidean,.mean,true => D 0
  | .euclidean,.median,true => U
  | .minimumOne,.max,true => D 2
  | .minimumOne,.min,true => D 0
  | .minimumOne,.mean,true => D 3
  | .minimumOne,.median,true => D 5
  | .minimumOne,.variance,true => D 2
  | _,_,false => D 0
  | _,_,true => D 1

end Centrality

namespace CentralityChallenge
open Centrality Filter Topology
open scoped BigOperators

theorem finiteWitness (m : Metric) (a : Agg) (imb : Bool) :
    let t := witness m a imb
    let f := stat m a unitWeight
    if m=.close ∧ a=.min ∧ imb=false then
      tips t=8 ∧ t≠perfect 3 ∧ f t = f (perfect 3)
    else ¬isComb t ∧ (if imb then f (comb (tips t)) ≤ f t else f t ≤ f (comb (tips t))) := by
  sorry

theorem closenessFails (a : Agg) :
    ¬ Balance (stat .close a unitWeight) ∧ ¬ Imbalance (stat .close a unitWeight) := by
  sorry

theorem euclideanFails (a : Agg) :
    ¬ Balance (stat .euclidean a unitWeight) ∧ ¬ Imbalance (stat .euclidean a unitWeight) := by
  sorry

theorem minimumOneFails (a : Agg) :
    ¬ Balance (stat .minimumOne a unitWeight) ∧ ¬ Imbalance (stat .minimumOne a unitWeight) := by
  sorry

theorem weightedFails (m : Metric) (a : Agg) :
    ¬ (∀ w : Weights, (∀ v, 0 < w v) → Balance (stat m a w)) ∧
    ¬ (∀ w : Weights, (∀ v, 0 < w v) → Imbalance (stat m a w)) := by
  sorry

theorem exactClosenessTies :
    stat .close .min unitWeight W = (1/57 : ℝ) ∧ stat .close .min unitWeight (perfect 3) = (1/57 : ℝ) ∧
    stat .close .median unitWeight (D 2) = (1/30 : ℝ) ∧ stat .close .median unitWeight (comb 6) = (1/30 : ℝ) := by
  sorry
end CentralityChallenge
