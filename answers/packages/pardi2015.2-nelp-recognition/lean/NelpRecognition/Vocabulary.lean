module

public import NelpRecognition.Metric
public import NelpRecognition.Inference

set_option autoImplicit false

@[expose] public noncomputable section
namespace NelpRecognition
open NelpRecognition.Metric Finset
open scoped Classical

variable {n m : ℕ}

def isSignature (N : Network n m) (S : Finset (FullTreeCode m)) : Prop :=
  ∀ D, Displays N D ↔ D ∈ S

def forksAt (S : Finset (FullTreeCode m)) (x : Fin m) : Finset ℝ :=
  S.biUnion fun D => (univ.erase x).image (D.2 x)

def catalogueDepths (S : Finset (FullTreeCode m)) : Finset ℝ :=
  insert 0 (univ.biUnion fun x => S.biUnion fun D => univ.image (D.2 x))

def alphabet (S : Finset (FullTreeCode m)) : Finset ℝ :=
  let U := catalogueDepths S
  ((U ×ˢ U).image (fun z => z.2-z.1)).filter (fun x => 0 < x)

def footprint (p : Fin m → Metric.WeightedPath n) : Finset (Step n) :=
  univ.biUnion fun x => (p x).toFinset

def labelsCode (p : Fin m → Metric.WeightedPath n) : FullTreeCode m :=
  (fun x => Metric.pathLength (p x),fun x y => commonPrefixLength (p x) (p y))

def pathsMap (N : Network n m) (p : Fin m → Metric.WeightedPath n) : Prop :=
  (∀ x, follows N.graph N.graph.root (N.labels x) (p x)) ∧
    ∀ x y, compatible (p x) (p y)

def templates (N : Network n m) : Patterns (Step n) (FullTreeCode m) :=
  {w | ∃ p, pathsMap N p ∧ w = (footprint p,labelsCode p)}

def withOptions (N : Network n m) (s : Step n → Bool) : Graph n where
  vertices := N.graph.vertices
  root := N.graph.root
  weights a b := (N.graph.weights a b).filter fun w => s (a,w,b) = true

def restrictedImage (N : Network n m) (s : Step n → Bool) (D : FullTreeCode m) : Prop :=
  ∃ p : Fin m → Metric.WeightedPath n,
    (∀ x, follows (withOptions N s) N.graph.root (N.labels x) (p x)) ∧
    (∀ x y, compatible (p x) (p y)) ∧ labelsCode p = D

end NelpRecognition
