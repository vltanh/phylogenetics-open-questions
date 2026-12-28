import Mathlib

noncomputable section
open Finset
namespace PosteriorMask

/-- The instruction word is left-only, paired, then right-only. -/
inductive Step where
  | left | pair | right
  deriving DecidableEq

def history (n m : ℕ) : List Step :=
  List.replicate (n-m) Step.left ++ List.replicate m Step.pair ++
    List.replicate (n-m) Step.right

def phaseWeight (r t p a : ℝ) (l m d : ℕ) : ℝ :=
  (1-r) * (r*p)^l * (1-t) * (t*a)^m * (1-r) * (r*p)^d

def pathWeight (r t p a : ℝ) (n m : ℕ) : ℝ :=
  phaseWeight r t p a (n-m) m (n-m)

def commonWeight (r t p : ℝ) (n : ℕ) : ℝ :=
  (1-r)^2 * (1-t) * (r*p)^(2*n)

def posterior (n : ℕ) (w : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  (∑ m ∈ S, w m) / (∑ m ∈ range (n+1), w m)

/-- M-state DP cells at the ends of paired emission steps. -/
def matchCells (n m : ℕ) : Finset (ℕ × ℕ) :=
  (range m).image (fun j => (n-m+j+1, j+1))

def matchUnion (n : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  S.biUnion (matchCells n)

/-- Other state layers are left unrestricted, which only helps a mask. -/
def retained (n : ℕ) (W : Finset (ℕ × ℕ)) : Finset ℕ :=
  (range (n+1)).filter (fun m => matchCells n m ⊆ W)

def triangular (q : ℕ) : ℕ := ∑ m ∈ range q, m

def geometricSum (ρ : ℝ) (q : ℕ) : ℝ := ∑ m ∈ range q, ρ^m

/-- The two groups in the half-L1 distance from uniform to conditioning on q states. -/
def conditionedTV (N q : ℝ) : ℝ :=
  (q * |1/q-1/N| + (N-q)*|1/N|) / 2

end PosteriorMask
