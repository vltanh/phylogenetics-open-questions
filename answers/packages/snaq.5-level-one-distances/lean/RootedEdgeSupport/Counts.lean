module

public import RootedEdgeSupport.Defs
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


variable {E : Type u} {F : Type v} {K : Type w} [DecidableEq K]

def copies (R : Finset E) (a : E → K) (k : K) : Finset E :=
  R.filter fun e => a e = k

def overlap (R : Finset E) (S : Finset F) (a : E → K) (b : F → K) : ℕ :=
  ∑ k ∈ keys R a, min (copies R a k).card (copies S b k).card

def fraction (n m : ℕ) : ℚ := (min n m : ℕ) / (n : ℚ)

def share (R : Finset E) (S : Finset F) (a : E → K) (b : F → K) (e : E) : ℚ :=
  fraction (copies R a (a e)).card (copies S b (a e)).card

universe z

def support {B : Type z} (R : Finset E) (a : E → K) (I : Finset B) (w : B → ℚ)
    (S : B → Finset F) (b : B → F → K) (e : E) : ℚ :=
  (∑ i ∈ I, w i * share R (S i) a (b i) e) / (∑ i ∈ I, w i)

end RootedEdgeSupport
