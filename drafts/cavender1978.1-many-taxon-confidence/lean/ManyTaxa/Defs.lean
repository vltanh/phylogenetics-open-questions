module
public import Mathlib
@[expose] public noncomputable section
namespace ManyTaxa
open scoped BigOperators
inductive Tree where
 | tip (i : ℕ)
 | fork (left right : Tree)
deriving DecidableEq
def labels : Tree → List ℕ
 | .tip i => [i]
 | .fork l r => labels l ++ labels r
def clades : Tree → Finset (Finset ℕ)
 | .tip i => {{i}}
 | .fork l r => insert (labels (.fork l r)).toFinset (clades l ∪ clades r)
def good (n : ℕ) (t : Tree) :=
  (labels t).Nodup ∧ (labels t).toFinset = (Finset.range n).erase 0
structure Quartet where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq
def legal (n : ℕ) (q : Quartet) :=
  [q.a,q.b,q.c,q.d].Nodup ∧ ∀ i∈[q.a,q.b,q.c,q.d], i<n
def separates (s : Finset ℕ) (a b c d : ℕ) :=
  a∈s ∧ b∈s ∧ c∉s ∧ d∉s
def displays (t : Tree) (q : Quartet) :=
  ∃ s∈clades t, separates s q.a q.b q.c q.d ∨ separates s q.c q.d q.a q.b
def defines (n : ℕ) (t : Tree) (Q : Finset Quartet) :=
  (∀ q∈Q, legal n q ∧ displays t q) ∧
  ∀ t', good n t' → (∀ q∈Q, displays t' q) → clades t'=clades t

def weight {Ω : Type*} (w : Ω → ℝ) (s : Finset Ω) := ∑ z∈s,w z
def successes (n i : ℕ) (p : ℝ) := (n.choose i : ℝ)*p^i*(1-p)^(n-i)
def tail (n k : ℕ) (p : ℝ) := ∑ i ∈ Finset.Icc k n, successes n i p
def signProb (u v : ℕ) := tail v u (1/2)
def signMass (m v u : ℕ) (plus minus : ℝ) :=
  (m.choose v:ℝ)*(v.choose u:ℝ)*plus^u*minus^(v-u)*(1-plus-minus)^(m-v)
def signFail (m : ℕ) (plus minus α : ℝ) :=
  ∑ v∈Finset.range (m+1), ∑ u∈(Finset.range (v+1)).filter (fun u => α<signProb u v),
    signMass m v u plus minus
def evidencePower (n m : ℕ) (α Δ : ℝ) :=
  2*(n-3:ℕ)*Real.exp (-(m:ℝ)*(Δ-Real.sqrt (8*Real.log (1/α)/m))^2/8)
def passMargin (n k : ℕ) (α : ℝ) := tail n k (1/4)≤α
def productDelta (H s : ℝ) := H-H*s^2
def feasible {E K : ℕ} (A : Fin K → Fin E → ℤ) (w : Fin K → ℚ) :=
  ∃ x : Fin E → ℝ, ∀ i, (∑ e,(A i e:ℝ)*x e)≤Real.log (w i)
def certificate {E K : ℕ} (A : Fin K → Fin E → ℤ) (w : Fin K → ℚ)
    (y : Fin K → ℕ) :=
  (∀ e, ∑ i,(y i:ℤ)*A i e=0) ∧ (∏ i,w i^(y i))<1
end ManyTaxa
