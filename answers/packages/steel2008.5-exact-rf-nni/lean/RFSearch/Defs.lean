module

public import Mathlib

@[expose] public section

open scoped BigOperators

noncomputable section

namespace RFSearch

abbrev Poly := Polynomial ℝ

def moment (j : ℕ) : ℝ :=
  ∏ k ∈ Finset.range j, (2 * (k : ℝ) + 1)

def closure (p : Poly) : ℝ :=
  ∑ j ∈ p.support, p.coeff j * moment j

def basis (h : ℕ) (j : Fin (h+1)) : Poly :=
  ∏ k ∈ (Finset.univ : Finset (Fin (h+1))).erase j,
    Polynomial.C (1 / ((j.val : ℝ) - k.val)) *
      (Polynomial.X - Polynomial.C (k.val : ℝ))

def closureValues (h : ℕ) (p : Poly) : ℝ :=
  ∑ j : Fin (h+1), closure (basis h j) * p.eval (j.val : ℝ)

inductive Branch
  | leaf
  | vertex (left right : Branch)

def Branch.count : Branch → ℕ
  | .leaf => 0
  | .vertex l r => 1 + l.count + r.count

abbrev Term := ℕ × ℝ

def cutStates (x : ℝ) : Branch → List Term
  | .leaf => [(0, 1)]
  | .vertex l r =>
    let openStates := (cutStates x l).flatMap fun a =>
      (cutStates x r).map fun b => (1 + a.1 + b.1, a.2*b.2)
    openStates ++ openStates.map (fun a => (0, x*moment a.1*a.2))

def polynomialOfStates (terms : List Term) : Poly :=
  (terms.map (fun a => Polynomial.C a.2 * Polynomial.X ^ a.1)).sum

def branchFactor (x : ℝ) : Branch → Poly
  | .leaf => 1
  | .vertex l r =>
    let openPart := Polynomial.X * branchFactor x l * branchFactor x r
    openPart + Polynomial.C (x * closure openPart)

def pairClosure (a b : Poly) : ℝ :=
  closure (Polynomial.X * a * b)

def centralClosedFactor (x : ℝ) (open₁ open₂ : ℕ) : ℝ :=
  moment (open₁ + open₂ + 2) + x * moment (open₁+1) * moment (open₂+1)

def cutSum (x : ℝ) (a b c d : Branch) : ℝ :=
  ((cutStates x a).flatMap fun i =>
    (cutStates x b).flatMap fun j =>
      (cutStates x c).flatMap fun k =>
        (cutStates x d).map fun l =>
          i.2 * j.2 * k.2 * l.2 * centralClosedFactor x (i.1+j.1) (k.1+l.1)).sum

def scaledNormalizer (q : ℝ) (a b c d : Branch) : ℝ :=
  q^(a.count+b.count+c.count+d.count+1) * cutSum (1/q-1) a b c d

def swapRatio (q oldZ newZ : ℝ) (oldSplit newSplit : Bool) : ℝ :=
  (if oldSplit then q else 1) / (if newSplit then q else 1) * oldZ / newZ

def nniChanged {A : Type} (regions : Fin 4 → Set A) (selected : Set A) : Prop :=
  ∀ i, (regions i ∩ selected).Nonempty

def nontrivialQuartetPattern {A : Type} (regions : Fin 4 → Set A)
    (selected : Set A) : Prop :=
  ∃ a b c d, a ∈ regions 0 ∧ b ∈ regions 1 ∧ c ∈ regions 2 ∧ d ∈ regions 3 ∧
    a ∈ selected ∧ b ∈ selected ∧ c ∈ selected ∧ d ∈ selected

end RFSearch
