module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DistanceSplit

/- Finite separator calculus. A face deletes one of five distinct taxa. -/
def face {α : Type*} [DecidableEq α] (x : Fin 5 ↪ α) (i : Fin 5) : Finset α :=
  (Finset.univ.erase i).map x

abbrev Crossing {α : Type*} [DecidableEq α] (c : α → Bool) (q : Finset α) : Prop :=
  (q.filter (fun a => c a = true)).card = 2

abbrev LocalCrossing (c : Fin 5 → Bool) (i : Fin 5) : Prop :=
  ((Finset.univ.erase i).filter (fun j => c j = true)).card = 2

/-- The five-taxon inference calculus. The third-B constructor permits an already
derived B-face. The published rule is the subcase where that face is an initial seed. -/
inductive BClosure {α : Type*} [DecidableEq α]
    (seed : Finset α → Prop) (separated : (Fin 5 ↪ α) → Fin 5 → Prop) :
    Finset α → Prop
  | initial {q : Finset α} : seed q → BClosure seed separated q
  | ofThird (x : Fin 5 ↪ α) (k : Fin 5) (hk₀ : k ≠ 0) (hk₄ : k ≠ 4)
      (h₀ : BClosure seed separated (face x 0))
      (h₄ : BClosure seed separated (face x 4))
      (hₖ : BClosure seed separated (face x k)) (i : Fin 5) :
      BClosure seed separated (face x i)
  | ofSeparated (x : Fin 5 ↪ α) (k : Fin 5) (hk₀ : k ≠ 0) (hk₄ : k ≠ 4)
      (h₀ : BClosure seed separated (face x 0))
      (h₄ : BClosure seed separated (face x 4))
      (hsep : separated x k) (i : Fin 5) :
      BClosure seed separated (face x i)

/- Exact quartet mixtures. The common pendant sum is p, the positive middle
path length is t, and top is the unrooted topology in a displayed state. -/
def statePair {S : Type*} (p t : S → ℝ) (top : S → Fin 3) (s : S) (i : Fin 3) : ℝ :=
  p s + if top s = i then 0 else 2 * t s

def meanPair {S : Type*} [Fintype S] (w p t : S → ℝ)
    (top : S → Fin 3) (i : Fin 3) : ℝ := ∑ s, w s * statePair p t top s i

def commonBase {S : Type*} [Fintype S] (w p t : S → ℝ) : ℝ :=
  ∑ s, w s * (p s + 2 * t s)

def internalContribution {S : Type*} [Fintype S] (w t : S → ℝ)
    (top : S → Fin 3) (i : Fin 3) : ℝ :=
  ∑ s, if top s = i then w s * t s else 0

def FourPointAt (S : Fin 3 → ℝ) (i j k : Fin 3) : Prop :=
  S i ≤ S j ∧ S j = S k

/- Independent parental switching and its polynomial representation. -/
def switchingWeight {H : Type*} [Fintype H] (g : H → ℝ) (s : H → Bool) : ℝ :=
  ∏ h, if s h then g h else 1 - g h

def boundary {H : Type*} (s : H → Bool) : H → ℝ := fun h => if s h then 1 else 0

def pathLength {H E : Type*} [Fintype E]
    (c : (H → Bool) → E → ℝ) (l : E → ℝ) (s : H → Bool) : ℝ :=
  ∑ e, c s e * l e

def switchingWeightPoly {H E : Type*} [Fintype H] (s : H → Bool) :
    MvPolynomial (H ⊕ E) ℝ :=
  ∏ h, if s h then MvPolynomial.X (Sum.inl h) else 1 - MvPolynomial.X (Sum.inl h)

def pathPoly {H E : Type*} [Fintype E]
    (c : (H → Bool) → E → ℝ) (s : H → Bool) : MvPolynomial (H ⊕ E) ℝ :=
  ∑ e, MvPolynomial.C (c s e) * MvPolynomial.X (Sum.inr e)

def pairPoly {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (i : Fin 3) : MvPolynomial (H ⊕ E) ℝ :=
  ∑ s : H → Bool, switchingWeightPoly s *
    (pathPoly p s + if top s = i then 0 else 2 * pathPoly t s)

def differencePoly {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (i j : Fin 3) : MvPolynomial (H ⊕ E) ℝ := pairPoly p t top i - pairPoly p t top j

def pairLeft : Fin 3 → Fin 3 := ![0, 0, 1]
def pairRight : Fin 3 → Fin 3 := ![1, 2, 2]

/-- Q indexes exactly those quartets with at least two displayed topologies. -/
def exceptionPoly {Q H E : Type*} [Fintype Q] [Fintype H] [DecidableEq H] [Fintype E]
    (p t : Q → (H → Bool) → E → ℝ) (top : Q → (H → Bool) → Fin 3) :
    MvPolynomial (H ⊕ E) ℝ :=
  ∏ q, ∏ k : Fin 3, differencePoly (p q) (t q) (top q) (pairLeft k) (pairRight k)

end DistanceSplit
