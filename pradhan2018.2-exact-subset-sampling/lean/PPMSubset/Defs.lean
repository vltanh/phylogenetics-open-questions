import Mathlib

open scoped BigOperators

namespace PPMSubset
noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

abbrev Family (α β : Type*) := β → Finset α

def children (p : α → β) (v : β) : Finset α :=
  Finset.univ.filter (fun x => p x = v)

def Owners (C : Family α β) (x : α) : Finset β :=
  Finset.univ.filter (fun v => x ∈ C v)

def Support (C : Family α β) : Finset α :=
  Finset.univ.biUnion C

def Rank (C : Family α β) : ℕ := ∑ v, (C v).card

def Partition (C : Family α β) : Prop := ∀ x, ∃! v, x ∈ C v

def Admissible (a : β → Finset α → Prop) (C : Family α β) : Prop :=
  ∀ v, a v (C v)

def FeasibleParent (a : β → Finset α → Prop) (p : α → β) : Prop :=
  Admissible a (children p)

noncomputable def parentOf (C : Family α β) (h : Partition C) (x : α) : β :=
  Classical.choose (h x).exists

noncomputable def parentCount (a : β → Finset α → Prop) : ℕ := by
  classical
  exact Fintype.card {p : α → β // FeasibleParent a p}

noncomputable def familyCount (a : β → Finset α → Prop) : ℤ := by
  classical
  exact ∑ C : Family α β, if Admissible a C ∧ Partition C then 1 else 0

noncomputable def localPoly (a : β → Finset α → Prop) (v : β) (S : Finset α) :
    Polynomial ℤ := by
  classical
  exact ∑ C : Finset α, if a v C ∧ C ⊆ S then Polynomial.monomial C.card 1 else 0

noncomputable def rankedProduct (a : β → Finset α → Prop) (S : Finset α) : ℤ :=
  (∏ v, localPoly a v S).coeff (Fintype.card α)

noncomputable def mobiusCount (a : β → Finset α → Prop) : ℤ :=
  ∑ D : Finset α, (-1 : ℤ) ^ D.card * rankedProduct a (Finset.univ \ D)

/-- An observed root is vertex 0; child x has vertex number x+1. -/
def Ranked (n : ℕ) (p : Fin n → Fin (n + 1)) : Prop :=
  ∀ x, (p x).val ≤ x.val

noncomputable def parentStep (n : ℕ) (p : Fin n → Fin (n + 1)) (v : ℕ) : ℕ :=
  if h : 0 < v ∧ v ≤ n then (p ⟨v - 1, by omega⟩).val else 0

/-- Finite functional arborescence semantics: each vertex reaches the root. -/
def Rooted (n : ℕ) (p : Fin n → Fin (n + 1)) : Prop :=
  ∀ v, v ≤ n → ∃ k, (parentStep n p)^[k] v = 0

def sumCondition {n : ℕ} {σ : Type*} (f : Fin (n + 1) → σ → ℚ)
    (v : Fin (n + 1)) (C : Finset (Fin n)) : Prop :=
  ∀ s, ∑ x ∈ C, f x.succ s ≤ f v s

def ppmLocal {n : ℕ} {σ : Type*} (f : Fin (n + 1) → σ → ℚ)
    (v : Fin (n + 1)) (C : Finset (Fin n)) : Prop :=
  (∀ x ∈ C, v.val ≤ x.val) ∧ sumCondition f v C

/-- A generic completion count conditioned on an observed finite prefix. -/
noncomputable def completions {Ω : Type*} [Fintype Ω]
    (P : Ω → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

/-- Rational probability of a finite sequence of count-guided choices. -/
def pathMass : List ℚ → ℚ
  | [] => 1
  | [_] => 1
  | a :: b :: rest => (b / a) * pathMass (b :: rest)

noncomputable def prefixCount {n : ℕ} {γ : Type*} [Fintype γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) (k : ℕ) : ℕ :=
  completions (fun q => P q ∧ ∀ i, i.val < k → q i = p i)

/-- The single-sample family in which rejection has factorial expected attempts. -/
def separationFreq (n : ℕ) (v : Fin (n + 1)) (_ : Unit) : ℚ :=
  1 - (v.val : ℚ) / (2 * (n + 1))

def chainParent (n : ℕ) (x : Fin n) : Fin (n + 1) := x.castSucc

end
end PPMSubset
