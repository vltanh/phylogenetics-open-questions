module

public import Mathlib

@[expose] public section

namespace LoanCriteria

def InteriorConnected {V S : Type*} (adj : V → V → Prop) (color : V → S) : Prop :=
  ∀ u v, color u = color v →
    Relation.ReflTransGen (fun x y => adj x y ∧ color x = color y) u v

def ComponentConditions {L V S : Type*} (adj : V → V → Prop)
    (contact : L → L → Prop) (parent : L → V) (tip : L → S) (color : V → S) :
    Prop :=
  InteriorConnected adj color ∧
    (∀ x, (∃ v, color v = tip x) → ∃ y, color (parent y) = tip y ∧
      Relation.ReflTransGen (fun u v => contact u v ∧ tip u = tip v) x y) ∧
    (∀ x y, tip x = tip y → (∀ v, color v ≠ tip x) →
      Relation.ReflTransGen (fun u v => contact u v ∧ tip u = tip v) x y)

def TerminalHistory {L V S : Type*} (adj : V → V → Prop)
    (contact : L → L → Prop) (parent : L → V) (tip : L → S) (color : V → S)
    (loanParent : L → Option L) : Prop :=
  InteriorConnected adj color ∧
    (∀ x y, loanParent x = some y → contact x y ∧ tip x = tip y) ∧
    (∀ x, ∃ y, loanParent y = none ∧
      Relation.ReflTransGen (fun u v => loanParent u = some v) x y) ∧
    (∀ x, loanParent x = none → (∃ v, color v = tip x) → color (parent x) = tip x) ∧
    (∀ s, (∃ x, tip x = s) → (∀ v, color v ≠ s) → ∃! x, tip x = s ∧ loanParent x = none)

def loanCount {L : Type*} [Fintype L] (loanParent : L → Option L) : ℕ :=
  (Finset.univ.filter fun x => (loanParent x).isSome = true).card

noncomputable def predictedLoans {L V S : Type*} [Fintype L] [Fintype S]
    (parent : L → V) (tip : L → S) (color : V → S) : ℕ := by
  classical
  exact (Finset.univ.filter fun x => color (parent x) ≠ tip x).card -
    (Finset.univ.filter fun s => ∀ v, color v ≠ s).card

def pathAdj {n : ℕ} (u v : Fin n) : Prop :=
  u.val + 1 = v.val ∨ v.val + 1 = u.val

def allowedBy {n : ℕ} (edges : Finset (Fin n × Fin n)) (u v : Fin n) : Prop :=
  (u, v) ∈ edges ∨ (v, u) ∈ edges

def sortedEdges {n : ℕ} (edges : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ edges, e.1 < e.2

def fitsUnder {n k r : ℕ} (genetic : Fin n → Fin k)
    (characters : Fin r → Fin n → Bool) (edges : Finset (Fin n × Fin n))
    (budget : ℕ) : Prop :=
  ∃ colors : Fin r → Fin k → Bool, ∃ histories : Fin r → Fin n → Option (Fin n),
    (∀ q, TerminalHistory pathAdj (allowedBy edges) genetic (characters q)
      (colors q) (histories q)) ∧ (∑ q : Fin r, loanCount (histories q)) ≤ budget

def fiveParents : Fin 5 → Fin 3 := ![0, 0, 1, 2, 2]
def sixParents : Fin 6 → Fin 4 := ![0, 0, 1, 2, 3, 3]
def fiveCharacters (q : Fin 4) (x : Fin 5) : Bool :=
  (![![false, true, false, true, false],
      ![false, true, true, true, false],
      ![false, true, false, false, true],
      ![false, true, true, false, true]] : Fin 4 → Fin 5 → Bool) q x
def sixCharacters (q : Fin 3) (x : Fin 6) : Bool :=
  (![![false, true, true, true, false, false],
      ![false, false, true, false, false, true],
      ![false, true, true, false, true, true]] : Fin 3 → Fin 6 → Bool) q x

/-- Cost with multiplicity t on the middle six-leaf pattern. -/
def weightedFits (A : Finset (Fin 6 × Fin 6)) (t b : ℕ) : Prop :=
  ∃ c : Fin 3 → Fin 4 → Bool, ∃ f : Fin 3 → Fin 6 → Option (Fin 6),
    (∀ q, TerminalHistory pathAdj (allowedBy A) sixParents (sixCharacters q) (c q) (f q)) ∧
      loanCount (f 0) + t * loanCount (f 1) + loanCount (f 2) ≤ b

end LoanCriteria
