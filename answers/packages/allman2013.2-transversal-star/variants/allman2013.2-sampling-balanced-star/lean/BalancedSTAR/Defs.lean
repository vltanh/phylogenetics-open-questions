import Mathlib

/-! Canonical definitions. The Challenge contains this block verbatim.
This project is a source-reviewed draft; no Lean compilation has been performed. -/

-- BEGIN SHARED DEFINITIONS
namespace BalancedSTAR

open scoped BigOperators

inductive RTree (α : Type*) where
  | leaf : α → RTree α
  | fork : RTree α → RTree α → RTree α
  deriving DecidableEq, Repr

namespace RTree

variable {α : Type*} [DecidableEq α]

def leaves : RTree α → Finset α
  | .leaf a => {a}
  | .fork l r => leaves l ∪ leaves r

def WellFormed : RTree α → Prop
  | .leaf _ => True
  | .fork l r => WellFormed l ∧ WellFormed r ∧ Disjoint (leaves l) (leaves r)

def optLeaves : Option (RTree α) → Finset α
  | none => ∅
  | some t => leaves t

def join : Option (RTree α) → Option (RTree α) → Option (RTree α)
  | none, r => r
  | l, none => l
  | some l, some r => some (.fork l r)

def prune (keep : α → Prop) [DecidablePred keep] : RTree α → Option (RTree α)
  | .leaf a => if keep a then some (.leaf a) else none
  | .fork l r => join (prune keep l) (prune keep r)

/-- Depth of the MRCA from the root; zero when the pair is not present. -/
def pairDepth (t : RTree α) (a b : α) : ℕ :=
  match t with
  | .leaf _ => 0
  | .fork l r =>
      if a ∈ leaves l ∧ b ∈ leaves l then pairDepth l a b + 1
      else if a ∈ leaves r ∧ b ∈ leaves r then pairDepth r a b + 1
      else 0

def optDepth (t : Option (RTree α)) (a b : α) : ℕ :=
  match t with
  | none => 0
  | some t => pairDepth t a b

/-- A retained strict ancestor: the pair is in one child and the other is occupied. -/
def cutCount (keep : α → Prop) [DecidablePred keep]
    (L R : Finset α) (a b : α) : ℕ :=
  if (a ∈ L ∧ keep a) ∧ (b ∈ L ∧ keep b) ∧ (∃ x ∈ R, keep x)
  then 1 else 0

def keptDepth (keep : α → Prop) [DecidablePred keep] (t : RTree α) (a b : α) : ℕ :=
  match t with
  | .leaf _ => 0
  | .fork l r => keptDepth keep l a b + keptDepth keep r a b +
      cutCount keep (leaves l) (leaves r) a b +
      cutCount keep (leaves r) (leaves l) a b

end RTree

noncomputable def ind (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

noncomputable def mean {Ω : Type*} [Fintype Ω] (p f : Ω → ℝ) : ℝ :=
  ∑ x, p x * f x

noncomputable def risk {Ω : Type*} [Fintype Ω]
    (p f : Ω → ℝ) (μ : ℝ) : ℝ := mean p (fun x => (f x - μ) ^ 2)

section Selectors

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A : S → Type*} [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]

def chosen (x : ∀ s, A s) (s : S) : Sigma A := ⟨s, x s⟩

def sampleSet (x : ∀ s, A s) : Finset (Sigma A) :=
  Finset.univ.image (chosen x)

noncomputable def selectorMass (w : ∀ s, A s → ℝ) (x : ∀ s, A s) : ℝ :=
  ∏ s, w s (x s)

noncomputable def cladeMass (w : ∀ s, A s → ℝ)
    (C : Finset (Sigma A)) (s : S) : ℝ :=
  ∑ u, w s u * ind (Sigma.mk s u ∈ C)

def others (a b : S) : Finset S := (Finset.univ.erase a).erase b

noncomputable def branchScore (L R : Finset (Sigma A))
    (a b : S) (x : ∀ s, A s) : ℝ :=
  ind (chosen x a ∈ L) * ind (chosen x b ∈ L) *
    (1 - ∏ s ∈ others a b, (1 - ind (chosen x s ∈ R)))

noncomputable def branchFormula (w : ∀ s, A s → ℝ)
    (L R : Finset (Sigma A)) (a b : S) : ℝ :=
  cladeMass w L a * cladeMass w L b *
    (1 - ∏ s ∈ others a b, (1 - cladeMass w R s))

noncomputable def depthFormula (w : ∀ s, A s → ℝ)
    (t : RTree (Sigma A)) (a b : S) : ℝ :=
  match t with
  | .leaf _ => 0
  | .fork l r => depthFormula w l a b + depthFormula w r a b +
      branchFormula w l.leaves r.leaves a b +
      branchFormula w r.leaves l.leaves a b

noncomputable def selectedDistance (t : RTree (Sigma A))
    (a b : S) (x : ∀ s, A s) : ℝ :=
  2 * (Fintype.card S : ℝ) - 2 *
    (RTree.optDepth (t.prune (fun u => u ∈ sampleSet x))
      (chosen x a) (chosen x b) : ℝ)

noncomputable def balancedDistance (w : ∀ s, A s → ℝ)
    (t : RTree (Sigma A)) (a b : S) : ℝ :=
  mean (selectorMass w) (selectedDistance t a b)

noncomputable def distanceFormula (w : ∀ s, A s → ℝ)
    (t : RTree (Sigma A)) (a b : S) : ℝ :=
  2 * (Fintype.card S : ℝ) - 2 * depthFormula w t a b

end Selectors

namespace Examples

open RTree

/-- Leaves 0,1 are two individuals of A; leaves 2,3 represent B,C. -/
def t₁ : RTree (Fin 4) := .fork (.fork (.leaf 0) (.leaf 1)) (.fork (.leaf 2) (.leaf 3))

def t₂ : RTree (Fin 4) := .fork (.fork (.fork (.leaf 0) (.leaf 2)) (.leaf 1)) (.leaf 3)

noncomputable def rawPair (t : RTree (Fin 4)) (a b : Fin 4) : ℝ :=
  8 - 2 * (pairDepth t a b : ℝ)

noncomputable def rawAB (t : RTree (Fin 4)) : ℝ := (rawPair t 0 2 + rawPair t 1 2) / 2

noncomputable def rawBC (t : RTree (Fin 4)) : ℝ := rawPair t 2 3

noncomputable def selectedPair (t : RTree (Fin 4)) (removed a b : Fin 4) : ℝ :=
  6 - 2 * (optDepth (prune (fun u => u ≠ removed) t) a b : ℝ)

noncomputable def balancedAB (t : RTree (Fin 4)) : ℝ :=
  (selectedPair t 1 0 2 + selectedPair t 0 1 2) / 2

noncomputable def balancedBC (t : RTree (Fin 4)) : ℝ :=
  (selectedPair t 1 2 3 + selectedPair t 0 2 3) / 2

end Examples

end BalancedSTAR
-- END SHARED DEFINITIONS
