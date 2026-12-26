import Mathlib

open scoped BigOperators

namespace DCJSeparators

structure Matching (E : Type) where
  mate : E → E
  involutive : Function.Involutive mate

def Matching.block {E : Type} [DecidableEq E] (M : Matching E) (i : E) : Finset E :=
  {i, M.mate i}

def DCJ {E : Type} [DecidableEq E] (A B : Matching E) : Prop :=
  A ≠ B ∧ ∃ ends : Finset E,
    (∀ i ∈ ends, A.mate i ∈ ends ∧ B.mate i ∈ ends) ∧
    (∀ i ∉ ends, A.mate i = B.mate i) ∧
    (ends.image A.block).card ≤ 2 ∧ (ends.image B.block).card ≤ 2

structure History {E : Type} [DecidableEq E] (A B : Matching E) (k : ℕ) where
  states : Fin (k + 1) → Matching E
  begins : states 0 = A
  finishes : states (Fin.last k) = B
  steps : ∀ i : Fin k, DCJ (states i.castSucc) (states i.succ)

noncomputable def distance {E : Type} [DecidableEq E] (A B : Matching E) : ℕ :=
  sInf {k : ℕ | Nonempty (History A B k)}

abbrev Remaining {E : Type} [DecidableEq E] (fixed : Finset E) :=
  {e : E // e ∉ fixed}

def Agrees {E : Type} [DecidableEq E] {fixed : Finset E}
    (spec : Matching (↥fixed)) (M : Matching E) : Prop :=
  ∀ e : ↥fixed, M.mate e.val = (spec.mate e).val

def SameAfterDeletion {E : Type} [DecidableEq E] (fixed : Finset E)
    (M : Matching E) (R : Matching (Remaining fixed)) : Prop :=
  ∀ e : Remaining fixed, M.mate e.val = (R.mate e).val

noncomputable def score {E V : Type} [DecidableEq E] (edges : Finset (V × V))
    (x : V → Matching E) : ℕ :=
  ∑ e ∈ edges, distance (x e.1) (x e.2)

def Extends {E V : Type} (x : V → Matching E) (prescribed : V → Option (Matching E)) : Prop :=
  ∀ v genome, prescribed v = some genome → x v = genome

noncomputable def optimal {E V : Type} [DecidableEq E] (edges : Finset (V × V))
    (prescribed : V → Option (Matching E)) : ℕ :=
  sInf {k : ℕ | ∃ x : V → Matching E, Extends x prescribed ∧ score edges x = k}

def EdgeConnected {V : Type} [DecidableEq V] (edges : Finset (V × V)) : Prop :=
  ∀ u v, Relation.ReflTransGen (fun a b => (a, b) ∈ edges ∨ (b, a) ∈ edges) u v

noncomputable def active {E : Type} [Fintype E] (root : Matching E)
    (observed : Finset (Matching E)) : Finset E := by
  classical
  exact Finset.univ.filter fun e => ∃ x ∈ observed, x.mate e ≠ root.mate e

/-- Local rows carry costs, static boundary sets, and the genomes assigned to
    them. Only these state choices are shared by the piece-score expression. -/
structure RegionRows (I W M : Type) [DecidableEq W] where
  Label : I → Type
  boundary : I → Finset W
  allowed : W → M → Prop
  atBoundary : ∀ i, Label i → W → M
  rowCost : ∀ i, Label i → ℕ

noncomputable def localBest {I W M : Type} [DecidableEq W]
    (rows : RegionRows I W M) (assignment : W → M) (i : I) : ℕ :=
  sInf {v : ℕ | ∃ x : rows.Label i, rows.rowCost i x = v ∧
    ∀ w ∈ rows.boundary i, rows.atBoundary i x w = assignment w}

noncomputable def joinedBest {I W M : Type} [Fintype I] [DecidableEq W]
    (rows : RegionRows I W M) : ℕ :=
  sInf {v : ℕ | ∃ (xs : ∀ i, rows.Label i) (assignment : W → M),
    (∀ w, rows.allowed w (assignment w)) ∧
    (∀ i w, w ∈ rows.boundary i → rows.atBoundary i (xs i) w = assignment w) ∧
    v = ∑ i : I, rows.rowCost i (xs i)}

noncomputable def steinerBest {E : Type} [Fintype E] [DecidableEq E]
    (observed : Finset (Matching E)) : ℕ := by
  classical
  exact sInf {k : ℕ | ∃ (states : Finset (Matching E)) (edges : Finset (Matching E × Matching E)),
    observed ⊆ states ∧ (∀ a b, (a, b) ∈ edges → a ∈ states ∧ b ∈ states ∧ DCJ a b) ∧
    (∀ a ∈ states, ∀ b ∈ states,
      Relation.ReflTransGen (fun x y => (x, y) ∈ edges ∨ (y, x) ∈ edges) a b) ∧
    edges.card = k}

noncomputable def topologyBest {E : Type} [Fintype E] [DecidableEq E]
    (observed : Finset (Matching E)) : ℕ :=
  sInf {k : ℕ | ∃ (n : ℕ) (edges : Finset (Fin n × Fin n)) (x : Fin n → Matching E),
    EdgeConnected edges ∧ (∀ a ∈ observed, ∃ v, x v = a) ∧ score edges x = k}

end DCJSeparators
