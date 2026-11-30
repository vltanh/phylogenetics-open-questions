import Mathlib

/-!
Finite split coordinates for attaching two disjoint trees.

An edge of an unrooted tree on `U`, oriented away from a reference leaf `a`,
is its nonempty side that does not contain `a`. A phylogenetic edge hierarchy
is laminar, contains every non-reference singleton and `U.erase a`.
`rootSides` explicitly constructs the local sides of the global splits after
subdividing edge `e` and attaching the other tree there.
-/
namespace GuideDegradation

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def GoodEdges (U : Finset α) (a : α) (E : Finset (Finset α)) : Prop :=
  a ∈ U ∧ ∀ c ∈ E, c.Nonempty ∧ c ⊆ U ∧ a ∉ c

def Hierarchy (U : Finset α) (a : α) (E : Finset (Finset α)) : Prop :=
  GoodEdges U a E ∧ U.erase a ∈ E ∧
  (∀ x ∈ U, x ≠ a → {x} ∈ E) ∧
  ∀ c ∈ E, ∀ d ∈ E, c ⊆ d ∨ d ⊆ c ∨ Disjoint c d

def ancestors (E : Finset (Finset α)) (e : Finset α) : Finset (Finset α) :=
  E.filter (fun c => e ⊂ c)

def positive (E : Finset (Finset α)) (e : Finset α) : Finset (Finset α) :=
  E \ ancestors E e

def negative (E : Finset (Finset α)) (e : Finset α) : Finset (Finset α) :=
  insert e (ancestors E e)

def rootSides (U : Finset α) (E : Finset (Finset α)) (e : Finset α) :
    Finset (Finset α) :=
  positive E e ∪ (negative E e).image (fun c => U \ c)

/-- An ancestor-incidence formula, independently of global split comparison. -/
def edgeLoss (E : Finset (Finset α)) (e f : Finset α) : ℕ :=
  (ancestors E f \ ancestors E e).card +
  (negative E e \ negative E f).card

def edgeDiameter (E : Finset (Finset α)) : ℕ :=
  E.sup (fun e => E.sup (edgeLoss E e))

/-- `none` is the bridge A|B. A tagged local side is the unique side of a
non-bridge global split that lies wholly within one block. -/
abbrev Split (α β : Type*) := Option (Sum (Finset α) (Finset β))

def leftTag (c : Finset α) : Split α β := some (Sum.inl c)
def rightTag (c : Finset β) : Split α β := some (Sum.inr c)

def mergeSides (P : Finset (Finset α)) (Q : Finset (Finset β)) :
    Finset (Split α β) :=
  insert none (P.image leftTag ∪ Q.image rightTag)

def merge (U : Finset α) (V : Finset β) (E : Finset (Finset α))
    (F : Finset (Finset β)) (e : Finset α) (f : Finset β) : Finset (Split α β) :=
  mergeSides (rootSides U E e) (rootSides V F f)

def canonicalSide (U : Finset α) (a : α) (c : Finset α) : Finset α :=
  if a ∈ c then U \ c else c

def restrictLeft (U : Finset α) (a : α) (T : Finset (Split α β)) :
    Finset (Finset α) :=
  (U.powerset.filter (fun c => leftTag c ∈ T)).image (canonicalSide U a)

def restrictRight (V : Finset β) (b : β) (T : Finset (Split α β)) :
    Finset (Finset β) :=
  (V.powerset.filter (fun c => rightTag c ∈ T)).image (canonicalSide V b)

def loss {γ : Type*} [DecidableEq γ] (T G : Finset γ) : ℕ := (G \ T).card

def candidates (U : Finset α) (V : Finset β) (E : Finset (Finset α))
    (F : Finset (Finset β)) : Finset (Finset (Split α β)) :=
  (E ×ˢ F).image (fun p => merge U V E F p.1 p.2)

def Optimal {γ : Type*} [DecidableEq γ] (C : Finset (Finset γ))
    (G T : Finset γ) : Prop := T ∈ C ∧ ∀ R ∈ C, loss T G ≤ loss R G

def localTrivial (U : Finset α) : Finset (Finset α) := U.image (fun x => {x})

def fixedSplits (U : Finset α) (V : Finset β) : Finset (Split α β) :=
  mergeSides (localTrivial U) (localTrivial V)

/-- The smaller side size of a split, for two blocks of equal size `k`. -/
def balance (k : ℕ) : Split α β → ℕ
  | none => k
  | some (Sum.inl c) => min c.card (2*k - c.card)
  | some (Sum.inr c) => min c.card (2*k - c.card)

def Centroid (k : ℕ) (T : Finset (Split α β)) (s : Split α β) : Prop :=
  s ∈ T ∧ ∀ t ∈ T, balance k t ≤ balance k s

/-- Every possible output of one exact-constraint, two-block centroid step.
The only branch used in the theorem has the uniquely balanced bridge. On
other inputs this deliberately leaves the pipeline unspecified. -/
noncomputable def stepOutputs (k : ℕ) (C : Finset (Finset (Split α β)))
    (G T : Finset (Split α β)) : Finset (Finset (Split α β)) := by
  classical
  exact if (∀ s, Centroid k T s ↔ s = none) then C.filter (Optimal C G) else ∅

/-- Canonical caterpillar with `m+2` leaves, reference leaf zero. -/
def catTaxa (m : ℕ) : Finset ℕ := range (m+2)
def catSingletons (m : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 (m+1)).image (fun i => {i})
def suffix (m j : ℕ) : Finset ℕ := Icc j (m+1)
def catChain (m : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 m).image (suffix m)
def catEdges (m : ℕ) : Finset (Finset ℕ) := catSingletons m ∪ catChain m
def catNear (m : ℕ) : Finset ℕ := suffix m 1
def catFar (m : ℕ) : Finset ℕ := {m+1}
def catLeft (m : ℕ) : Finset (Finset ℕ) :=
  localTrivial (catTaxa m) ∪ catChain m
def catRight (m : ℕ) : Finset (Finset ℕ) :=
  localTrivial (catTaxa m) ∪ (Icc 1 m).image (fun j => range (j+1))

def extremalSequence (m : ℕ) : ℕ → Finset (Split ℕ ℕ)
  | 0 => merge (catTaxa m) (catTaxa m) (catEdges m) (catEdges m) (catNear m) (catNear m)
  | _+1 => merge (catTaxa m) (catTaxa m) (catEdges m) (catEdges m) (catFar m) (catFar m)

end GuideDegradation
