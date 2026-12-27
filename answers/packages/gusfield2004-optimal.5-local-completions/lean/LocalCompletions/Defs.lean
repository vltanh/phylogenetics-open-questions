module

public import Mathlib.Tactic

set_option autoImplicit false

@[expose] public section

namespace LocalCompletionsChallenge

abbrev Partial (R C : Type*) := R → C → Option Bool
abbrev Complete (R C : Type*) := R → C → Bool

variable {R C : Type*}

def Allows (observed : Option Bool) (b : Bool) : Prop :=
  ∀ a, observed = some a → a = b

def Completes (U : Partial R C) (X : Complete R C) : Prop :=
  ∀ r i, Allows (U r i) (X r i)

/-- The all-zero root supplies the fourth pattern. -/
def required (k : Fin 3) : Bool × Bool :=
  if k = 0 then (false, true) else if k = 1 then (true, false) else (true, true)

def Conflict (X : Complete R C) (i j : C) : Prop :=
  ∀ k : Fin 3, ∃ r, (X r i, X r j) = required k

def PossibleConflict (U : Partial R C) (i j : C) : Prop :=
  ∃ X, Completes U X ∧ Conflict X i j

def Linked (X : Complete R C) : C → C → Prop :=
  Relation.ReflTransGen (Conflict X)

def NontrivialAt (X : Complete R C) (i : C) : Prop :=
  ∃ j, Conflict X i j

def SameWitness (X : Complete R C) (i j : C) (Q : Set R) : Prop :=
  ∃ k : Fin 3, ∀ r, r ∈ Q ↔ (X r i, X r j) = required k

variable [LinearOrder C]

/-- Song's complete, root-known criterion. The common crossover condition is written
as every left endpoint preceding every right endpoint in its component.
Excluding the root removes the 00 pattern class. -/
def SongGood (X : Complete R C) : Prop :=
  ∀ c, NontrivialAt X c →
    (∀ i j u v, Linked X c i → Linked X c u →
      i < j → u < v → Conflict X i j → Conflict X u v → i < v) ∧
    (∃ Q : Set R, Q.Nonempty ∧
      ∀ i j, Linked X c i → i < j → Conflict X i j → SameWitness X i j Q)

noncomputable def gallCount [Fintype C] (X : Complete R C) : ℕ := by
  classical
  exact (Finset.univ.filter fun c =>
    NontrivialAt X c ∧ ∀ i, Linked X c i → c ≤ i).card

def Satisfiable (U : Partial R C) : Prop :=
  ∃ X, Completes U X ∧ SongGood X

def Optimal [Fintype C] (U : Partial R C) (X : Complete R C) : Prop :=
  Completes U X ∧ SongGood X ∧
  ∀ Y, Completes U Y → SongGood Y → gallCount X ≤ gallCount Y

def blockProjection {B : Type*} (U : Partial R C) (block : C → B) (b : B) :
    Partial R {i : C // block i = b} :=
  fun r i => U r i.1

def glued {B : Type*} (block : C → B)
    («local» : ∀ b : B, Complete R {i : C // block i = b}) : Complete R C :=
  fun r i => «local» (block i) r ⟨i, rfl⟩

def rowProjection (U : Partial R C) (K : Finset R) : Partial {r : R // r ∈ K} C :=
  fun r i => U r.1 i

def RowExtension (U : Partial R C) (q p : R) : Prop :=
  ∀ i b, U p i = some b → U q i = some b

def siteProjection (U : Partial R C) (K : Finset C) : Partial R {i : C // i ∈ K} :=
  fun r i => U r i.1

end LocalCompletionsChallenge


namespace LocalCompletionsChallenge

variable {R C T D : Type*}

def pull (X : Complete R C) (f : T → R) (g : D → C) : Complete T D :=
  fun t d => X (f t) (g d)

abbrev Hole (U : Partial R C) := {p : R × C // U p.1 p.2 = none}

def fill (U : Partial R C) (a : Hole U → Bool) : Complete R C :=
  fun r i => if h : U r i = none then a ⟨(r,i), h⟩ else (U r i).getD false

variable {V : Type*}

abbrev StarRow (V : Type*) := Option (V ⊕ (V × Bool))

abbrev data (x : V) : StarRow V := some (.inl x)
abbrev arm (x : V) (b : Bool) : StarRow V := some (.inr (x,b))

def monoArc (G : V → V → Prop) (c : V → Bool) (x y : V) := G x y ∧ c x = c y

def TwoAcyclic (G : V → V → Prop) :=
  ∃ c : V → Bool, ∀ x, ¬Relation.TransGen (monoArc G c) x x

def Increases (G : V → V → Prop) (c : V → Bool) (r : V → ℕ) :=
  ∀ x y, G x y → c x = c y → r x < r y

def orient (X : Complete R C) (z : C → Bool) : Complete R C :=
  fun r j => X r j ^^ z j

def FreeRoot [LinearOrder C] (U : Partial R C) : Prop :=
  ∃ X z, Completes U X ∧ SongGood (orient X z)

def starMatrix [DecidableEq V] (G : V → V → Prop) [DecidableRel G] :
    Partial (StarRow V) (WithTop V)
  | none, _ => some false
  | some (.inl y), i => WithTop.recTopCoe (some false)
      (fun x => if x = y then some true else if G x y then some false else none) i
  | some (.inr (y,b)), i => WithTop.recTopCoe (some true)
      (fun x => if x = y then some b else none) i

def realize (c : V → Bool) (r : V → ℕ) :
    Complete (StarRow V) (WithTop V)
  | none, _ => false
  | some (.inl y), i => WithTop.recTopCoe false
      (fun x => decide (c y = c x ∧ r y ≤ r x)) i
  | some (.inr (y,b)), i => WithTop.recTopCoe true
      (fun x => decide ((b = c y) ↔ c x = true)) i


end LocalCompletionsChallenge
