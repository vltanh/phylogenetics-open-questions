import Mathlib

/-!
Definitions shared literally with the independent Palomar challenge.
No group algorithm, running-time claim, or graph-to-port correspondence is assumed.
-/
namespace BoundedIndegree

universe u v w

def Preserves {V : Type u} (E : V → V → Prop) (f : V ≃ V) : Prop :=
  ∀ x y, E x y ↔ E (f x) (f y)

def ReachWithin {V : Type u} (E : V → V → Prop) (L : V → Prop) : ℕ → V → Prop
  | 0, x => L x
  | n + 1, x => ReachWithin E L n x ∨ ∃ y, E x y ∧ ReachWithin E L n y

def Covered {V : Type u} (E : V → V → Prop) (L : V → Prop) : Prop :=
  ∀ x, ∃ n, ReachWithin E L n x

def IncidencePort {A : Type u} {B : Type v} (R : A → B → Prop) :=
  {p : A × B // R p.1 p.2}

def portSource {A : Type u} {B : Type v} {R : A → B → Prop}
    (p : IncidencePort R) : A := p.1.1

def portTarget {A : Type u} {B : Type v} {R : A → B → Prop}
    (p : IncidencePort R) : B := p.1.2

def TargetPreserving {P : Type u} {B : Type v} (q : P → B) (p : P ≃ P) : Prop :=
  ∀ x y, q x = q y ↔ q (p x) = q (p y)

noncomputable def quotientMap {P : Type u} {B : Type v} (q : P → B)
    (hq : Function.Surjective q) (p : P ≃ P) (b : B) : B :=
  q (p (Classical.choose (hq b)))

def BipartitePreserves {A : Type u} {B : Type v} (R : A → B → Prop)
    (s : A ≃ A) (t : B ≃ B) : Prop :=
  ∀ a b, R a b ↔ R (s a) (t b)

def NewVertex {V : Type u} (E : V → V → Prop) (A : V → Prop) (v : V) : Prop :=
  ¬ A v ∧ ∃ a, A a ∧ E v a

def LayerIncidence {V : Type u} (E : V → V → Prop) (A : V → Prop)
    (a : {v // A v}) (b : {v // NewVertex E A v}) : Prop :=
  E b.1 a.1


-- Supply the finite and decision instances for the transparent subtype aliases.
instance incidencePortFintype {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] : Fintype (IncidencePort R) :=
  inferInstanceAs (Fintype {p : A × B // R p.1 p.2})

instance newVertexDecidable {V : Type u} [Fintype V]
    (E : V → V → Prop) [DecidableRel E] (A : V → Prop) [DecidablePred A] :
    DecidablePred (NewVertex E A) := fun v =>
  inferInstanceAs (Decidable (¬ A v ∧ ∃ a, A a ∧ E v a))

instance layerIncidenceDecidable {V : Type u} [Fintype V]
    (E : V → V → Prop) [DecidableRel E] (A : V → Prop) [DecidablePred A] :
    DecidableRel (LayerIncidence E A) := fun a b =>
  inferInstanceAs (Decidable (E b.1 a.1))

end BoundedIndegree
