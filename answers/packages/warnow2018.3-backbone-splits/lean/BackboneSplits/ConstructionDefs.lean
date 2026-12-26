module
public import BackboneSplits.Defs

@[expose] public section
namespace BackboneSplits
open Finset
variable {α : Type*} [DecidableEq α]

def Nested (T : SplitFamily α) : Prop :=
  ∀ s ∈ T, ∀ t ∈ T, s ⊆ t ∨ t ⊆ s ∨ Disjoint s t

def traceOn (T : SplitFamily α) (C : Finset α) : SplitFamily α :=
  (T.image (· ∩ C)).erase ∅

def grow (x : α) (f s : Finset α) : Finset α :=
  if f ⊆ s then insert x s else s

def graft (T : SplitFamily α) (x : α) (f : Finset α) : SplitFamily α :=
  insert {x} (insert f (T.image (grow x f)))

def Extends (V C : Finset α) (anchor : α) (B T : SplitFamily α)
    (F : α → Finset α) : Prop :=
  Binary V anchor T ∧ traceOn T C = B ∧ ∀ x ∈ V \ C, Attaches T C x (F x)

def Singletons (T : SplitFamily α) (C : Finset α) : Prop :=
  ∀ s ∈ T, s ∩ C = ∅ → ∃ y, s = {y}

instance (A : α → SplitFamily α) (x : α) (e : Finset α) : Decidable (Positive A x e) := by
  unfold Positive
  infer_instance

instance (A : α → SplitFamily α) (x : α) (e : Finset α) : Decidable (Negative A x e) := by
  unfold Negative
  infer_instance

def OptionalTaxa (V C : Finset α) (A : α → SplitFamily α) (e : Finset α) : Finset α :=
  (V \ C).filter fun x => Positive A x e ∧ Negative A x e

def required (V C : Finset α) (A : α → SplitFamily α) (e : Finset α) : Finset α :=
  (V \ C).filter fun x => ¬ Negative A x e

def lifts (V C : Finset α) (A : α → SplitFamily α) (e : Finset α) : SplitFamily α :=
  (OptionalTaxa V C A e).powerset.image fun t => (e ∪ required V C A e) ∪ t

def twigs (V C : Finset α) (A : α → SplitFamily α) (e : Finset α) : SplitFamily α :=
  (Hanging V C A e).powerset.erase ∅

def enumerate (V C : Finset α) (B : SplitFamily α) (A : α → SplitFamily α) :
    SplitFamily α :=
  B.biUnion (lifts V C A) ∪ B.biUnion (twigs V C A)

def towards (z : α) (e f : Finset α) : Prop :=
  if z ∈ e then f ⊆ e else ¬ f ⊂ e

end BackboneSplits
