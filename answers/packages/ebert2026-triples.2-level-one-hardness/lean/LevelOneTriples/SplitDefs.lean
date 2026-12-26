module

public import LevelOneTriples.WitnessDefs

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset


def truthLeaves (O : Finset Taxon) : Finset Taxon := {Taxon.a,Taxon.b} ∪ O

def SplitColor (G : Network) (O : Finset Taxon) (c : Taxon → Bool) : Prop :=
  c .a = false ∧ c .b = true ∧
  ∀ x ∈ truthLeaves O, ∀ y ∈ truthLeaves O, ∀ z ∈ truthLeaves O,
    x ≠ y → c x = c y → c x ≠ c z → Displays G ⟨x,y,z⟩

def ReducedInstance (n : ℕ) (clauses : List Clause) : Instance :=
  let O := booleanTaxa n (constraints n clauses).length
  ⟨(levelOneInstance n clauses).taxa, anchorRequired.toFinset,
    ([(⟨.a,.bottom,.b⟩ : Triple)] ++
      O.flatMap (fun x => [(⟨.a,.bottom,x⟩ : Triple),⟨.bottom,x,.a⟩]) ++
      booleanForbiddens (constraints n clauses)).toFinset⟩

def branch (G : Network) (t i v : Vertex) : Prop :=
  Arc G t i ∧ Reach G i v ∧ ∀ k, Arc G t k → Reach G k v → k = i


def others (n : ℕ) (clauses : List Clause) : Finset Taxon :=
  (booleanTaxa n (constraints n clauses).length).toFinset

def value (m : ℕ → Bool → Bool) : Ref → Bool
  | .«variable» i neg => m i neg
  | .constant y => y

def Encodes (source : List Constraint) (m : ℕ → Bool → Bool) : Prop :=
  ∀ r ∈ source, value m (r 0) = value m (r 1) → value m (r 0) = value m (r 2)

def extend (m : ℕ → Bool → Bool) (source : List Constraint) : Taxon → Bool
  | .a => false
  | .b => true
  | .master i neg => m i neg
  | .occurrence t j => value m ((source[t]?.getD (fun _ => .constant false)) j)
  | _ => false

end LevelOneTriples
