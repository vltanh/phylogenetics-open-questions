module

public import CharacterAnchors.Defs
public import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

variable {n k : ℕ}

abbrev Table (k : ℕ) := Fin k → Genome

def signatures (N : Network n) : Finset (Finset (Fin n)) :=
  (N.observed.biUnion N.mutated).image (support N)

def types (D : Table k) : Finset (Finset (Fin k)) :=
  (univ.biUnion D).image fun i => univ.filter (fun v => i ∈ D v)

def Fits (r : Fin k) (D : Table k) (N : Network n) (l : Fin k → Fin n) :=
  Function.Injective l ∧ N.root = l r ∧ N.observed = univ.image l ∧
    (∀ v, N.mutated (l v) = D v) ∧
    SimpleHomoplasy N ∧ AtMostTwo N ∧ PositiveNormals N

def shape (r : Fin k) (D : Table k) (l : Fin k → Fin n) (P : Fin n → Finset (Fin n)) :
    Network n where
  root := l r
  arcs := univ.filter fun e => e.1 ∈ P e.2
  observed := univ.image l
  mutated := fun v => (univ.filter fun x => l x = v).biUnion D
  origin := fun _ => ∅

noncomputable def decorate (T : Network n) : Network n := by
  classical
  let sites := T.observed.biUnion T.mutated
  exact { T with
    mutated := fun v => sites.filter fun i => ∃ u, LastCommon T (support T i) u ∧ Anc T u v ∧
      ∃ a ∈ support T i, NormalPath T v a
    origin := fun v => sites.filter fun i => LastCommon T (support T i) v }

def choices (n : ℕ) : Finset (Fin n → Finset (Fin n)) :=
  univ.filter fun P => decide (∀ v, (P v).card ≤ 2)

def limit (D : Table k) := min (k + (k - 2) + (k - 3)) (1 + (k - 3) + (types D).card)

abbrev Test (k : ℕ) := ∀ n, Network n → (Fin k → Fin n) → Prop

def Search (r : Fin k) (D : Table k) (T : Test k) : Prop :=
  ∃ n ∈ range (limit D + 1), ∃ l ∈ (univ : Finset (Fin k → Fin n)), ∃ P ∈ choices n,
    let N := decorate (shape r D l P)
    Fits r D N l ∧ T n N l

def HasParents (x p q : Fin k) : Test k :=
  fun _ N l => Hybrid N (l x) ∧ Parents N (l x) = {l p,l q}

def Certified (r x p q : Fin k) (D : Table k) :=
  Search r D (HasParents x p q) ∧ ¬ Search r D (fun n N l => ¬ HasParents x p q n N l)

def Cross {α : Type} (A B : Finset α) :=
  (∃ a, a ∈ A ∧ a ∈ B) ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A

def Isolated (N : Network n) (x p q : Fin n) :=
  ∀ i j, Cross (support N i) (support N j) →
    (support N i = {x,p} ∧ support N j = {x,q}) ∨
    (support N i = {x,q} ∧ support N j = {x,p})

end CharacterAnchors
