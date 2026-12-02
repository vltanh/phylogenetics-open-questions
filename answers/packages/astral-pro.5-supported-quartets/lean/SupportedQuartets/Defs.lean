import Mathlib

namespace SupportedQuartets

abbrev Quartet (Copy : Type) := Fin 4 → Copy

def pairs (i : Fin 3) : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) :=
  if i = 0 then ((0, 1), (2, 3))
  else if i = 1 then ((0, 2), (1, 3))
  else ((0, 3), (1, 2))

def Supports {Copy : Type} (side : Copy → Bool) (q : Quartet Copy) (i : Fin 3) : Prop :=
  let p := pairs i
  side (q p.1.1) = side (q p.1.2) ∧
    side (q p.2.1) = side (q p.2.2) ∧
    side (q p.1.1) ≠ side (q p.2.1)

def HasWitness {Copy Edge : Type} (edges : Finset Edge) (side : Edge → Copy → Bool)
    (q : Quartet Copy) (i : Fin 3) : Prop :=
  ∃ e ∈ edges, Supports (side e) q i

def unitDistance {Copy Edge : Type} (edges : Finset Edge) (side : Edge → Copy → Bool)
    (a b : Copy) : ℕ :=
  (edges.filter fun e => side e a ≠ side e b).card

def pairingSum {Copy Edge : Type} (edges : Finset Edge) (side : Edge → Copy → Bool)
    (q : Quartet Copy) (i : Fin 3) : ℕ :=
  let p := pairs i
  unitDistance edges side (q p.1.1) (q p.1.2) +
    unitDistance edges side (q p.2.1) (q p.2.2)

structure Scaffold (Copy Species Node : Type) where
  species : Copy → Species
  vertex : Copy → Node
  lca : Finset Node → Node
  speciation : Node → Prop
  anchors : Quartet Copy → Node × Node
  topology : Quartet Copy → Fin 3

def speciesSet {Copy Species Node : Type} [DecidableEq Species]
    (B : Scaffold Copy Species Node) (q : Quartet Copy) : Finset Species :=
  Finset.univ.image (fun i => B.species (q i))

def Eligible {Copy Species Node : Type} [DecidableEq Species] [DecidableEq Node]
    (B : Scaffold Copy Species Node) (q : Quartet Copy) : Prop :=
  (speciesSet B q).card = 4 ∧
    ∀ i : Fin 4, B.speciation (B.lca ((Finset.univ.erase i).image (fun j => B.vertex (q j))))

def key {Copy Species Node : Type} [DecidableEq Species] [DecidableEq Node]
    (B : Scaffold Copy Species Node) (q : Quartet Copy) : Finset Species × Node :=
  let (u, v) := B.anchors q
  (speciesSet B q, B.lca {u, v})

def speciesSplit {Copy Species Node : Type} [DecidableEq Species]
    (B : Scaffold Copy Species Node) (q : Quartet Copy) : Finset (Finset Species) :=
  let p := pairs (B.topology q)
  let s (i : Fin 4) := B.species (q i)
  {{s p.1.1, s p.1.2}, {s p.2.1, s p.2.2}}

def Retained {Copy Species Node Edge : Type} [DecidableEq Species] [DecidableEq Node]
    (B : Scaffold Copy Species Node) (edges : Finset Edge) (side : Edge → Copy → Bool)
    (q : Quartet Copy) : Prop :=
  Eligible B q ∧ HasWitness edges side q (B.topology q)

abbrev SpeciesTree (Species : Type) := Finset Species → Finset (Finset Species)

noncomputable def nativeKeys {Copy Species Node : Type} [DecidableEq Species] [DecidableEq Node]
    (B : Scaffold Copy Species Node) (qs : Finset (Quartet Copy)) (S : SpeciesTree Species) :
    Finset (Finset Species × Node) := by
  classical
  exact (qs.filter fun q => Eligible B q ∧ speciesSplit B q = S (speciesSet B q)).image (key B)

noncomputable def supportedKeys {Copy Species Node Edge : Type} [DecidableEq Species] [DecidableEq Node]
    (B : Scaffold Copy Species Node) (edges : Finset Edge) (side : Edge → Copy → Bool)
    (qs : Finset (Quartet Copy)) (S : SpeciesTree Species) :
    Finset (Finset Species × Node) := by
  classical
  exact (qs.filter fun q => Retained B edges side q ∧ speciesSplit B q = S (speciesSet B q)).image (key B)

end SupportedQuartets
