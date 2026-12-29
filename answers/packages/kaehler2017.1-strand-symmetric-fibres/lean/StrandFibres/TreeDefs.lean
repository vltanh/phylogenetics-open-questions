module

public import StrandFibres.ViewDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

variable {ι X : Type*} [Fintype ι]

/-- A leaf-labeled hierarchy records the smallest clade containing each pair. -/
structure Canopy (X : Type*) where
  common : X → X → Set X
  mem : ∀ x y, x ∈ common x y
  flip : ∀ x y, common x y = common y x
  tip : ∀ x, common x x = {x}
  least : ∀ x y u v, x ∈ common u v → y ∈ common u v → common x y ⊆ common u v
  nested : ∀ x y u v z, z ∈ common x y → z ∈ common u v →
    common x y ⊆ common u v ∨ common u v ⊆ common x y
  across : ∀ x, ∃ y, x ≠ y ∧ common x y = Set.univ

def Node (G : Canopy X) (C : Set X) : Prop := ∃ x y, G.common x y = C

def Branch (G : Canopy X) (C : Set X) : Prop := ∃ x y, x ≠ y ∧ G.common x y = C

/-- A path is a product of edge transitions between nested clades. -/
structure Process (X ι : Type*) where
  shape : Canopy X
  prior : ι → ℝ
  path : Set X → Set X → Table ι

def down (T : Process X ι) (C : Set X) : Table ι := T.path Set.univ C

def marginal (T : Process X ι) (C : Set X) : ι → ℝ := flow T.prior (down T C)

def arm (T : Process X ι) (x y : X) : Table ι := T.path (T.shape.common x y) {x}

def splitLaw (T : Process X ι) (x y : X) (w : ι → ℝ) : Table ι :=
  joint w (arm T x y) (T.path (T.shape.common x y) {y})

def pairLaw (T : Process X ι) (x y : X) : Table ι :=
  splitLaw T x y (marginal T (T.shape.common x y))

def conditionalPair (T : Process X ι) (x y : X) (i : ι) : Table ι :=
  splitLaw T x y (down T (T.shape.common x y) i)

/-- The outgroup z lies across the root from both x and y. -/
def tripleLaw (T : Process X ι) (x y z : X) (j k l : ι) : ℝ :=
  ∑ i, T.prior i * conditionalPair T x y i j k * down T {z} i l

structure Evidence (X ι : Type*) where
  pair : X → X → Table ι
  triple : X → X → X → ι → ι → ι → ℝ

structure Generates (T : Process X ι) (Z : Evidence X ι) : Prop where
  pairs : ∀ x y, x ≠ y → Z.pair x y = pairLaw T x y
  triples : ∀ x y z, x ≠ y → T.shape.common x y ≠ Set.univ →
    T.shape.common x z = Set.univ → Z.triple x y z = tripleLaw T x y z

structure Admissible (c : Equiv.Perm ι) (T : Process X ι) : Prop where
  prob : Probability T.prior
  simple : Simple c T.prior
  refl : ∀ C, Node T.shape C → T.path C C = identityTable ι
  valid : ∀ C D, Node T.shape C → Node T.shape D → D ⊆ C →
    Regular (T.path C D) ∧ SymmetricUnder c (T.path C D)
  compose : ∀ C D, Node T.shape C → Node T.shape D → D ⊆ C →
    down T D = serial (down T C) (T.path C D)
  mix : ∀ C D, Node T.shape C → Branch T.shape D → D ⊆ C → D ≠ C →
    Mixing (T.path C D)

def SameTopology (T U : Process X ι) : Prop := T.shape.common = U.shape.common

def Labelling (T U : Process X ι) (ρ : Set X → Equiv.Perm ι) : Prop :=
  (∀ x, ρ {x} = Equiv.refl ι) ∧
  (∀ i, T.prior i = U.prior (ρ Set.univ i)) ∧
  (∀ C D, Node T.shape C → Node T.shape D → D ⊆ C →
      Correspond (T.path C D) (U.path C D) (ρ C) (ρ D))

end StrandFibres
