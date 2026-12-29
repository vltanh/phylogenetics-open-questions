module

public import QuartetOracle.Defs

@[expose] public section

namespace QuartetOracle

/-- The first neighbor in each orientation of a cubic edge is either the
other junction or the nearest mark. Every mark is visible from an endpoint. -/
structure Marked (V : Type) where
  adj : V → Finset V
  step : V → V → Sum V (Fin 4)
  cubic : ∀ x, (adj x).card = 3
  reverse : ∀ x y, y ∈ adj x → x ∈ adj y
  proper : ∀ x, x ∉ adj x
  edge : ∀ x y, y ∈ adj x →
    (step x y = .inl y ∧ step y x = .inl x) ∨ (∃ i, step x y = .inr i)
  unique : ∀ x y u v i, y ∈ adj x → v ∈ adj u →
    step x y = .inr i → step u v = .inr i →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  visible : ∀ i, ∃ x y, y ∈ adj x ∧ step x y = .inr i

variable {V : Type} [DecidableEq V] (G : Marked V)

def shoreEdges (S : Finset V) :=
  S.biUnion fun x => ((G.adj x) \ S).image (Prod.mk x)

def neighbors (x : V) :=
  (G.adj x).image (G.step x)

def border (S : Finset V) :=
  (S.biUnion (neighbors G)) \ S.image Sum.inl

def internalMark (S : Finset V) :=
  ∃ x ∈ S, ∃ y ∈ S, y ∈ G.adj x ∧ ∃ i, G.step x y = .inr i

def commonVertex (v : V) :=
  ∀ x y i, y ∈ G.adj x → G.step x y = .inr i → x = v ∨ y = v

variable [Fintype V]

def threeConnected :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 3 ≤ (shoreEdges G S).card

def protectedCuts :=
  ∀ S : Finset V, 2 ≤ S.card → 2 ≤ (Finset.univ \ S).card →
    (shoreEdges G S).card = 3 → internalMark G S

def guarded :=
  ∀ S : Finset V, 2 ≤ S.card → S ≠ Finset.univ →
    (shoreEdges G S).card = 3 → internalMark G S

def thinPockets :=
  ∀ S : Finset V, (border G S).card ≤ 3 → S.card ≤ 1


def arcCount {U : Type} [DecidableEq U] [Fintype U] (H : Marked U) (A B : Finset U) :=
  ((Finset.univ : Finset (U × U)).filter fun e =>
    e.1 ∈ A ∧ e.2 ∈ H.adj e.1 ∧ e.2 ∈ B).card

end QuartetOracle
