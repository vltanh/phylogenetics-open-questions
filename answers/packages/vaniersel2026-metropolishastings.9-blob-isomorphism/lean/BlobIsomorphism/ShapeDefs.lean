module

public import BlobIsomorphism.StabilizerDefs

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphism

variable {V C : Type}

/-- Mixed incidence multiplicity at the first endpoint. Loops contribute twice. -/
noncomputable def multiplicity (G : Table V C) (x y : V) : ℕ := by
  classical
  exact (G.edge x y).1 + (G.edge x y).2 + (G.edge y x).2 +
    if x = y then (G.edge x y).1 else 0

abbrev Incidence (G : Table V C) (x : V) :=
  {d : V × ℕ // d.2 < multiplicity G x d.1}

noncomputable def degree (G : Table V C) (x : V) : ℕ :=
  Nat.card (Incidence G x)

def UndirectedSymm (G : Table V C) : Prop :=
  ∀ x y, (G.edge x y).1 = (G.edge y x).1

/-- The network laws used to control support size. -/
structure Binary (G : Network V) (a : V) : Prop extends Proper G a where
  symm : UndirectedSymm G
  branch : ∀ x, G.label x = none → degree G x = 3
  taxon : ∀ x, G.label x ≠ none → degree G x ≤ 1
  cut : ∀ S x y, Side G S x y → multiplicity G x y = 1 →
    G.edge x y = (1, 0) ∧ G.edge y x = (1, 0)

/-- Half-edge form of the cycle-rank formula. -/
def HasRank (G : Table V C) (r : ℕ) : Prop :=
  Nat.card (Σ x, Incidence G x) + 2 = 2 * Nat.card V + 2 * r

/-- An exterior side at a vertex of the given blob. -/
def exterior (G : Network V) (a u : V) (S : Set V) : Prop :=
  ∃ v, Bridge G a S v u ∨ Bridge G a Sᶜ u v

/-- A set of blob vertices together with its exterior branches. -/
def enlarge (G : Network V) (a : V) {i : Set Key} (X : Set (Part G a i)) : Set V :=
  {v | ∃ u ∈ X, v = u.val ∨ ∃ S, exterior G a u.val S ∧ v ∈ S}

end BlobIsomorphism
