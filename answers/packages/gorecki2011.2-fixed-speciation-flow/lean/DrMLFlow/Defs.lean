import Mathlib

set_option autoImplicit false

namespace DrMLFlow

abbrev Path := List Bool

/-- A species or gene address is an ancestor of another address. -/
def Prefix (a b : Path) : Prop := ∃ t, b = a ++ t

/-- A finite binary gene tree in address form, with its actual LCA map.
The last field is the universal property of the LCA of descendant leaf labels;
it is not a reconciliation or optimization oracle. -/
structure Input (n : ℕ) where
  address : Fin n → Path
  address_injective : Function.Injective address
  internal : Finset (Fin n)
  left : Fin n → Fin n
  right : Fin n → Fin n
  left_address : ∀ g ∈ internal, address (left g) = address g ++ [false]
  right_address : ∀ g ∈ internal, address (right g) = address g ++ [true]
  descendant_child : ∀ g ∈ internal, ∀ v, Prefix (address g) (address v) → v ≠ g →
    Prefix (address (left g)) (address v) ∨ Prefix (address (right g)) (address v)
  leaf_maximal : ∀ g ∉ internal, ∀ v, Prefix (address g) (address v) → v = g
  heightCap : ℕ
  depth_lt_cap : ∀ g, (address g).length < heightCap
  species : Finset Path
  label : Fin n → Path
  mu : Fin n → Path
  mu_mem : ∀ g, mu g ∈ species
  lca_property : ∀ g a, Prefix a (mu g) ↔
    ∀ l, l ∉ internal → Prefix (address g) (address l) → Prefix a (label l)

namespace Input

variable {n : ℕ} (I : Input n)

def Anc (u v : Fin n) : Prop := Prefix (I.address u) (I.address v)

def Candidate (g : Fin n) : Prop :=
  g ∈ I.internal ∧ I.mu g ≠ I.mu (I.left g) ∧ I.mu g ≠ I.mu (I.right g)

def ValidSpecs (specs : Finset (Fin n)) : Prop := ∀ g ∈ specs, I.Candidate g

def duplicates (specs : Finset (Fin n)) : Finset (Fin n) := I.internal \ specs

/-- Original operational DLS semantics: selected speciations are at their LCA,
and their proper descendants are strictly below that speciation. -/
structure Reconciles (specs : Finset (Fin n)) (f : Fin n → Path) : Prop where
  range : ∀ g, f g ∈ I.species
  leaf : ∀ g, g ∉ I.internal → f g = I.label g
  ancestry : ∀ u v, I.Anc u v → Prefix (f u) (f v)
  speciation : ∀ g ∈ specs, f g = I.mu g
  strict : ∀ a ∈ specs, ∀ g, I.Anc a g → a ≠ g → (f a).length < (f g).length

/-- The interval relaxation discards only order relations between duplications.
All leaves and selected events stay fixed. -/
structure Relaxed (specs : Finset (Fin n)) (f : Fin n → Path) : Prop where
  range : ∀ g, f g ∈ I.species
  upper : ∀ g, Prefix (f g) (I.mu g)
  fixed : ∀ g, g ∉ I.duplicates specs → f g = I.mu g
  strict : ∀ a ∈ specs, ∀ g, I.Anc a g → a ≠ g → (I.mu a).length < (f g).length

def Ordered (f : Fin n → Path) : Prop :=
  ∀ u v, I.Anc u v → Prefix (f u) (f v)

def histogram (specs : Finset (Fin n)) (f : Fin n → Path) (s : Path) : ℕ :=
  ∑ g : Fin n, if g ∈ I.duplicates specs ∧ f g = s then 1 else 0

def SameCounts (specs : Finset (Fin n)) (f h : Fin n → Path) : Prop :=
  ∀ s, I.histogram specs f s = I.histogram specs h s

def swapped (f : Fin n → Path) (u v : Fin n) : Fin n → Path :=
  fun g => f (Equiv.swap u v g)

def priority (g : Fin n) : ℕ := I.heightCap - (I.address g).length

def potential (f : Fin n → Path) : ℕ :=
  ∑ g : Fin n, I.priority g * (f g).length

def HasReconciliationCounts (specs : Finset (Fin n)) (c : Path → ℕ) : Prop :=
  ∃ f, I.Reconciles specs f ∧ I.histogram specs f = c

def HasIntervalCounts (specs : Finset (Fin n)) (c : Path → ℕ) : Prop :=
  ∃ f, I.Relaxed specs f ∧ I.histogram specs f = c

/-- Any objective depending only on branch duplication counts, including DrML. -/
def Score {R : Type*} (specs : Finset (Fin n)) (objective : (Path → ℕ) → R)
    (f : Fin n → Path) : R := objective (I.histogram specs f)

def AttainsRelaxedMaximum {R : Type*} [Preorder R]
    (specs : Finset (Fin n)) (objective : (Path → ℕ) → R)
    (f : Fin n → Path) : Prop :=
  I.Relaxed specs f ∧ ∀ h, I.Relaxed specs h → I.Score specs objective h ≤ I.Score specs objective f

def AttainsReconciliationMaximum {R : Type*} [Preorder R]
    (specs : Finset (Fin n)) (objective : (Path → ℕ) → R)
    (f : Fin n → Path) : Prop :=
  I.Reconciles specs f ∧
    ∀ h, I.Reconciles specs h → I.Score specs objective h ≤ I.Score specs objective f

end Input

/-- Marginal count weight, indexed from zero. Poisson's common exponential is omitted. -/
def poissonRatio (theta : ℚ) (j : ℕ) : ℚ := theta / (j + 1)

def ratioProduct (q : ℕ → ℚ) (d : ℕ) : ℚ := ∏ j ∈ Finset.range d, q j

/-- Residual-network potential certificate, stated without an optimization oracle. -/
structure ResidualCertificate (V : Type*) where
  edge : V → V → Prop
  gain : V → V → ℚ
  price : V → ℚ
  price_pos : ∀ v, 0 < price v
  domination : ∀ u v, edge u v → price u * gain u v ≤ price v

def WalkGain {V : Type*} (C : ResidualCertificate V) (path : ℕ → V) (length : ℕ) : ℚ :=
  ∏ i ∈ Finset.range length, C.gain (path i) (path (i + 1))

def IsResidualWalk {V : Type*} (C : ResidualCertificate V) (path : ℕ → V)
    (length : ℕ) : Prop :=
  ∀ i < length, C.edge (path i) (path (i + 1)) ∧ 0 ≤ C.gain (path i) (path (i + 1))

end DrMLFlow
