import Mathlib

namespace FlexEndpoints
open scoped BigOperators

structure ParentTree (n : ℕ) where
  parent : Fin (n + 1) → Fin (n + 1)
  root : parent 0 = 0
  precedes : ∀ v, v ≠ 0 → parent v < v

structure Genotype (n : ℕ) where
  shared : Finset (Fin (n + 1))
  hetero : Finset (Fin (n + 1))
  disjoint : Disjoint shared hetero
  sharedRoot : 0 ∉ shared
  heteroRoot : 0 ∉ hetero

variable {n : ℕ}

def pathSites (T : ParentTree n) (v : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  ((Finset.range (n + 1)).image fun k => (T.parent^[k]) v).erase 0

def lastShared (g : Genotype n) : Fin (n + 1) :=
  g.shared.sup id

def lastActive (g : Genotype n) : Fin (n + 1) :=
  (g.shared ∪ g.hetero).sup id

def childCount (T : ParentTree n) (s : Finset (Fin (n + 1))) (v : Fin (n + 1)) : ℕ :=
  (s.filter fun i => T.parent i = v).card

def degree (T : ParentTree n) (g : Genotype n) (v : Fin (n + 1)) : ℕ :=
  (if v ∈ g.hetero then 1 else 0) + childCount T g.hetero v

def FeasibleRow (T : ParentTree n) (g : Genotype n) : Prop :=
  (∀ i ∈ g.shared, T.parent i ∈ insert 0 g.shared) ∧
  (∀ v, childCount T g.shared v ≤ 1) ∧
  (∀ i ∈ g.hetero, T.parent i ∈ insert (lastShared g) g.hetero) ∧
  (∀ v, degree T g v ≤ 2)

def Explains (T : ParentTree n) (g : Genotype n) (u v : Fin (n + 1)) : Prop :=
  pathSites T u ∩ pathSites T v = g.shared ∧
    (pathSites T u \ pathSites T v) ∪ (pathSites T v \ pathSites T u) = g.hetero

def endVertices (T : ParentTree n) (g : Genotype n) : Finset (Fin (n + 1)) :=
  if g.hetero = ∅ then {lastShared g}
  else Finset.univ.filter fun v => degree T g v = 1

noncomputable def occupied {R : Type*} [Fintype R] (T : ParentTree n)
    (g : R → Genotype n) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.biUnion fun r => endVertices T (g r)

end FlexEndpoints

namespace FlexEndpoints
open scoped BigOperators

variable {n : ℕ} (T : ParentTree n) (g : Genotype n)

theorem capacity_conditions_iff :
    FeasibleRow T g ↔ ∃ u v, Explains T g u v := by
  sorry

theorem endpoints_exact (u v : Fin (n + 1)) (h : Explains T g u v) :
    endVertices T g = {u, v} := by
  sorry

theorem last_active_forced (h : FeasibleRow T g) :
    lastActive g ∈ endVertices T g := by
  sorry

theorem parity_indicator (d e t : ℕ) (he : e ≤ 1) (ht : t ≤ 1)
    (h : d = e + 2 * t) :
    e = 1 ↔ d % 2 = 1 := by
  sorry

theorem local_dependence (T' : ParentTree n) (v : Fin (n + 1))
    (hp : ∀ i, T.parent i = v ↔ T'.parent i = v) :
    degree T g v = degree T' g v ∧
      (v ∈ endVertices T g ↔ v ∈ endVertices T' g) := by
  sorry

theorem occupied_count {R : Type*} [Fintype R] (rows : R → Genotype n)
    (u v : R → Fin (n + 1)) (h : ∀ r, Explains T (rows r) (u r) (v r)) :
    (occupied T rows).card =
      ((Finset.univ.image u) ∪ (Finset.univ.image v)).card := by
  sorry

theorem deferred_parent_domain {V : Type*} [DecidableEq V]
    (p0 alt p : V) (alternates : Finset V)
    (ha : alt ∈ alternates) (hp : p = p0 ∨ p = alt) :
    p ∈ insert p0 alternates := by
  sorry

theorem separate_component_minima {A B : Type*} (f : A → ℕ) (g : B → ℕ)
    (a : A) (b : B) (ha : ∀ x, f a ≤ f x) (hb : ∀ y, g b ≤ g y) :
    ∀ pair : A × B, f a + g b ≤ f pair.1 + g pair.2 := by
  sorry

end FlexEndpoints
