import Mathlib

namespace ClusterMultiplicity

structure Network (X V : Type) where
  arcs : Finset (V × V)
  sample : X ↪ V
  rootLabel : X

variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]

def Network.root (g : Network X V) : V := g.sample g.rootLabel

def Network.arc (g : Network X V) (u v : V) : Prop := (u, v) ∈ g.arcs

def Network.reach (g : Network X V) := Relation.ReflTransGen g.arc

def Network.parents (g : Network X V) (v : V) : Finset V :=
  Finset.univ.filter fun u => (u, v) ∈ g.arcs

def Network.children (g : Network X V) (v : V) : Finset V :=
  Finset.univ.filter fun w => (v, w) ∈ g.arcs

def Network.normalStep (g : Network X V) (u v : V) : Prop :=
  g.arc u v ∧ (g.parents v).card = 1

def Network.witness (g : Network X V) (v : V) (x : X) : Prop :=
  Relation.ReflTransGen g.normalStep v (g.sample x)

def Network.valid (g : Network X V) : Prop :=
  (∀ v, ¬ Relation.TransGen g.arc v v) ∧
  (∀ v, g.reach g.root v) ∧
  (∀ u v, g.arc u v → ∀ w, g.reach u w → g.reach w v → w = u ∨ w = v) ∧
  (∀ v, (g.children v).card ≤ 1 → ∃ x, g.sample x = v) ∧
  (∀ v, ∃ x, g.witness v x)

noncomputable def Network.cluster (g : Network X V) (v : V) : Finset X := by
  classical
  exact Finset.univ.filter fun x => g.reach v (g.sample x)

def Network.greatestAncestor (g : Network X V) (s : Finset X) (v : V) : Prop :=
  (∀ x ∈ s, g.reach v (g.sample x)) ∧
  (∀ u, (∀ x ∈ s, g.reach u (g.sample x)) → g.reach u v)

structure Site (V : Type) where
  origin : Option V
  state : V → Bool

def Site.valid (g : Network X V) (s : Site V) : Prop :=
  s.state g.root = false ∧ s.origin ≠ some g.root ∧
  (s.origin = none → ∀ v, s.state v = false) ∧
  (∀ v, s.origin = some v → s.state v = true) ∧
  (∀ u v, g.normalStep u v → s.origin ≠ some v → s.state v = s.state u) ∧
  (∀ v, 1 < (g.parents v).card →
    (s.state v = true → s.origin = some v ∨ ∃ u ∈ g.parents v, s.state u = true) ∧
    (∀ u ∈ g.parents v, s.origin = some u → s.state v = true))

def Site.support (g : Network X V) (s : Site V) : Finset X :=
  Finset.univ.filter fun x => s.state (g.sample x) = true

def multiplicity (data : List (Finset X)) (s : Finset X) : ℕ :=
  (data.filter fun t => decide (t = s)).length

noncomputable def family (data : List (Finset X)) (b : ℕ) : Finset (Finset X) :=
  insert Finset.univ (data.toFinset.filter fun s => s.Nonempty ∧ b < multiplicity data s)

noncomputable def markerCondition (g : Network X V) (sites : List (Site V)) (b : ℕ) : Prop :=
  (∀ v, v ≠ g.root → b < (sites.filter fun s =>
    decide (s.origin = some v ∧ s.support g = g.cluster v)).length) ∧
  (∀ s : Finset X, s.Nonempty → (∀ v, g.cluster v ≠ s) →
    multiplicity (sites.map (Site.support g)) s ≤ b)

noncomputable def cover (clusters : Finset (Finset X)) (high low : Finset X) : Prop :=
  high ∈ clusters ∧ low ∈ clusters ∧ low ⊂ high ∧
    ¬ ∃ middle ∈ clusters, low ⊂ middle ∧ middle ⊂ high

noncomputable def originFromObservation (g : Network X V) (support : Finset X) : Option V := by
  classical
  exact if h : support.Nonempty ∧ ∃ v, g.greatestAncestor support v
    then some (Classical.choose h.2) else none

noncomputable def siteFromObservation (g : Network X V) (support : Finset X) : Site V := by
  classical
  exact ⟨originFromObservation g support, fun v => decide (∃ u,
    originFromObservation g support = some u ∧ g.reach u v ∧ ∃ x ∈ support, g.witness v x)⟩

abbrev Candidate (f : Finset (Finset X)) := {s : Finset X // s ∈ f}

noncomputable def recognizer (data : List (Finset X)) (b : ℕ) (root : X) : Prop :=
  let f := family data b
  ∃ g : Network X (Candidate f), g.rootLabel = root ∧ g.root.val = Finset.univ ∧ g.valid ∧
    (∀ x, x ∈ (g.sample x).val ∧ ∀ s ∈ f, x ∈ s → (g.sample x).val ⊆ s) ∧
    (∀ u v, g.arc u v ↔ cover f u.val v.val) ∧
    (∀ s ∈ data, let site := siteFromObservation g s
      site.valid g ∧ site.support g = s)

noncomputable def admits (data : List (Finset X)) (b : ℕ) (root : X) : Prop :=
  ∃ (q : ℕ) (g : Network X (Fin q)) (sites : List (Site (Fin q))),
    g.rootLabel = root ∧ g.valid ∧ (∀ s ∈ sites, s.valid g) ∧
    data = sites.map (Site.support g) ∧ markerCondition g sites b

def sharpNetwork (hybrid : Fin 6) :
    Network (Fin 4) (Fin 6) where
  arcs := {(0, 1), (1, 2), (1, 3), (3, 4), (3, 5), (2, hybrid)}
  sample := ⟨![0, 2, 4, 5], by decide⟩
  rootLabel := 0

def sharpData (b : ℕ) : List (Finset (Fin 4)) :=
  ([{1, 2, 3}, {2, 3}, {2}, {3}, {1, 2}, {1, 3}] : List (Finset (Fin 4))).flatMap
    fun support => List.replicate b support

noncomputable def weakMarkerCondition (g : Network X V) (sites : List (Site V)) (b : ℕ) : Prop :=
  (∀ v, v ≠ g.root → b ≤ (sites.filter fun s =>
    decide (s.origin = some v ∧ s.support g = g.cluster v)).length) ∧
  (∀ s : Finset X, s.Nonempty → (∀ v, g.cluster v ≠ s) →
    multiplicity (sites.map (Site.support g)) s ≤ b)

end ClusterMultiplicity
