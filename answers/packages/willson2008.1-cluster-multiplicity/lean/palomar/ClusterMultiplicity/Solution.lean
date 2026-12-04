import ClusterMultiplicity.Defs

namespace ClusterMultiplicity

variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]

/-- Lemma 1. Under the original immediate-origin rule the support determines the origin. -/
theorem site_origin (g : Network X V) (good : g.valid) (s : Site V) (legal : s.valid g) :
    (s.support g = ∅ ↔ s.origin = none) ∧
    (∀ o, s.origin = some o → g.greatestAncestor (s.support g) o) := by
  sorry

/-- Lemma 1. Any normal witness path gives the same reconstructed state. -/
theorem ancestral_state (g : Network X V) (good : g.valid) (s : Site V) (legal : s.valid g)
    (v : V) (x : X) (witness : g.witness v x) :
    s.state v = true ↔ (∃ o, s.origin = some o ∧ g.reach o v) ∧ x ∈ s.support g := by
  sorry

/-- Theorem 2. Thresholding observable support frequencies recovers every cluster. -/
theorem recover_clusters (g : Network X V) (good : g.valid) (sites : List (Site V))
    (legal : ∀ s ∈ sites, s.valid g) (b : ℕ) (markers : markerCondition g sites b) :
    family (sites.map (Site.support g)) b = Finset.univ.image g.cluster := by
  sorry

/-- Theorem 2. The reconstructed cluster diagram recovers arcs and sampled vertices. -/
theorem recover_arcs_labels (g : Network X V) (good : g.valid) (sites : List (Site V))
    (legal : ∀ s ∈ sites, s.valid g) (b : ℕ) (markers : markerCondition g sites b) :
    Function.Injective g.cluster ∧
    (∀ u v, g.arc u v ↔ cover (family (sites.map (Site.support g)) b) (g.cluster u) (g.cluster v)) ∧
    (∀ x : X, x ∈ g.cluster (g.sample x) ∧
      ∀ s ∈ family (sites.map (Site.support g)) b, x ∈ s → g.cluster (g.sample x) ⊆ s) := by
  sorry

/-- Theorem 2. The observable tests recognize exactly the promised model. -/
theorem recognition_iff (data : List (Finset X)) (b : ℕ) (r : X) :
    recognizer data b r ↔ admits data b r := by
  sorry

/-- Theorem 3. Two labelled networks meet the relaxed threshold and give the same table. -/
theorem strict_threshold_sharp (b : ℕ) (positive : 0 < b) :
    let first := sharpNetwork 4
    let second := sharpNetwork 5
    first.arcs ≠ second.arcs ∧
    ∃ (a c : List (Site (Fin 6))),
      first.valid ∧ second.valid ∧ (∀ s ∈ a, s.valid first) ∧ (∀ s ∈ c, s.valid second) ∧
      a.map (Site.support first) = sharpData b ∧ c.map (Site.support second) = sharpData b ∧
      weakMarkerCondition first a b ∧ weakMarkerCondition second c b := by
  sorry

end ClusterMultiplicity
