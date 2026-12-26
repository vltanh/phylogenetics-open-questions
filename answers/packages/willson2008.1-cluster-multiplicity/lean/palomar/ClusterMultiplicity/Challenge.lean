import ClusterMultiplicity.Defs

set_option autoImplicit false

noncomputable section

namespace ClusterMultiplicity

variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]

omit [DecidableEq X] in
theorem cluster_inclusion (g : Network X V) (good : g.valid) (u v : V) :
    g.cluster v ⊆ g.cluster u ↔ g.reach u v := by
  sorry

omit [DecidableEq X] in
theorem site_origin (g : Network X V) (good : g.valid) (s : Site V) (legal : s.valid g) :
    (s.support g = ∅ ↔ s.origin = none) ∧
    (∀ o, s.origin = some o → g.greatestAncestor (s.support g) o) := by
  sorry

omit [DecidableEq X] in
theorem ancestral_state (g : Network X V) (good : g.valid) (s : Site V) (legal : s.valid g)
    (v : V) (x : X) (witness : g.witness v x) :
    s.state v = true ↔ (∃ o, s.origin = some o ∧ g.reach o v) ∧ x ∈ s.support g := by
  sorry

omit [DecidableEq X] in
theorem root_cluster (g : Network X V) (good : g.valid) : g.cluster g.root = Finset.univ := by
  sorry

theorem recover_clusters (g : Network X V) (good : g.valid) (sites : List (Site V))
    (b : ℕ) (markers : markerCondition g sites b) :
    family (sites.map (Site.support g)) b = Finset.univ.image g.cluster := by
  sorry

theorem recover_arcs_labels (g : Network X V) (good : g.valid) (sites : List (Site V))
    (b : ℕ) (markers : markerCondition g sites b) :
    Function.Injective g.cluster ∧
    (∀ u v, g.arc u v ↔ cover (family (sites.map (Site.support g)) b) (g.cluster u) (g.cluster v)) ∧
    (∀ x : X, x ∈ g.cluster (g.sample x) ∧
      ∀ s ∈ family (sites.map (Site.support g)) b, x ∈ s → g.cluster (g.sample x) ⊆ s) := by
  sorry

theorem site_from_observation (g : Network X V) (good : g.valid) (s : Site V)
    (legal : s.valid g) : siteFromObservation g (s.support g) = s := by
  sorry

omit [DecidableEq X] in
theorem complete_support_origin (g : Network X V) (good : g.valid) (s : Site V)
    (legal : s.valid g) (v : V) (full : s.support g = g.cluster v) :
    s.origin = some v := by
  sorry

theorem markers_iff_frequency (g : Network X V) (good : g.valid) (sites : List (Site V))
    (legal : ∀ s ∈ sites, s.valid g) (b : ℕ) :
    markerCondition g sites b ↔
      (∀ v, v ≠ g.root → b < multiplicity (sites.map (Site.support g)) (g.cluster v)) ∧
      (∀ c : Finset X, c.Nonempty → (∀ v, g.cluster v ≠ c) →
        multiplicity (sites.map (Site.support g)) c ≤ b) := by
  sorry

theorem recognition_iff (data : List (Finset X)) (b : ℕ) (r : X) :
    recognizer data b r ↔ admits data b r := by
  sorry

theorem strict_threshold_sharp (b : ℕ) (_positive : 0 < b) :
    let first := sharpNetwork 4
    let second := sharpNetwork 5
    first.arcs ≠ second.arcs ∧
    ∃ (a c : List (Site (Fin 6))),
      first.valid ∧ second.valid ∧ (∀ s ∈ a, s.valid first) ∧ (∀ s ∈ c, s.valid second) ∧
      a.map (Site.support first) = sharpData b ∧ c.map (Site.support second) = sharpData b ∧
      weakMarkerCondition first a b ∧ weakMarkerCondition second c b := by
  sorry

end ClusterMultiplicity
