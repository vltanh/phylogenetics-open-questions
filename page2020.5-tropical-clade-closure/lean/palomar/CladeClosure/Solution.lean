import CladeClosure.Costs

namespace CladeClosureChallenge

open CladeClosure

variable {I X : Type*} [Fintype I] [Nonempty I] [Fintype X] [DecidableEq X]

theorem tropical_ultrametric (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (λ : I → ℝ) :
    IsUltrametric (tropical U λ) := by
  exact CladeClosure.tropical_ultrametric U hU λ

theorem canonical_is_greatest_normalized (U : I → Dissimilarity X)
    {C : Finset X} (hC : HasPair C) :
    height (canonical U C hC) C hC = 0 ∧
      ∀ λ a b, height (tropical U λ) C hC ≤ 0 →
        tropical U λ a b ≤ canonical U C hC a b := by
  exact CladeClosure.canonical_is_greatest_normalized U hC

theorem normalized_le_canonical (U : I → Dissimilarity X) (λ : I → ℝ)
    {C : Finset X} (hC : HasPair C) (a b : X) :
    tropical U λ a b - height (tropical U λ) C hC ≤ canonical U C hC a b := by
  exact CladeClosure.normalized_le_canonical U λ hC a b

theorem separation_maximum (U : I → Dissimilarity X) {C : Finset X}
    (hC : HasPair C) (hproper : ∃ y, y ∉ C) (λ : I → ℝ) :
    separation (tropical U λ) C hC hproper ≤
      separation (canonical U C hC) C hC hproper := by
  exact CladeClosure.separation_maximum U hC hproper λ

theorem clade_iff_positive_separation (u : Dissimilarity X) {C : Finset X}
    (hC : HasPair C) (hproper : ∃ y, y ∉ C) :
    IsClade u C ↔ 0 < separation u C hC hproper := by
  exact CladeClosure.clade_iff_positive_separation u hC hproper

theorem treeClosure_is_clade (u : Dissimilarity X) (hu : IsUltrametric u)
    (C : Finset X) : IsClade u (treeClosure u C) := by
  exact CladeClosure.treeClosure_is_clade u hu C

theorem treeClosure_minimal (u : Dissimilarity X) {C D : Finset X}
    (hD : IsClade u D) (hCD : C ⊆ D) : treeClosure u C ⊆ D := by
  exact CladeClosure.treeClosure_minimal u hD hCD

theorem hullClosure_extensive (U : I → Dissimilarity X) (C : Finset X) :
    C ⊆ hullClosure U C := by
  exact CladeClosure.hullClosure_extensive U C

theorem hullClosure_mono (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C D : Finset X} (hCD : C ⊆ D) :
    hullClosure U C ⊆ hullClosure U D := by
  exact CladeClosure.hullClosure_mono U hU hCD

theorem hullClosure_idempotent (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (C : Finset X) :
    hullClosure U (hullClosure U C) = hullClosure U C := by
  exact CladeClosure.hullClosure_idempotent U hU C

theorem realizable_iff_hullClosure (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C : Finset X} (hC : HasPair C) :
    (∃ λ, IsClade (tropical U λ) C) ↔ hullClosure U C = C := by
  exact CladeClosure.realizable_iff_hullClosure U hU hC

theorem clade_hull_characterization (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C : Finset X} (hC : HasPair C) :
    (∃ λ, IsClade (tropical U λ) C) ↔
      ∃ D : I → Finset X, (∀ j, IsClade (U j) (D j)) ∧
        ∀ x, x ∈ C ↔ ∀ j, x ∈ D j := by
  exact CladeClosure.clade_hull_characterization U hU hC

theorem realizability_topology_invariant (U V : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (hV : ∀ j, IsUltrametric (V j))
    (hUV : ∀ j D, IsClade (U j) D ↔ IsClade (V j) D)
    {C : Finset X} (hC : HasPair C) :
    (∃ λ, IsClade (tropical U λ) C) ↔ (∃ λ, IsClade (tropical V λ) C) := by
  exact CladeClosure.realizability_topology_invariant U V hU hV hUV hC

theorem clade_in_hull_iff (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C : Finset X} (hC : HasPair C) :
    (∃ w, InHull U w ∧ IsClade w C) ↔ hullClosure U C = C := by
  exact CladeClosure.clade_in_hull_iff U hU hC

theorem universal_iff_coatoms (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) :
    (∀ C : Finset X, ∃ λ, IsClade (tropical U λ) C) ↔
      ∀ a : X, ∃ j, IsClade (U j) (coatom a) := by
  exact CladeClosure.universal_iff_coatoms U hU

theorem universal_card_lower (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (hcard : 3 ≤ Fintype.card X)
    (h : ∀ C : Finset X, ∃ λ, IsClade (tropical U λ) C) :
    Fintype.card X ≤ Fintype.card I := by
  exact CladeClosure.universal_card_lower U hU hcard h

theorem universal_formula [Nonempty X] (C : Finset X) (a b : X) :
    tropical coatomMetric (universalWeights C) a b = cladeMetric C a b := by
  exact CladeClosure.universal_formula C a b

theorem universal_family [Nonempty X] (C : Finset X) :
    IsClade (tropical coatomMetric (universalWeights C)) C := by
  exact CladeClosure.universal_family C

theorem disjoint_clade_obstruction {C D : Finset X}
    (hC : HasPair C) (hD : HasPair D) (hdisj : Disjoint C D) :
    let U : Bool → Dissimilarity X := fun j => if j then cladeMetric D else cladeMetric C
    (∃ λ, IsClade (tropical U λ) C) ∧ (∃ λ, IsClade (tropical U λ) D) ∧
      ¬∃ λ, IsClade (tropical U λ) C ∧ IsClade (tropical U λ) D := by
  exact CladeClosure.disjoint_clade_obstruction hC hD hdisj

theorem canonical_scan_bound (C : Finset X) :
    Fintype.card I * (internalPairs C).card +
        Fintype.card I * (Fintype.card X)^2 + (crossPairs C).card ≤
      (2 * Fintype.card I + 1) * (Fintype.card X)^2 := by
  exact CladeClosure.canonical_scan_bound (I := I) C

end CladeClosureChallenge
