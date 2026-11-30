import Mathlib

-- BEGIN SHARED DEFINITIONS
/-!
Coordinate definitions for the clades occurring in a finite tropical hull.
Only off-diagonal entries are used. No graph-realization theorem is assumed here.
-/

namespace CladeClosure

abbrev Dissimilarity (X : Type*) := X → X → ℝ

def IsUltrametric {X : Type*} (u : Dissimilarity X) : Prop :=
  (∀ a b, u a b = u b a) ∧
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → u a b ≤ max (u a c) (u b c)

def HasPair {X : Type*} (C : Finset X) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, a ≠ b

def IsClade {X : Type*} (u : Dissimilarity X) (C : Finset X) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
    ∀ x ∈ C, ∀ y, y ∉ C → u a b < u x y

def internalPairs {X : Type*} [DecidableEq X] (C : Finset X) : Finset (X × X) :=
  (C.product C).filter (fun p => p.1 ≠ p.2)

theorem internalPairs_nonempty {X : Type*} [DecidableEq X]
    {C : Finset X} (hC : HasPair C) : (internalPairs C).Nonempty := by
  rcases hC with ⟨a, ha, b, hb, hab⟩
  exact ⟨(a, b), by simp [internalPairs, ha, hb, hab]⟩

noncomputable def height {X : Type*} [DecidableEq X]
    (u : Dissimilarity X) (C : Finset X) (hC : HasPair C) : ℝ :=
  (internalPairs C).sup' (internalPairs_nonempty hC) (fun p => u p.1 p.2)

noncomputable def finiteMax {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

noncomputable def tropical {I X : Type*} [Fintype I] [Nonempty I]
    (U : I → Dissimilarity X) (λ : I → ℝ) : Dissimilarity X :=
  fun a b => finiteMax (fun j => λ j + U j a b)

def InHull {I X : Type*} [Fintype I] [Nonempty I]
    (U : I → Dissimilarity X) (w : Dissimilarity X) : Prop :=
  ∃ λ : I → ℝ, ∀ a b, a ≠ b → w a b = tropical U λ a b

noncomputable def canonical {I X : Type*} [Fintype I] [Nonempty I] [DecidableEq X]
    (U : I → Dissimilarity X) (C : Finset X) (hC : HasPair C) : Dissimilarity X :=
  tropical U (fun j => -height (U j) C hC)

noncomputable def treeClosure {X : Type*} [Fintype X] [DecidableEq X]
    (u : Dissimilarity X) (C : Finset X) : Finset X := by
  classical
  exact if hC : HasPair C then
    Finset.univ.filter (fun y => ∀ x ∈ C, x = y ∨ u x y ≤ height u C hC)
  else C

noncomputable def hullClosure {I X : Type*} [Fintype I] [Nonempty I]
    [Fintype X] [DecidableEq X] (U : I → Dissimilarity X) (C : Finset X) : Finset X := by
  classical
  exact Finset.univ.filter (fun x => ∀ j, x ∈ treeClosure (U j) C)

def crossPairs {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset X) : Finset (X × X) := C.product (Finset.univ \ C)

theorem crossPairs_nonempty {X : Type*} [Fintype X] [DecidableEq X]
    {C : Finset X} (hC : HasPair C) (hproper : ∃ y, y ∉ C) :
    (crossPairs C).Nonempty := by
  rcases hC with ⟨a, ha, b, hb, hab⟩
  rcases hproper with ⟨y, hy⟩
  exact ⟨(a, y), by simp [crossPairs, ha, hy]⟩

noncomputable def separation {X : Type*} [Fintype X] [DecidableEq X]
    (u : Dissimilarity X) (C : Finset X) (hC : HasPair C)
    (hproper : ∃ y, y ∉ C) : ℝ :=
  (crossPairs C).inf' (crossPairs_nonempty hC hproper) (fun p => u p.1 p.2) -
    height u C hC

noncomputable def coatom {X : Type*} [Fintype X] [DecidableEq X]
    (a : X) : Finset X := Finset.univ.erase a

def coatomMetric {X : Type*} [DecidableEq X] (i : X) : Dissimilarity X :=
  fun a b => if a = i ∨ b = i then 2 else 1

def cladeMetric {X : Type*} [DecidableEq X] (C : Finset X) : Dissimilarity X :=
  fun a b => if a ∈ C ∧ b ∈ C then 1 else 2

def universalWeights {X : Type*} [DecidableEq X] (C : Finset X) (i : X) : ℝ :=
  if i ∈ C then -1 else 0

end CladeClosure
-- END SHARED DEFINITIONS

namespace CladeClosureChallenge

open CladeClosure

variable {I X : Type*} [Fintype I] [Nonempty I] [Fintype X] [DecidableEq X]

theorem tropical_ultrametric (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (λ : I → ℝ) :
    IsUltrametric (tropical U λ) := by
  sorry

theorem canonical_is_greatest_normalized (U : I → Dissimilarity X)
    {C : Finset X} (hC : HasPair C) :
    height (canonical U C hC) C hC = 0 ∧
      ∀ λ a b, height (tropical U λ) C hC ≤ 0 →
        tropical U λ a b ≤ canonical U C hC a b := by
  sorry

theorem normalized_le_canonical (U : I → Dissimilarity X) (λ : I → ℝ)
    {C : Finset X} (hC : HasPair C) (a b : X) :
    tropical U λ a b - height (tropical U λ) C hC ≤ canonical U C hC a b := by
  sorry

theorem separation_maximum (U : I → Dissimilarity X) {C : Finset X}
    (hC : HasPair C) (hproper : ∃ y, y ∉ C) (λ : I → ℝ) :
    separation (tropical U λ) C hC hproper ≤
      separation (canonical U C hC) C hC hproper := by
  sorry

theorem clade_iff_positive_separation (u : Dissimilarity X) {C : Finset X}
    (hC : HasPair C) (hproper : ∃ y, y ∉ C) :
    IsClade u C ↔ 0 < separation u C hC hproper := by
  sorry

theorem treeClosure_is_clade (u : Dissimilarity X) (hu : IsUltrametric u)
    (C : Finset X) : IsClade u (treeClosure u C) := by
  sorry

theorem treeClosure_minimal (u : Dissimilarity X) {C D : Finset X}
    (hD : IsClade u D) (hCD : C ⊆ D) : treeClosure u C ⊆ D := by
  sorry

theorem hullClosure_extensive (U : I → Dissimilarity X) (C : Finset X) :
    C ⊆ hullClosure U C := by
  sorry

theorem hullClosure_mono (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C D : Finset X} (hCD : C ⊆ D) :
    hullClosure U C ⊆ hullClosure U D := by
  sorry

theorem hullClosure_idempotent (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (C : Finset X) :
    hullClosure U (hullClosure U C) = hullClosure U C := by
  sorry

theorem realizable_iff_hullClosure (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C : Finset X} (hC : HasPair C) :
    (∃ λ, IsClade (tropical U λ) C) ↔ hullClosure U C = C := by
  sorry

theorem clade_hull_characterization (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C : Finset X} (hC : HasPair C) :
    (∃ λ, IsClade (tropical U λ) C) ↔
      ∃ D : I → Finset X, (∀ j, IsClade (U j) (D j)) ∧
        ∀ x, x ∈ C ↔ ∀ j, x ∈ D j := by
  sorry

theorem realizability_topology_invariant (U V : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (hV : ∀ j, IsUltrametric (V j))
    (hUV : ∀ j D, IsClade (U j) D ↔ IsClade (V j) D)
    {C : Finset X} (hC : HasPair C) :
    (∃ λ, IsClade (tropical U λ) C) ↔ (∃ λ, IsClade (tropical V λ) C) := by
  sorry

theorem clade_in_hull_iff (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C : Finset X} (hC : HasPair C) :
    (∃ w, InHull U w ∧ IsClade w C) ↔ hullClosure U C = C := by
  sorry

theorem universal_iff_coatoms (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) :
    (∀ C : Finset X, ∃ λ, IsClade (tropical U λ) C) ↔
      ∀ a : X, ∃ j, IsClade (U j) (coatom a) := by
  sorry

theorem universal_card_lower (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (hcard : 3 ≤ Fintype.card X)
    (h : ∀ C : Finset X, ∃ λ, IsClade (tropical U λ) C) :
    Fintype.card X ≤ Fintype.card I := by
  sorry

theorem universal_formula [Nonempty X] (C : Finset X) (a b : X) :
    tropical coatomMetric (universalWeights C) a b = cladeMetric C a b := by
  sorry

theorem universal_family [Nonempty X] (C : Finset X) :
    IsClade (tropical coatomMetric (universalWeights C)) C := by
  sorry

theorem disjoint_clade_obstruction {C D : Finset X}
    (hC : HasPair C) (hD : HasPair D) (hdisj : Disjoint C D) :
    let U : Bool → Dissimilarity X := fun j => if j then cladeMetric D else cladeMetric C
    (∃ λ, IsClade (tropical U λ) C) ∧ (∃ λ, IsClade (tropical U λ) D) ∧
      ¬∃ λ, IsClade (tropical U λ) C ∧ IsClade (tropical U λ) D := by
  sorry

theorem canonical_scan_bound (C : Finset X) :
    Fintype.card I * (internalPairs C).card +
        Fintype.card I * (Fintype.card X)^2 + (crossPairs C).card ≤
      (2 * Fintype.card I + 1) * (Fintype.card X)^2 := by
  sorry

end CladeClosureChallenge
