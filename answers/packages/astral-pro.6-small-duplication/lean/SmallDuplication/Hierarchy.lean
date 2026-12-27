module
public import SmallDuplication.LowILS

@[expose] public noncomputable section

namespace SmallDuplication
open MeasureTheory
open scoped Classical
variable {v n : ℕ} {G : GeneTree v n} {a b x y u p q z : Fin v}


def Groups (C : Set (Set (Fin n))) (i j k : Fin n) : Prop :=
  ∃ A ∈ C, i ∈ A ∧ j ∈ A ∧ k ∉ A

def ClusterCut (C : Set (Set (Fin n))) (i j k l : Fin n) : Prop :=
  ∃ A ∈ C, i ∈ A ∧ j ∈ A ∧ k ∉ A ∧ l ∉ A

def Supported (C : Set (Set (Fin n))) (Q : Quartet n) (s : Split) : Prop :=
  let pair := fun (i j k l : Fin 4) =>
    ClusterCut C (Q i) (Q j) (Q k) (Q l) ∨ ClusterCut C (Q k) (Q l) (Q i) (Q j)
  match s with
  | .ab_cd => pair 0 1 2 3
  | .ac_bd => pair 0 2 1 3
  | .ad_bc => pair 0 3 1 2

/-- Rooted clades on the species set and the associated unrooted quartet system. -/
structure Hierarchy (S : Quartet n → Split) where
  clades : Set (Set (Fin n))
  nested : ∀ A ∈ clades, ∀ B ∈ clades, ∀ x ∈ A, x ∈ B → A ⊆ B ∨ B ⊆ A
  quartet : ∀ Q s, Supported clades Q s → s = S Q

/-- In a loss-free, sorted family, a triple whose top split is a speciation
maps to a species triple. The pair may have a duplication ancestor. -/
structure SortedTree (G : GeneTree v n) {S : Quartet n → Split} (T : Hierarchy S) where
  root : Edge G
  representatives : ∀ Q, ∃ f, Admitted root Q f ∧ Displays G f (S Q)
  invariant : ∀ e : Edge G, RootMinimum e → ∀ Q f, Admitted root Q f ↔ Admitted e Q f
  triples : ∀ (x y z : Fin v) (i j k : Fin n), i ≠ j → i ≠ k → j ≠ k →
    G.label x = some i → G.label y = some j → G.label z = some k →
    SpeciationTriple root ![x,y,z] → ∀ a b, FacesRoot root a b →
      Side G a b x → Side G a b y → Side G b a z → Groups T.clades i j k

/-- Loss and sorting controls with a witness in the species hierarchy on good outcomes. -/
structure SortedLaws {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (P : CalendarPaths n) (gamma : ℝ) where
  species : Hierarchy S
  unsorted : Set Ω
  gapSum : Ω → ℝ
  measurable_loss : MeasurableSet (lossEvent C)
  measurable_unsorted : MeasurableSet unsorted
  gap_nonneg : ∀ w, 0 ≤ gapSum w
  gap_integrable : Integrable gapSum C.law
  spine_expectation : (∫ w, gapSum w ∂C.law) ≤ pathGapBound D R P gamma
  loss_exposure :
    (∫ w in lossEvent C, copiesPlusOne C w ∂C.law) ≤
      R.loss * D.height * (secondBound D R + physicalCopyMean D R)
  sorting_condition :
    (∫ w in unsorted \ lossEvent C, copiesPlusOne C w ∂C.law) ≤
      ∫ w, copiesPlusOne C w * min 1 (gapSum w) ∂C.law
  history : ∀ w, w ∉ lossEvent C ∪ unsorted → SortedTree (C.family w).tree species

end SmallDuplication
