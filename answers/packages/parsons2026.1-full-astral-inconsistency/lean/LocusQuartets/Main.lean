module

public import LocusQuartets.Sharp
public import LocusQuartets.PopulationTrial
public import LocusQuartets.FocalObservation
public import LocusQuartets.FamilyProjection
public import LocusQuartets.GrowthEvent
public import LocusQuartets.Species
public import LocusQuartets.RootBirthSymmetry
public import LocusQuartets.KingmanFair
public import LocusQuartets.KingmanPhysical
public import LocusQuartets.MenuProjection
public import LocusQuartets.ProductProjection
public import LocusQuartets.TailThinning
public import LocusQuartets.TailWindow

@[expose] public noncomputable section

namespace LocusQuartets

open MeasureTheory

theorem root_calculation :
    Root.count 255 = 1587600 ∧
    Root.votes Root.doubles true .xy 255 = 145794 ∧
    Root.votes Root.doubles true .xz 255 = 126662 ∧
    Root.votes Root.doubles false .xy 255 = 262848 ∧
    Root.votes Root.doubles false .xz 255 = 195420 := by
  obtain ⟨a,b,c,_,d,e,_⟩ := Root.doubles_both
  exact ⟨a,b,c,d,e⟩

theorem normalization (p : Rates) (agg : Bool) (v : View) (d : Continuation)
    (t : ℝ) (ht : 0 < t) : p.events agg v d t Set.univ = 1 := by
  have := p.probability agg v d ht
  rw [← p.law_events agg v d ht MeasurableSet.univ,probReal_univ]

end LocusQuartets
