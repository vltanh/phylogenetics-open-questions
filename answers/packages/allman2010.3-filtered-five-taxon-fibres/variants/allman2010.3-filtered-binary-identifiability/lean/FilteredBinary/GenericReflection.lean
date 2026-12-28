module

public import FilteredBinary.GenericSymmetry

@[expose] public section

namespace FilteredBinary

noncomputable section

/-- Exchange the two cherries, fixing the middle taxon. -/
def cherryFlip (p : GenericEdges) : GenericEdges :=
  ⟨p.d, p.e, p.c, p.a, p.b, p.v, p.u⟩

/-- Action on minority pairs in the order 12,13,14,15,23,24,25,34,35,45. -/
def pairFlip : Fin 10 → Fin 10 := ![9, 7, 2, 5, 8, 3, 6, 1, 4, 0]

@[simp] theorem cherryFlip_involutive (p : GenericEdges) :
    cherryFlip (cherryFlip p) = p := by
  cases p
  rfl

@[simp] theorem pairFlip_involutive (i : Fin 10) : pairFlip (pairFlip i) = i := by
  fin_cases i <;> rfl

theorem valid_cherryFlip {p : GenericEdges} (hp : ValidGenericEdges p) :
    ValidGenericEdges (cherryFlip p) := by
  rcases hp with ⟨ha, ha1, hb, hb1, hc, hc1, hd, hd1, he, he1, hu, hu1, hv, hv1⟩
  exact ⟨hd, hd1, he, he1, hc, hc1, ha, ha1, hb, hb1, hv, hv1, hu, hu1⟩

theorem genericMass_cherryFlip (p : GenericEdges) (i j k l m : Bool) :
    genericMass (cherryFlip p) i j k l m = genericMass p l m k i j := by
  simp only [genericMass, cherryFlip]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem genericPairMass_cherryFlip (p : GenericEdges) (i : Fin 10) :
    genericPairMass (cherryFlip p) i = genericPairMass p (pairFlip i) := by
  fin_cases i <;>
    simp [genericPairMass, pairFlip, genericMass_cherryFlip]

theorem genericTotal_cherryFlip (p : GenericEdges) :
    (∑ i : Fin 10, genericPairMass (cherryFlip p) i) =
      ∑ i : Fin 10, genericPairMass p i := by
  simp only [genericPairMass_cherryFlip]
  let e : Fin 10 ≃ Fin 10 :=
    ⟨pairFlip, pairFlip, pairFlip_involutive, pairFlip_involutive⟩
  exact Fintype.sum_equiv e _ _ (fun i => rfl)

theorem genericObservation_cherryFlip (p : GenericEdges) (i : Fin 10) :
    genericObservation (cherryFlip p) i = genericObservation p (pairFlip i) := by
  unfold genericObservation
  rw [genericTotal_cherryFlip, genericPairMass_cherryFlip]

theorem genericObservation_cherryFlip_eq_iff (p q : GenericEdges) :
    genericObservation (cherryFlip p) = genericObservation (cherryFlip q) ↔
      genericObservation p = genericObservation q := by
  constructor
  · intro h
    funext i
    have hi := congrFun h (pairFlip i)
    simpa only [genericObservation_cherryFlip, pairFlip_involutive] using hi
  · intro h
    funext i
    simpa only [genericObservation_cherryFlip] using congrFun h (pairFlip i)

end
end FilteredBinary
