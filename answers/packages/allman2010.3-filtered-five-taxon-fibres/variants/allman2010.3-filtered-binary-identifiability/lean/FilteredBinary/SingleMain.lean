module

public import FilteredBinary.SingleInterval
public import FilteredBinary.GenericReflection

@[expose] public section

namespace FilteredBinary.Single

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- Complete fiber against all positive seven-edge competitors, including nonsymmetric ones. -/
theorem generic_exact_fiber (p : GenericEdges) (hp : ValidGenericEdges p)
    (hl : p.a=p.b) (q : GenericEdges) (hq : ValidGenericEdges q) :
    genericObservation q=genericObservation p ↔
      ∃ z : ℝ, 1 < z ∧ 1 < fiberY (coordinates p) z ∧
        Admissible (fiber (coordinates p) z) ∧
        q=realize (fiber (coordinates p) z) := by
  have hcp := coordinates_admissible p hp
  constructor
  · intro hobs
    have hql : q.a=q.b := (symmetry_preserved hq hp hobs).1.mpr hl
    have hcq := coordinates_admissible q hq
    have hco : coordinateObservation (coordinates q)=coordinateObservation (coordinates p) := by
      funext i
      rw [← observation_formula q hql i,← observation_formula p hl i]
      exact congrFun hobs i
    obtain ⟨z,hz,hw,hf⟩ := (exact_fiber (coordinates p) (coordinates q) hcp hcq).1 hco
    refine ⟨z,hz,hw,?_,?_⟩
    · rw [← hf]
      exact hcq
    · calc
        q=realize (coordinates q) := (realize_coordinates q hq hql).symm
        _=realize (fiber (coordinates p) z) := by rw [hf]
  · rintro ⟨z,hz,hw,hf,rfl⟩
    funext i
    rw [observation_formula _ (realize_left_equal _) i,coordinates_realize _ hf,
      congrFun (observation_fiber (coordinates p) hcp z hz hw) i,
      observation_formula p hl i]

/-- The observable determinant is both necessary and sufficient for point identifiability. -/
theorem identifiable_iff_determinant (p : GenericEdges) (hp : ValidGenericEdges p)
    (hl : p.a=p.b) :
    Identifiable p ↔ determinant (coordinates p) ≠ 0 := by
  constructor
  · intro hid
    by_contra hd
    have hd0 : determinant (coordinates p)=0 := by simpa using hd
    obtain ⟨ε,hε,hlocal⟩ := positive_dimensional_fiber p hp hl hd0
    let z := X (coordinates p)+ε/2
    have hz : |z-X (coordinates p)| < ε := by
      have heq : z-X (coordinates p)=ε/2 := by dsimp [z]; ring
      rw [heq,abs_of_pos (by linarith : 0 < ε/2)]
      linarith
    have hne : z ≠ X (coordinates p) := by dsimp [z]; linarith
    have hpoint := hlocal z hz
    exact hpoint.2.2 hne (hid _ hpoint.1 hpoint.2.1)
  · intro hd q hq hobs
    have hql : q.a=q.b := (symmetry_preserved hq hp hobs).1.mpr hl
    have hco : coordinateObservation (coordinates q)=coordinateObservation (coordinates p) := by
      funext i
      rw [← observation_formula q hql i,← observation_formula p hl i]
      exact congrFun hobs i
    have hc := nondegenerate_injective (coordinates p) (coordinates q)
      (coordinates_admissible p hp) (coordinates_admissible q hq) hd hco
    calc
      q=realize (coordinates q) := (realize_coordinates q hq hql).symm
      _=realize (coordinates p) := congrArg realize hc
      _=p := realize_coordinates p hp hl

/-- The entire left-equal stratum: unequal opposite cherry and one explicit nonzero factor. -/
theorem left_identifiable_iff (p : GenericEdges) (hp : ValidGenericEdges p)
    (hl : p.a=p.b) :
    Identifiable p ↔ p.d ≠ p.e ∧ p.a*p.u*(1+p.c^2) ≠ p.c*(1+p.a^2) := by
  rw [identifiable_iff_determinant p hp hl,determinant_ne_zero_iff p hp]

end FilteredBinary.Single
