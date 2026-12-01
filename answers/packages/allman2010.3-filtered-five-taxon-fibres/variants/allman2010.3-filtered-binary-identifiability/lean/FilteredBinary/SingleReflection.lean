module

public import FilteredBinary.SingleMain

@[expose] public section

namespace FilteredBinary.Single

theorem identifiable_cherryFlip_iff (p : GenericEdges) :
    Identifiable (cherryFlip p) ↔ Identifiable p := by
  constructor
  · intro hid q hq hobs
    have heq := hid (cherryFlip q) (valid_cherryFlip hq)
      ((genericObservation_cherryFlip_eq_iff q p).2 hobs)
    have hh := congrArg cherryFlip heq
    simpa only [cherryFlip_involutive] using hh
  · intro hid q hq hobs
    have heq := (genericObservation_cherryFlip_eq_iff q (cherryFlip p)).2 hobs
    have hobs' : genericObservation (cherryFlip q)=genericObservation p := by
      simpa only [cherryFlip_involutive] using heq
    have hh := congrArg cherryFlip (hid (cherryFlip q) (valid_cherryFlip hq) hobs')
    simpa only [cherryFlip_involutive] using hh

theorem right_identifiable_iff (p : GenericEdges) (hp : ValidGenericEdges p)
    (hr : p.d=p.e) :
    Identifiable p ↔ p.a ≠ p.b ∧ p.d*p.v*(1+p.c^2) ≠ p.c*(1+p.d^2) := by
  rw [← identifiable_cherryFlip_iff p]
  simpa only [cherryFlip] using
    left_identifiable_iff (cherryFlip p) (valid_cherryFlip hp) hr

/-- Classification of the complete exceptional union stated in the original problem. -/
theorem cherry_exception_classification (p : GenericEdges) (hp : ValidGenericEdges p)
    (heq : p.a=p.b ∨ p.d=p.e) :
    Identifiable p ↔
      (p.a=p.b ∧ p.d ≠ p.e ∧ p.a*p.u*(1+p.c^2) ≠ p.c*(1+p.a^2)) ∨
      (p.d=p.e ∧ p.a ≠ p.b ∧ p.d*p.v*(1+p.c^2) ≠ p.c*(1+p.d^2)) := by
  rcases heq with hl | hr
  · rw [left_identifiable_iff p hp hl]
    simp [hl]
  · rw [right_identifiable_iff p hp hr]
    simp [hr]

/-- Reflected complete fiber, still against all seven-edge positive competitors. -/
theorem right_exact_fiber (p : GenericEdges) (hp : ValidGenericEdges p)
    (hr : p.d=p.e) (q : GenericEdges) (hq : ValidGenericEdges q) :
    genericObservation q=genericObservation p ↔
      ∃ z : ℝ, 1 < z ∧ 1 < fiberY (coordinates (cherryFlip p)) z ∧
        Admissible (fiber (coordinates (cherryFlip p)) z) ∧
        q=cherryFlip (realize (fiber (coordinates (cherryFlip p)) z)) := by
  constructor
  · intro hobs
    have hf := (genericObservation_cherryFlip_eq_iff q p).2 hobs
    obtain ⟨z,hz,hw,hA,heq⟩ :=
      (generic_exact_fiber (cherryFlip p) (valid_cherryFlip hp) hr
        (cherryFlip q) (valid_cherryFlip hq)).1 hf
    refine ⟨z,hz,hw,hA,?_⟩
    have hh := congrArg cherryFlip heq
    simpa only [cherryFlip_involutive] using hh
  · rintro ⟨z,hz,hw,hA,rfl⟩
    have heq :=
      (generic_exact_fiber (cherryFlip p) (valid_cherryFlip hp) hr
        (realize (fiber (coordinates (cherryFlip p)) z)) (realize_valid _ hA.1)).2
          ⟨z,hz,hw,hA,rfl⟩
    have hh := (genericObservation_cherryFlip_eq_iff
      (realize (fiber (coordinates (cherryFlip p)) z)) (cherryFlip p)).2 heq
    simpa only [cherryFlip_involutive] using hh

end FilteredBinary.Single
