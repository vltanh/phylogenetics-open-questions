module

public import TriangleCoordinates.Inverse

@[expose] public section
namespace TriangleCoordinates

/-- Exact six-coordinate stochastic image membership. -/
theorem stochastic_image (o : Coordinates) :
    (∃ p : Parameters, Stochastic p ∧ observe p = o) ↔
      Basic o ∧ ∃ r : ℝ, Feasible o r := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨observe_basic p hp, radius p, observe_feasible p hp⟩
  · rintro ⟨ho,r,hr⟩
    exact ⟨recover o r, recover_stochastic o r ho hr, observe_recover o r ho hr⟩

/-- All admissible parameters in a fibre. -/
theorem fibre_characterization (o : Coordinates) (ho : Basic o) (p : Parameters) :
    (Stochastic p ∧ observe p = o) ↔
      ∃ r : ℝ, Feasible o r ∧ recover o r = p := by
  constructor
  · rintro ⟨hp,rfl⟩
    exact ⟨radius p, observe_feasible p hp, recover_observe p hp⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨recover_stochastic o r ho hr, observe_recover o r ho hr⟩

/-- Distinct feasible certificates correspond to distinct biological parameters. -/
theorem recover_injective (o : Coordinates) (ho : Basic o) (r s : ℝ)
    (hr : Feasible o r) (hs : Feasible o s)
    (heq : recover o r = recover o s) : r = s := by
  have h := congrArg radius heq
  rwa [radius_recover o r ho hr, radius_recover o s ho hs] at h

/-- Every objective depending on the six CF coordinates has exactly the same
attainable values after eliminating the redundant biological parameter. -/
theorem objective_values (F : Coordinates → ℝ) (z : ℝ) :
    (∃ p : Parameters, Stochastic p ∧ F (observe p) = z) ↔
      ∃ o : Coordinates, Basic o ∧ (∃ r : ℝ, Feasible o r) ∧ F o = z := by
  constructor
  · rintro ⟨p,hp,hz⟩
    exact ⟨observe p, observe_basic p hp, ⟨radius p,observe_feasible p hp⟩, hz⟩
  · rintro ⟨o,ho,hr,hz⟩
    obtain ⟨p,hp,hobs⟩ := (stochastic_image o).2 ⟨ho,hr⟩
    exact ⟨p,hp,by rw [hobs]; exact hz⟩

/-- Exact rational certificates on opposite sides of an infeasible point.
Feasible stochastic fibres therefore cannot always be treated as intervals. -/
theorem noninterval_example :
    let o : Coordinates := ⟨7/18,20/27,1/2,2/3,68/135,3/10⟩
    Basic o ∧ Feasible o (2/15) ∧ Feasible o (3/10) ∧
      ¬Feasible o (1/5) ∧ (2/15 : ℝ) < 1/5 ∧ (1/5 : ℝ) < 3/10 := by
  norm_num [Basic, Feasible, U, V, P, H₁, H₂, delta]

end TriangleCoordinates
