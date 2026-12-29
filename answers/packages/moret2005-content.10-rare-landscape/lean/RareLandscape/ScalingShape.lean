module

public import RareLandscape.Profile

@[expose] public noncomputable section

open RareLandscape Finset

namespace RareLandscapeProof

variable {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
variable [Fintype X] [DecidableEq X]

/-- The maximum over unit total length and the optimal scale. -/
theorem simplex_max (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) :
    let G := fun z => ∑ y ∈ SinglePatterns P,
      Weight P y * Real.log (LeadingPoly T P.pi F.Q z y)
    let ok := fun z => NonnegTimes T z ∧ Length T z = 1 ∧
      ∀ y ∈ SinglePatterns P, 0 < LeadingPoly T P.pi F.Q z y
    ∃ u, ok u ∧ (∀ v, ok v → G v ≤ G u) ∧
      CoeffMax P F T = K P F T * (Real.log (K P F T / ExitRate P.pi F.Q) - 1) + G u := by
  intro G ok
  let a := K P F T / ExitRate P.pi F.Q
  have hγ := exit_pos P F (truth_nontrivial P)
  have ha : 0 < a := div_pos (K_pos P F T) hγ
  have hprod : ExitRate P.pi F.Q * a = K P F T := mul_div_cancel₀ _ hγ.ne'
  obtain ⟨w,hw⟩ := maximizer_exists P F T
  let u : Times V := fun e => a⁻¹ * w e
  have hu : Feasible P F T u := feasible_scale _ _ _ _ hw.1 _ (inv_pos.mpr ha)
  have hlen : Length T u = 1 := by
    change (∑ e ∈ T.arcs, a⁻¹ * w e) = 1
    rw [← mul_sum]
    exact (congrArg (a⁻¹ * ·) (maximizer_length P F T hγ w hw)).trans (inv_mul_cancel₀ ha.ne')
  have good : ok u := ⟨hu.1,hlen,hu.2⟩
  have scaled (v : Times V) (hv : ok v) :
      CoeffScore P F T (fun e => a * v e) = K P F T * (Real.log a - 1) + G v := by
    rw [coeff_scale P F T v ⟨hv.1,hv.2.2⟩ _ ha,CoeffScore,hv.2.1]
    unfold G
    linarith
  have optimum := scaled u good
  rw [show (fun e => a * u e) = w by funext e; exact mul_inv_cancel_left₀ ha.ne' _] at optimum
  refine ⟨u,good,?_,(coeff_value P F T w hw).trans optimum⟩
  intro v hv
  have h := hw.2 _ (feasible_scale P F T v ⟨hv.1,hv.2.2⟩ a ha)
  rw [scaled v hv,optimum] at h
  exact le_of_add_le_add_left h

end RareLandscapeProof
