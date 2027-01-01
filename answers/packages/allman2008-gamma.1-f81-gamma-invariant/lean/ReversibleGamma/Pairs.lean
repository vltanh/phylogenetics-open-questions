module

public import ReversibleGamma.Common
public import ReversibleGamma.Table

@[expose] public noncomputable section

namespace ReversibleGamma

/-- The pairwise recovery criterion on arbitrary collections of pairs. The spectrum
and distances of the second representation may have unknown multiplicities. -/
theorem pair_grid_identification {Ω I J X : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [Fintype J]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (V : J → Ω → ℝ) (v : I → ℝ) (w : J → ℝ)
    (r s : Rates) (d e : X → ℝ) (hd : ∀ x, 0 < d x) (he : ∀ x, 0 < e x)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ j, 0 ≤ w j)
    (hu : Modes π U) (hz : Modes π V)
    (nv : meanDiagonal π (action π U v) = 1) (nw : meanDiagonal π (action π V w) = 1)
    (rich : ((∃ i j, 0 < v i ∧ v i < v j) ∧ (∃ x y z, d x < d y ∧ d y < d z)) ∨
      ((∃ i j k, 0 < v i ∧ v i < v j ∧ v j < v k) ∧ (∃ x y, d x < d y)))
    (obs : ∀ x, pairTransition π U v r (d x) = pairTransition π V w s (e x)) :
    r = s ∧ action π U v = action π V w ∧ d = e := by
  sorry

/-- A single same-state probability suffices for an extra pair. The witness is
a nonconstant mode that does not vanish at the chosen state. -/
theorem same_state_distance {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ) (r : Rates) (a : Ω) (d e : ℝ)
    (ha : 0 < π a) (hv : ∀ i, 0 ≤ v i) (hd : 0 ≤ d) (he : 0 ≤ e)
    (witness : ∃ i, 0 < v i ∧ U i a ≠ 0)
    (obs : π a * pairTransition π U v r d (fun x => if x = a then 1 else 0) a =
      π a * pairTransition π U v r e (fun x => if x = a then 1 else 0) a) :
    d = e := by
  sorry

end ReversibleGamma
