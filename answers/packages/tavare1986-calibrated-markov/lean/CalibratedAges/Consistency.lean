module

public import CalibratedAges.Population

public section

open scoped BigOperators Topology
open Filter

namespace CalibratedAges

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

theorem distance_continuous (J : Matrix n n ℝ)
    (hd : 0 < J.det) (hr : ∀ i, 0 < rowMass J i) (hc : ∀ j, 0 < colMass J j) :
    ContinuousAt pairDistance J := by
  have det_log : ContinuousAt (fun A : Matrix n n ℝ => Real.log A.det) J :=
    (Real.continuousAt_log hd.ne').comp (continuous_id.matrix_det.continuousAt)
  have row_log (i : n) : ContinuousAt (fun A : Matrix n n ℝ => Real.log (rowMass A i)) J := by
    have hrow : Continuous (fun A : Matrix n n ℝ => rowMass A i) := by
      unfold rowMass
      exact continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_apply i)
    exact (Real.continuousAt_log (hr i).ne').comp'
      (f := fun A : Matrix n n ℝ => rowMass A i) hrow.continuousAt
  have col_log (j : n) : ContinuousAt (fun A : Matrix n n ℝ => Real.log (colMass A j)) J := by
    have hcol : Continuous (fun A : Matrix n n ℝ => colMass A j) := by
      unfold colMass
      exact continuous_finsetSum _ fun i _ => (continuous_apply j).comp (continuous_apply i)
    exact (Real.continuousAt_log (hc j).ne').comp'
      (f := fun A : Matrix n n ℝ => colMass A j) hcol.continuousAt
  have rowSum : ContinuousAt (fun A : Matrix n n ℝ => ∑ i, Real.log (rowMass A i)) J :=
    tendsto_finsetSum Finset.univ fun i _ => row_log i
  have colSum : ContinuousAt (fun A : Matrix n n ℝ => ∑ j, Real.log (colMass A j)) J :=
    tendsto_finsetSum Finset.univ fun j _ => col_log j
  exact (det_log.neg.div_const 4).add ((rowSum.add colSum).div_const 8)

private theorem clock_distance_tendsto {ι : Type} {l : Filter ι}
    (π : n → ℝ) (Q : Matrix n n ℝ) (age : ℝ)
    (hπ : ∀ i, 0 < π i)
    (hkernel : stationaryKernel π (substitutionKernel Q age))
    (f : ι → Matrix n n ℝ) (h : Tendsto f l (𝓝 (pairJoint π (substitutionKernel Q age)))) :
    Tendsto (fun i => pairDistance (f i)) l (𝓝 (clockDistance π Q age)) := by
  have hd : 0 < (pairJoint π (substitutionKernel Q age)).det := by
    rw [pair_determinant]
    change 0 < (∏ i, π i) * (NormedSpace.exp (age • Q)).det ^ 2
    rw [determinant_exponential]
    exact mul_pos (Finset.prod_pos fun i _ => hπ i) (pow_pos (Real.exp_pos _) _)
  obtain ⟨hr, hc⟩ := pair_marginals π (substitutionKernel Q age) hkernel
  exact (distance_continuous _ hd (fun i => hr i ▸ hπ i) (fun i => hc i ▸ hπ i)).tendsto.comp h

theorem calibrated_clock_tendsto {ι : Type} {l : Filter ι}
    (π : n → ℝ) (Q : Matrix n n ℝ) (age referenceAge : ℝ)
    (hπ : ∀ i, 0 < π i) (hq : Q.trace < 0) (h₀ : 0 < referenceAge)
    (stationary : stationaryKernel π (substitutionKernel Q age))
    (stationaryRef : stationaryKernel π (substitutionKernel Q referenceAge))
    (f g : ι → Matrix n n ℝ)
    (hf : Tendsto f l (𝓝 (pairJoint π (substitutionKernel Q age))))
    (hg : Tendsto g l (𝓝 (pairJoint π (substitutionKernel Q referenceAge)))) :
    Tendsto (fun i => datedAge referenceAge (pairDistance (f i)) (pairDistance (g i))) l (𝓝 age) := by
  have hdf := clock_distance_tendsto π Q age hπ stationary f hf
  have hdg := clock_distance_tendsto π Q referenceAge hπ stationaryRef g hg
  obtain ⟨positive, exactAge⟩ := calibrated_clock_age π Q age referenceAge hπ hq h₀ stationary stationaryRef
  rw [← exactAge]
  exact tendsto_const_nhds.mul (hdf.div hdg positive.ne')

end

end CalibratedAges
