import CoherentLogDet.Defs

set_option autoImplicit false

open scoped BigOperators

namespace CoherentLogDetChallenge

open CoherentLogDet

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Covariance of a categorical draw under each row of a stochastic transition. -/
theorem conditional_variance (π : ι → ℝ) (p : Freq ι)
    (hp : stochastic p) (hπ : ∀ i, 0 ≤ π i) :
    (Matrix.diagonal (compose π p) - pairTable π p p).PosSemidef := by
  sorry

/-- Nonnegative effective edge weight from the parent-child Gram comparison. -/
theorem nonnegative_edge (fParent fChild trans : Freq ι)
    (parentPositive : fParent.PosDef) (childPositive : fChild.PosDef)
    (transitionInvertible : trans.det ≠ 0)
    (comparison : (fChild - descendants fParent trans trans).PosSemidef) :
    0 ≤ edgeWeight fParent fChild trans := by
  sorry

/-- A nonzero Gram comparison gives a positive effective edge. -/
theorem positive_edge (fParent fChild trans : Freq ι)
    (parentPositive : fParent.PosDef) (childPositive : fChild.PosDef)
    (transitionInvertible : trans.det ≠ 0)
    (comparison : (fChild - descendants fParent trans trans).PosSemidef)
    (different : fChild ≠ descendants fParent trans trans) :
    0 < edgeWeight fParent fChild trans := by
  sorry

/-- The two endpoint path weights yield the marginal-normalized logDet. -/
theorem pair_logDet (f p q : Freq ι) (π : ι → ℝ)
    (positive : f.PosDef) (hp : stochastic p) (hq : stochastic q)
    (pDet : 0 < p.det) (qDet : 0 < q.det)
    (margins : rowMargin f = π ∧ colMargin f = π)
    (πPositive : ∀ i, 0 < π i) :
    logDet (descendants f p q) =
      edgeWeight f (Matrix.diagonal (compose π p)) p +
      edgeWeight f (Matrix.diagonal (compose π q)) q := by
  sorry

/-- Subdivision of a lineage path preserves its sum of effective logDet lengths. -/
theorem edge_telescopes (f g h p q : Freq ι)
    (hf : 0 < f.det) (hg : 0 < g.det) (hh : 0 < h.det)
    (hp : 0 < p.det) (hq : 0 < q.det) :
    edgeWeight f h (p * q) = edgeWeight f g p + edgeWeight g h q := by
  sorry

/-- Matching probabilities and topology bias in the exact quartet example. -/
theorem quartet_bias :
    matchProbability false false = (47 / 128 : ℝ) ∧
    matchProbability true true = (97 / 256 : ℝ) ∧
    matchProbability false true = (93 / 256 : ℝ) ∧
    (1 / 4 : ℝ) < matchProbability false true ∧
    jcFromMatch (matchProbability true true) <
      jcFromMatch (matchProbability false false) ∧
    jcFromMatch (matchProbability true true) <
      jcFromMatch (matchProbability false true) := by
  sorry

/-- Directional second derivative of marginal-normalized logDet. -/
theorem logDet_hessian (a z : Freq ι) (detPositive : 0 < a.det)
    (rowPositive : ∀ i, 0 < rowMargin a i)
    (colPositive : ∀ j, 0 < colMargin a j) :
    HasDerivAt (deriv (fun t : ℝ => logDet (a + t • z))) (hessian a z) 0 := by
  sorry

end CoherentLogDetChallenge
