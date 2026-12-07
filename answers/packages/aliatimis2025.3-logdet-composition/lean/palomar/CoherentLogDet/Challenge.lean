import CoherentLogDet.Defs

set_option autoImplicit false

namespace CoherentLogDetChallenge

open CoherentLogDet

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem conditional_variance (π : ι → ℝ) (p : Freq ι)
    (hp : stochastic p) (hπ : ∀ i, 0 ≤ π i) :
    (Matrix.diagonal (compose π p) - pairTable π p p).PosSemidef := by
  sorry

theorem nonnegative_edge (fParent fChild trans : Freq ι)
    (parentPositive : fParent.PosDef) (_childPositive : fChild.PosDef)
    (transitionInvertible : trans.det ≠ 0)
    (comparison : (fChild - descendants fParent trans trans).PosSemidef) :
    0 ≤ edgeWeight fParent fChild trans := by
  sorry

theorem positive_edge [Nonempty ι] (fParent fChild trans : Freq ι)
    (parentPositive : fParent.PosDef) (_childPositive : fChild.PosDef)
    (transitionInvertible : trans.det ≠ 0)
    (comparison : (fChild - descendants fParent trans trans).PosSemidef)
    (different : fChild ≠ descendants fParent trans trans) :
    0 < edgeWeight fParent fChild trans := by
  sorry

theorem pair_logDet (f p q : Freq ι) (π : ι → ℝ)
    (positive : f.PosDef) (hp : stochastic p) (hq : stochastic q)
    (pDet : 0 < p.det) (qDet : 0 < q.det)
    (margins : rowMargin f = π ∧ colMargin f = π)
    (πPositive : ∀ i, 0 < π i) :
    logDet (descendants f p q) =
      edgeWeight f (Matrix.diagonal (compose π p)) p +
      edgeWeight f (Matrix.diagonal (compose π q)) q := by
  sorry

theorem edge_telescopes (f g h p q : Freq ι)
    (hf : 0 < f.det) (hg : 0 < g.det) (hh : 0 < h.det)
    (hp : 0 < p.det) (hq : 0 < q.det) :
    edgeWeight f h (p * q) = edgeWeight f g p + edgeWeight g h q := by
  sorry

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

end CoherentLogDetChallenge
