module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem complete_square {d : ℕ} {U V G : Channel d} (T : Channel d)
    (hU : U.PosDef) (hV : V.PosDef) (hG : G.PosDef) (e : G = V + T * U * T.transpose)
    (w z : Vec d) :
    let y := w + U.mulVec (T.transpose.mulVec (G⁻¹.mulVec z))
    form U⁻¹ y + form V⁻¹ (z - T.mulVec y) =
      form G⁻¹ z + form U⁻¹ w + form V⁻¹ (T.mulVec w) := by
  intro y
  let r := G⁻¹.mulVec z
  let s := T.transpose.mulVec r
  have hz : z = V.mulVec r + T.mulVec (U.mulVec s) := by
    have h : G.mulVec r = z := by
      unfold r
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),
        Matrix.one_mulVec]
    rw [e, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
    exact h.symm
  have hres : z - T.mulVec y = V.mulVec r - T.mulVec w := by
    change z - T.mulVec (w + U.mulVec s) = _
    rw [hz, Matrix.mulVec_add, add_sub_add_right_eq_sub]
  have hform : form G⁻¹ z = dotProduct (V.mulVec r) r + dotProduct (T.mulVec (U.mulVec s)) r := by
    change dotProduct z r = _
    rw [hz, add_dotProduct]
  have htranspose (x : Vec d) : dotProduct x s = dotProduct (T.mulVec x) r := by
    unfold s
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hcancel {A : Channel d} (hA : A.PosDef) (x : Vec d) :
      A⁻¹.mulVec (A.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
      Matrix.one_mulVec]
  have hcross {A : Channel d} (hA : A.PosDef) (x v : Vec d) :
      dotProduct (A.mulVec x) (A⁻¹.mulVec v) = dotProduct v x := by
    rw [hA.inv.isHermitian.isSymm.dotProduct_mulVec_comm, hcancel hA]
  rw [hres, hform]
  change form U⁻¹ (w + U.mulVec s) + _ = _
  simp only [form, Matrix.mulVec_add, Matrix.mulVec_sub, hcancel hU, hcancel hV,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
    hcross hU, hcross hV, htranspose]
  abel

end CriticalCensus
