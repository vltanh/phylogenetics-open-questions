import ThreeStateFitch.Dense
import ThreeStateFitch.NormUnique

namespace ThreeStateFitch.Tube

noncomputable section

open PolynomialBox

set_option maxHeartbeats 2400000

theorem dense_nodup (c : Coefficients) : ((dense c).map Term.expo).Nodup := by
  change ([![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, 2], ![0, 0, 0, 1, 0], ![0, 0, 0, 1, 1], ![0, 0, 0, 2, 0], ![0, 0, 1, 0, 0], ![0, 0, 1, 0, 1], ![0, 0, 1, 1, 0], ![0, 0, 2, 0, 0], ![0, 1, 0, 0, 0], ![0, 1, 0, 0, 1], ![0, 1, 0, 1, 0], ![0, 1, 1, 0, 0], ![0, 2, 0, 0, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 1], ![1, 0, 0, 0, 2], ![1, 0, 0, 1, 0], ![1, 0, 0, 1, 1], ![1, 0, 0, 2, 0], ![1, 0, 1, 0, 0], ![1, 0, 1, 0, 1], ![1, 0, 1, 1, 0], ![1, 0, 2, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 1], ![1, 1, 0, 1, 0], ![1, 1, 1, 0, 0], ![1, 2, 0, 0, 0], ![2, 0, 0, 0, 0], ![2, 0, 0, 0, 1], ![2, 0, 0, 0, 2], ![2, 0, 0, 1, 0], ![2, 0, 0, 1, 1], ![2, 0, 0, 2, 0], ![2, 0, 1, 0, 0], ![2, 0, 1, 0, 1], ![2, 0, 1, 1, 0], ![2, 0, 2, 0, 0], ![2, 1, 0, 0, 0], ![2, 1, 0, 0, 1], ![2, 1, 0, 1, 0], ![2, 1, 1, 0, 0], ![2, 2, 0, 0, 0], ![3, 0, 0, 0, 0], ![3, 0, 0, 0, 1], ![3, 0, 0, 1, 0], ![3, 0, 1, 0, 0], ![3, 1, 0, 0, 0], ![4, 0, 0, 0, 0]] : List (Fin 5 → ℕ)).Nodup
  decide +kernel

theorem eval_dense (c : Coefficients) (s : ℝ) (u : Fin 4 → ℝ) :
    eval (dense c) (boxVariables s u) =
    ((c.a0 : ℝ) / coeffDen) +
    ((c.a1 : ℝ) / coeffDen) * u 3 +
    ((c.a2 : ℝ) / coeffDen) * u 3^2 +
    ((c.a3 : ℝ) / coeffDen) * u 2 +
    ((c.a4 : ℝ) / coeffDen) * u 2 * u 3 +
    ((c.a5 : ℝ) / coeffDen) * u 2^2 +
    ((c.a6 : ℝ) / coeffDen) * u 1 +
    ((c.a7 : ℝ) / coeffDen) * u 1 * u 3 +
    ((c.a8 : ℝ) / coeffDen) * u 1 * u 2 +
    ((c.a9 : ℝ) / coeffDen) * u 1^2 +
    ((c.a10 : ℝ) / coeffDen) * u 0 +
    ((c.a11 : ℝ) / coeffDen) * u 0 * u 3 +
    ((c.a12 : ℝ) / coeffDen) * u 0 * u 2 +
    ((c.a13 : ℝ) / coeffDen) * u 0 * u 1 +
    ((c.a14 : ℝ) / coeffDen) * u 0^2 +
    ((c.a15 : ℝ) / coeffDen) * s +
    ((c.a16 : ℝ) / coeffDen) * s * u 3 +
    ((c.a17 : ℝ) / coeffDen) * s * u 3^2 +
    ((c.a18 : ℝ) / coeffDen) * s * u 2 +
    ((c.a19 : ℝ) / coeffDen) * s * u 2 * u 3 +
    ((c.a20 : ℝ) / coeffDen) * s * u 2^2 +
    ((c.a21 : ℝ) / coeffDen) * s * u 1 +
    ((c.a22 : ℝ) / coeffDen) * s * u 1 * u 3 +
    ((c.a23 : ℝ) / coeffDen) * s * u 1 * u 2 +
    ((c.a24 : ℝ) / coeffDen) * s * u 1^2 +
    ((c.a25 : ℝ) / coeffDen) * s * u 0 +
    ((c.a26 : ℝ) / coeffDen) * s * u 0 * u 3 +
    ((c.a27 : ℝ) / coeffDen) * s * u 0 * u 2 +
    ((c.a28 : ℝ) / coeffDen) * s * u 0 * u 1 +
    ((c.a29 : ℝ) / coeffDen) * s * u 0^2 +
    ((c.a30 : ℝ) / coeffDen) * s^2 +
    ((c.a31 : ℝ) / coeffDen) * s^2 * u 3 +
    ((c.a32 : ℝ) / coeffDen) * s^2 * u 3^2 +
    ((c.a33 : ℝ) / coeffDen) * s^2 * u 2 +
    ((c.a34 : ℝ) / coeffDen) * s^2 * u 2 * u 3 +
    ((c.a35 : ℝ) / coeffDen) * s^2 * u 2^2 +
    ((c.a36 : ℝ) / coeffDen) * s^2 * u 1 +
    ((c.a37 : ℝ) / coeffDen) * s^2 * u 1 * u 3 +
    ((c.a38 : ℝ) / coeffDen) * s^2 * u 1 * u 2 +
    ((c.a39 : ℝ) / coeffDen) * s^2 * u 1^2 +
    ((c.a40 : ℝ) / coeffDen) * s^2 * u 0 +
    ((c.a41 : ℝ) / coeffDen) * s^2 * u 0 * u 3 +
    ((c.a42 : ℝ) / coeffDen) * s^2 * u 0 * u 2 +
    ((c.a43 : ℝ) / coeffDen) * s^2 * u 0 * u 1 +
    ((c.a44 : ℝ) / coeffDen) * s^2 * u 0^2 +
    ((c.a45 : ℝ) / coeffDen) * s^3 +
    ((c.a46 : ℝ) / coeffDen) * s^3 * u 3 +
    ((c.a47 : ℝ) / coeffDen) * s^3 * u 2 +
    ((c.a48 : ℝ) / coeffDen) * s^3 * u 1 +
    ((c.a49 : ℝ) / coeffDen) * s^3 * u 0 +
    ((c.a50 : ℝ) / coeffDen) * s^4 := by
  simp [dense,eval,termEval,monomial,Fin.prod_univ_succ,boxVariables]
  ring

theorem norm_dense (c : Coefficients) (f : PackedFrame) :
    radiusNorm (dense c) (boxRadii (unpack f)) =
      (normInt c f : ℚ) / ((frameDen : ℚ)^2 * coeffDen) := by
  norm_num [dense,radiusNorm,radiusTerm,unpack,boxRadii,Fin.prod_univ_succ,
    normInt,frameDen,coeffDen,abs_div]
  ring

theorem bound_sound (f g : PackedFrame) (c : Coefficients) (j : Fin 4)
    (h : normInt c f ≤ scaledLimit g j) :
    radiusNorm (dense c) (boxRadii (unpack f)) ≤ (unpack g).radius j := by
  rw [norm_dense]
  have hcast : (normInt c f : ℚ) ≤ (scaledLimit g j : ℚ) := by exact_mod_cast h
  apply (div_le_iff₀ (by norm_num [coeffDen,frameDen])).mpr
  apply hcast.trans
  fin_cases j <;> norm_num [scaledLimit,radiusInt,frameDen,coeffDen,unpack] <;>
    apply le_of_eq <;> ring

end
end ThreeStateFitch.Tube
