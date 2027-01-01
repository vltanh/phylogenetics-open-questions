module

public import CriticalCensus.ReadCell

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def blockWave {d : ℕ} (L : Frame d) (a s : ℝ) (Q : Fin (d+1) → Block d)
    (xs : Level (d+1)) (y t : Vec d) : ℂ :=
  (xs.map (fun i => phi L a (Q i) (s⁻¹ • t))).prod * wave (-dotProduct t (L y))

theorem mode_product {d b H h j : ℕ} {F : Family d} {π : Vec (d+1)}
    {A V : ℕ → Channel d} {xs : Level (d+1)} {P : Block d}
    {Q : Fin (d+1) → Block d} (hp : independent F b H) (hm : momentsMatch F b H π A V)
    (hh : H ≤ h) (hh' : h ≤ 2*H) (hx : xs.length = b^j)
    (hP : describes P F h xs) (hQ : ∀ i, describes (Q i) F h [i])
    (L : Frame d) (u t : Vec d) :
    blockWave L (scale b h) (scale b j) Q xs
      (site b π (j+h) u - (A h).mulVec (centered b π j xs)) t =
      P.cavg (fun y => mode L (scale b (j+h)) u (realPoint (projected y)) t) := by
  let z := site b π (j+h) u - (A h).mulVec (centered b π j xs)
  have hsite (y : Level (d+1)) :
      centered b π (j+h) y = site b π (j+h) (realPoint (projected y)) := by
    funext i
    simp only [centered, site, scale, offset, realPoint, projected, Int.cast_natCast,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
  have hdiff (y : Level (d+1)) :
      (scale b (j+h))⁻¹ • (realPoint (projected y) - u) =
        (scale b j)⁻¹ • fluctuation (scale b h) P y - z := by
    unfold z
    rw [← normalized_difference hm hh hh' hx hP y, sub_sub_sub_cancel_right, hsite,
      site, site, ← smul_sub, sub_sub_sub_cancel_right]
  rw [blockWave, ← product_phi hp hh L _ _ hQ hP, phi, mul_comm, ← P.cavg_mul]
  apply congrArg P.cavg
  funext y
  rw [mul_comm, ← wave_add, ← sub_eq_add_neg, mode, smul_dotProduct, ← dotProduct_smul,
    ← map_smul L, hdiff, map_sub L _ z, dotProduct_sub, map_smul, dotProduct_smul, angle,
    smul_dotProduct]

end CriticalCensus
