module

public import CriticalCensus.CenterBlock

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem normalized_difference {d b H h j : ℕ} {F : Family d} {π : Vec (d+1)}
    {A V : ℕ → Channel d} {xs : Level (d+1)} {P : Block d}
    (hm : momentsMatch F b H π A V) (hh : H ≤ h) (hh' : h ≤ 2*H)
    (hx : xs.length = b^j) (hP : describes P F h xs) (y : Level (d+1)) :
    centered b π (j+h) y - (A h).mulVec (centered b π j xs) =
      (scale b j)⁻¹ • fluctuation (scale b h) P y := by
  funext i
  have hmean := (hm h hh hh').2.1 j xs hx (Pi.single i 1)
  rw [hP] at hmean
  simp only [single_dotProduct, one_mul] at hmean
  let c := (scale b (j+h))⁻¹ * offset b π (j+h) i
  have hshift (z : Level (d+1)) :
      centered b π (j+h) z i = (scale b j)⁻¹ * divided (scale b h) z i - c := by
    simp only [centered, divided, realPoint, projected, Pi.smul_apply, smul_eq_mul,
      Int.cast_natCast, c, scale, offset, div_eq_inv_mul, mul_sub, pow_add (Real.sqrt b),
      mul_inv, mul_assoc]
  rw [Pi.sub_apply, ← hmean, Pi.smul_apply, smul_eq_mul, fluctuation, Pi.sub_apply, blockCenter]
  simp only [hshift, P.avg_sub, P.avg_mul, P.avg_const, sub_sub_sub_cancel_right, mul_sub]

end CriticalCensus
