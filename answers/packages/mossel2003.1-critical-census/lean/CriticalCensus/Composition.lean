module

public import CriticalCensus.Mass
public import CriticalCensus.Squares

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem shifted_density {d : ℕ} {U V G : Channel d} (T : Channel d)
    (hU : U.PosDef) (hV : V.PosDef) (hG : G.PosDef) (e : G = V + T * U * T.transpose)
    (w z : Vec d) :
    let y := w + U.mulVec (T.transpose.mulVec (G⁻¹.mulVec z))
    density U y * density V (z - T.mulVec y) =
      bell G z * (density U w * density V (T.mulVec w)) := by
  intro y
  have hbell : bell U y * bell V (z - T.mulVec y) =
      bell G z * (bell U w * bell V (T.mulVec w)) := by
    have h := complete_square T hU hV hG e w z
    dsimp only at h
    simpa only [y, bell, neg_add, add_div, Real.exp_add, mul_assoc] using
      congrArg (fun t : ℝ => Real.exp (-t / 2)) h
  unfold density
  rw [div_mul_div_comm, hbell, div_mul_div_comm, mul_div_assoc]

theorem compose_average {d : ℕ} {U V G : Channel d} (T : Channel d) (hd : 0 < d)
    (hU : U.PosDef) (hV : V.PosDef) (hG : G.PosDef) (e : G = V + T * U * T.transpose)
    (f : Vec d → ℝ) (hf : box f) (hm : Measurable f) (x : Vec d) :
    average U (fun y => average V f (T.mulVec y)) x = average G f (T.mulVec x) := by
  let K := ∫ w, density U w * density V (T.mulVec w)
  have hconv (z : Vec d) :
      (∫ u, density U u * density V (z - T.mulVec u)) = bell G z * K := by
    unfold K
    rw [← integral_add_right_eq_self (fun u => density U u * density V (z - T.mulVec u))
      (U.mulVec (T.transpose.mulVec (G⁻¹.mulVec z))), ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w =>
      shifted_density T hU hV hG e w z)
  have hK : K = (∫ z, bell G z)⁻¹ := by
    have hone {A : Channel d} (hA : A.PosDef) (y : Vec d) :
        average A (fun _ => 1) y = 1 := by
      simpa only [average, one_mul] using (density_law hd hA y).2.2.2
    have h := average_average hd hU hV T (fun _ => 1)
      (fun _ => ⟨zero_le_one, le_rfl⟩) measurable_const 0
    simp only [hone hV, hone hU, Matrix.mulVec_zero, sub_zero, one_mul, hconv,
      integral_mul_const] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  rw [average_average hd hU hV T f hf hm x]
  simp_rw [hconv, hK, average, density, div_eq_mul_inv]

end CriticalCensus
