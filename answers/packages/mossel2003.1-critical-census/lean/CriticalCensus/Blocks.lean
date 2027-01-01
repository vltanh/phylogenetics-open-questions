module

public import CriticalCensus.Cancellation
public import CriticalCensus.Mixture
public import CriticalCensus.Duality

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def observe {d : ℕ} (b : ℕ) (π : Vec (d+1)) (J : Noise d) (j r : ℕ)
    (g : Vec d → ℝ) (ys : Level (d+1)) : ℝ :=
  if r = 0 then blur J j g (counts ys) else g (centered b π j ys)

theorem block_compare {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {J : Noise d} (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H)
    (hM : Stochastic M) (hπ : Stationary M π) (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Cells b H M π θ C J) (hL : LocalLimit b H M π θ C J)
    (j h r : ℕ) (hh : H ≤ h) (hh' : h ≤ 2*H) (xs : Level (d+1)) (hx : xs.length = b^j)
    (hv : (gramian (dual b M) (innovation M π) h).PosDef)
    (g : Vec d → ℝ) (hg : box g) (hm : Measurable g) (L : ℝ) (hpos : 0 ≤ L)
    (hfit : if r = 0 then L = 1 else quadraticError L g) :
    |forest b M h xs (observe b π J (j+h) r g) -
      transition (dual b M) (innovation M π) h g (centered b π j xs)| ≤
      (2*C) * L * residual b π θ j xs := by
  let V := gramian (dual b M) (innovation M π) h
  let x := ((dual b M)^h).transpose.mulVec (centered b π j xs)
  let q := fun z => density V (z-x)
  let e := residual b π θ j xs
  let u := fun ys => blur J (j+h) g (counts ys)
  have hC : 0 < C := by linarith
  have he : θ^j ≤ e := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have ha : 0 ≤ C * L * e := mul_nonneg (mul_nonneg hC.le hpos)
    ((pow_nonneg ht.le j).trans he)
  have noise : |forest b M h xs (observe b π J (j+h) r g) - forest b M h xs u| ≤
      C * L * e := by
    by_cases hr : r = 0
    · subst r
      rw [show observe b π J (j+h) 0 g = u from rfl, sub_self, abs_zero]
      exact ha
    rw [ite_eq_right hr] at hfit
    have hsub (ys : Level (d+1)) :
        |observe b π J (j+h) r g ys - u ys| ≤ C * L * e := by
      obtain ⟨hp, _, hi, hθ⟩ := (hD (j+h) (by omega)).1 (counts ys)
      rw [observe, ite_eq_right hr]
      refine (remove_noise hp hi hg hm hfit).trans ?_
      rw [mul_comm C L, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hθ.trans (mul_le_mul_of_nonneg_left
          ((pow_le_pow_of_le_one ht.le ht'.le (Nat.le_add_right j h)).trans he) hC.le)) hpos
    rw [← forest_sub]
    apply abs_le.mpr
    constructor
    · rw [← forest_const hM b h xs (-(C * L * e))]
      exact forest_mono hM b h xs fun y _ => (abs_le.mp (hsub y)).1
    · rw [← forest_const hM b h xs (C * L * e)]
      exact forest_mono hM b h xs fun y _ => (abs_le.mp (hsub y)).2
  have cmp : |forest b M h xs u - ∫ z, g z * q z| ≤ C * L * e := by
    unfold u
    rw [mixture_test hM hD j h hh xs hg hm]
    obtain ⟨hi, hI⟩ := hL j h hh hh' xs hx
    have hp := mixture_balanced hb hM hπ hD j h hh xs hx
    have hq := gaussian_balanced hd hv x
    have htest : quadraticError L g ∨ L = 1 := by
      split at hfit
      · exact Or.inr hfit
      · exact Or.inl hfit
    refine (compare_tests hp hq hi hg hm hpos htest).trans ?_
    rw [mul_comm C L, mul_assoc]
    exact mul_le_mul_of_nonneg_left hI hpos
  rw [transition, ite_eq_right (by omega : h ≠ 0)]
  refine (abs_sub_le _ (forest b M h xs u) _).trans ?_
  refine (add_le_add noise cmp).trans ?_
  change C * L * e + C * L * e ≤ 2 * C * L * e
  exact le_of_eq (by ring)

end CriticalCensus
