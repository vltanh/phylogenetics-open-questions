module

public import CriticalCensus.FourthBound
public import CriticalCensus.TestIntegration
public import CriticalCensus.Normalize

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem uniform_fourth {d b H h : ℕ} {F : Family d} {π : Vec (d+1)}
    {A V : ℕ → Channel d} (hb : 2 ≤ b) (hp : independent F b H)
    (hm : momentsMatch F b H π A V) (hh : H ≤ h) (hh' : h ≤ 2*H) (L : Frame d) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, ∀ xs : Level (d+1), xs.length = b^j →
    let x := (A h).mulVec (centered b π j xs)
    let p := blend F (spread L b π) j h xs
    Integrable (fun z => ‖z-x‖^4 * p z) ∧ (∫ z, ‖z-x‖^4 * p z) ≤ C := by
  obtain ⟨C,hC,hbound⟩ := fourth_bound hp hh (scale b h)
  obtain ⟨K,hK,hnoise⟩ := tile_moment L 4
  refine ⟨8 * (K + C), by positivity, ?_⟩
  intro j xs hx x p
  obtain ⟨P,hP⟩ := finite_representation hp hh xs
  have hf : Continuous (fun z => ‖z-x‖^4) := by fun_prop
  obtain ⟨hint,he⟩ := test_blend (j := j) hP hb L π hf
  refine ⟨hint, ?_⟩
  rw [he]
  let s := scale b (j+h)
  have hs : 0 < s := scale_pos hb _
  have h1 : 1 ≤ s := by
    have h : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    exact one_le_pow₀ (Real.one_le_sqrt.mpr h)
  have hcell (u : Vec d) :
      (∫ z, ‖z-x‖^4 * tile L s u z) ≤ 8 * (K + ‖u-x‖^4) := by
    obtain ⟨⟨ht,hi,hm,_⟩,_⟩ := tile_balanced L hs u
    obtain ⟨hq,hj⟩ := hnoise s hs u
    refine (integral_mono (tile_integrable L hs u hf)
      ((hq.add (hi.const_mul (‖u-x‖^4))).const_mul 8) ?_).trans ?_
    · intro z
      change _ ≤ 8 * (‖z-u‖^4 * tile L s u z + ‖u-x‖^4 * tile L s u z)
      rw [← add_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (ht z)
      have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub z u x) 2).trans
        (show (‖z-u‖ + ‖u-x‖)^2 ≤ 2 * (‖z-u‖^2 + ‖u-x‖^2) by nlinarith [sq_nonneg (‖z-u‖-‖u-x‖)])
      rw [show ‖z-x‖^4 = (‖z-x‖^2)^2 by ring]
      refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
      nlinarith [sq_nonneg (‖z-u‖^2-‖u-x‖^2)]
    · simp only [Pi.add_apply]
      rw [integral_const_mul, integral_add hq (hi.const_mul _), integral_const_mul, hm,mul_one]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (hj.trans (div_le_self hK.le (one_le_pow₀ h1))) le_rfl) (by norm_num)
  refine (P.avg_mono (g := fun y => 8 * (K + ‖centered b π (j+h) y - x‖^4))
    (fun y _ => hcell _)).trans ?_
  rw [P.avg_mul, P.avg_add, P.avg_const]
  have hs' := scale_pos hb j
  have huv (y : Level (d+1)) :
      ‖centered b π (j+h) y - x‖^4 =
        ((scale b j)⁻¹)^4 * ‖fluctuation (scale b h) P y‖^4 := by
    rw [normalized_difference hm hh hh' hx hP, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs'.le),mul_pow]
  simp_rw [huv]
  rw [P.avg_mul]
  have hscale : (xs.length:ℝ)^2 = scale b j ^ 4 := by
    rw [hx,Nat.cast_pow,scale,← pow_mul,← pow_mul,show j * 4 = 2 * (j * 2) by ring,
      pow_mul (Real.sqrt (b : ℝ)) 2 (j * 2),Real.sq_sqrt (by positivity)]
  have h := hbound xs P hP
  rw [hscale] at h
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (by
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    exact h)) (by norm_num)

end CriticalCensus
