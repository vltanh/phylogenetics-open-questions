module

public import TriangleRegions.LocalSection

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical
open Filter Set Topology

namespace Small

variable {p : Input} {c : Cycle}

def residual (c : Cycle) (t : ℝ) := c.M-t*c.P*c.K

/-- Decrease one hybrid-edge parameter to move the ratio in either direction. -/
def correct (c : Cycle) (t : ℝ) : Cycle :=
  (c.g,c.x,c.h-max (residual c t) 0 / coH t c.P c.g,
    c.k+min (residual c t) 0 / coK t c.P c.g)

theorem corrected {t : ℝ} (h : 0 < coH t c.P c.g) (k : 0 < coK t c.P c.g) :
    residual (correct c t) t = 0 := by
  have e : residual (correct c t) t =
      residual c t - coH t c.P c.g * (max (residual c t) 0 / coH t c.P c.g) -
        coK t c.P c.g * (min (residual c t) 0 / coK t c.P c.g) := by
    obtain ⟨x,y⟩ := affine_cycle c
    obtain ⟨z,w⟩ := affine_cycle (correct c t)
    have f : residual (correct c t) t = G t c.P c.g (correct c t).h (correct c t).k := by
      unfold residual G
      rw [z,w]
      rfl
    have d : residual c t = G t c.P c.g c.h c.k := by unfold residual G;rw [x,y]
    rw [f,(affines _ _ _ _ _).1]
    have q := (affines t c.P c.g c.h c.k).1
    rw [←d] at q
    change coH t c.P c.g*(c.h-max (residual c t) 0/coH t c.P c.g-1)-
      coK t c.P c.g*(c.k+min (residual c t) 0/coK t c.P c.g)+top t c.P c.g = _
    linear_combination -q
  rw [e,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ k.ne']
  linarith [max_add_min (residual c t) 0]

theorem fixed_cycle (h : c.valid .allowed) :
    ∃ g : ℝ → Cycle, g (c.M/(c.K*c.P)) = c ∧ ContinuousAt g (c.M/(c.K*c.P)) ∧
      ∀ᶠ t in 𝓝 (c.M/(c.K*c.P)), (g t).valid .allowed ∧
        (g t).M/((g t).K*(g t).P) = t := by
  let ρ := c.M/(c.K*c.P)
  have e : c.M = ρ*c.P*c.K := by
    unfold ρ
    rw [mul_assoc,mul_comm c.P c.K,div_mul_cancel₀ _ (mul_pos h.K_pos h.1.P_pos).ne']
  have b : residual c ρ = 0 := sub_eq_zero.mpr e
  have z := to_rect h e (half_lt_self h.K_pos)
  have m : 0 < coH ρ c.P c.g := mul_pos (sq_pos_of_pos h.1.1) (sub_pos.mpr z.2.2.2.1)
  have n : 0 < coK ρ c.P c.g := mul_pos (sub_pos.mpr h.1.2.1) z.positive
  have i : correct c ρ = c := by
    simp only [correct,b,max_self,min_self,zero_div,sub_zero,add_zero]
    rfl
  have v : ContinuousAt (correct c) ρ := by
    unfold correct
    have cm : Continuous (fun t => coH t c.P c.g) := by unfold coH;fun_prop
    have cn : Continuous (fun t => coK t c.P c.g) := by unfold coK D;fun_prop
    have cr : Continuous (residual c) := by unfold residual;fun_prop
    fun_prop (disch := first | exact m.ne' | exact n.ne')
  have along : Tendsto (correct c) (𝓝 ρ) (𝓝 c) := by simpa only [i] using v.tendsto
  have both : ∀ᶠ q in 𝓝 c, 0 < q.h ∧ 0 < q.k :=
    (positive_near (show 0 < c.h from h.2.1) (show ContinuousAt Cycle.h c by unfold Cycle.h;fun_prop)).and
      (positive_near (show 0 < c.k from h.2.2.2.1)
        (show ContinuousAt Cycle.k c by unfold Cycle.k;fun_prop))
  have j : ∀ᶠ t in 𝓝 ρ, 0 < coH t c.P c.g := positive_near m (by unfold coH;fun_prop)
  have u : ∀ᶠ t in 𝓝 ρ, 0 < coK t c.P c.g := positive_near n (by unfold coK D;fun_prop)
  refine ⟨correct c,i,v,?_⟩
  filter_upwards [along.eventually both,j,u] with t f l r
  have valid : (correct c t).valid .allowed := by
    refine ⟨h.1,f.1,?_,f.2,?_⟩
    · change 0 ≤ 1-(c.h-max (residual c t) 0 / coH t c.P c.g)
      linarith [div_nonneg (le_max_right (residual c t) 0) l.le,
        Mode.upper_nonneg h.2.2.1]
    change 0 ≤ 1-(c.k+min (residual c t) 0 / coK t c.P c.g)
    linarith [div_nonpos_of_nonpos_of_nonneg (min_le_right (residual c t) 0) r.le,
      Mode.upper_nonneg h.2.2.2.2]
  refine ⟨valid,(div_eq_iff (mul_pos valid.K_pos valid.1.P_pos).ne').mpr ?_⟩
  rw [mul_comm (correct c t).K,←mul_assoc]
  exact sub_eq_zero.mp (corrected l r)

theorem Input.valid.sectionA (h : p.valid) :
    ∃ g : Point → Input, g p.aboveA = p ∧ ContinuousAt g p.aboveA ∧
      ∀ᶠ d in 𝓝 p.aboveA, (g d).valid ∧ (g d).aboveA = d :=
  gain_section (R:=fun c => c.M/(c.K*c.P)) (X:=Cycle.K) (Y:=Cycle.P) h (fun _ => rfl)
    h.1.K_pos h.1.1.P_pos (by
      unfold Cycle.K Cycle.U Cycle.V Cycle.mix Cycle.g Cycle.x Cycle.h Cycle.k
      fun_prop) (by unfold Cycle.P Cycle.g Cycle.x;fun_prop) (fixed_cycle h.1)

end Small

end TriangleRegions
