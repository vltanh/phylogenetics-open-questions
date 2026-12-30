module

public import TriangleRegions.Boundary
public import TriangleRegions.ProfileDefs

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Weight

variable {w u : Weight} {p : Params} {d : Values} {m : Mode} {t : ℝ}

theorem positive.inv (h : w.positive) : w.inv.positive :=
  ⟨inv_pos.mpr h.1,inv_pos.mpr h.2.1,inv_pos.mpr h.2.2⟩

theorem positive.apply_pos (h : w.positive) (k : d.pos) : (w.scale d).pos :=
  ⟨mul_pos h.1 k.1,mul_pos h.2.1 k.2.1,mul_pos h.2.2 k.2.2.1,
    mul_pos (mul_pos h.1 h.2.1) k.2.2.2.1,mul_pos (mul_pos h.1 h.2.2) k.2.2.2.2.1,
    mul_pos (mul_pos h.2.1 h.2.2) k.2.2.2.2.2⟩

theorem positive.ratios (h : w.positive) (d : Values) : (w.scale d).ratios = d.ratios := by
  obtain ⟨x,y,z⟩ := h
  simp only [Values.ratios,scale,Values.x,Values.y,Values.z,Values.xy,Values.xz,Values.yz,
    mul_mul_mul_comm w.1 _ w.2.1,mul_mul_mul_comm w.1 _ w.2.2,mul_mul_mul_comm w.2.1 _ w.2.2,
    mul_div_mul_left _ _ (mul_pos x y).ne',mul_div_mul_left _ _ (mul_pos x z).ne',
    mul_div_mul_left _ _ (mul_pos y z).ne']

theorem positive.scale_inv (h : w.positive) (d : Values) : w.inv.scale (w.scale d) = d := by
  obtain ⟨x,y,z⟩ := h
  change _ = (d.x,d.y,d.z,d.xy,d.xz,d.yz)
  simp only [scale,Weight.inv,Values.x,Values.y,Values.z,Values.xy,Values.xz,Values.yz,
    Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> field_simp

theorem positive.iff (h : w.positive) :
    w.supports m d ↔ (w.inv.scale d).attainable m := by
  constructor
  · rintro ⟨p,s,rfl⟩
    exact ⟨p,s,(h.scale_inv p.observe).symm⟩
  rintro ⟨p,s,t⟩
  have e := h.inv.scale_inv d
  have z : w.inv.inv = w := by simp [Weight.inv]
  exact ⟨p,s,by rw [t]; rwa [z] at e⟩

theorem scale_cont : Continuous (fun z : Weight × Values => z.1.scale z.2) := by
  unfold scale Values.x Values.y Values.z Values.xy Values.xz Values.yz
  fun_prop

theorem supports.near (s : w.supports .allowed d) (h : w.positive) (mix : d.ratios.mixed) :
    ∀ᶠ z in 𝓝 (w,d), z.1.supports .allowed z.2 := by
  obtain ⟨x,y,a⟩ := h
  have f : ContinuousAt (fun z : Weight × Values => z.1.inv.scale z.2) (w,d) := by
    unfold scale Weight.inv Values.x Values.y Values.z Values.xy Values.xz Values.yz
    fun_prop (disch := positivity)
  have k : ∀ᶠ z in 𝓝 (w,d), z.1.positive := by
    simp only [positive,eventually_and]
    exact ⟨positive_near x (by fun_prop),positive_near y (by fun_prop),
      positive_near a (by fun_prop)⟩
  have u : w.positive := ⟨x,y,a⟩
  have n := f.eventually ((u.iff.mp s).near (by rw [u.inv.ratios]; exact mix))
  exact (k.and n).mono fun _ v => v.1.iff.mpr v.2

theorem scale_mixed (h : w.positive) (s : w.supports m d) :
    d.swapY.ratios.mixed ∧ d.swapZ.ratios.mixed := by
  have e := (h.iff.mp s).mixed
  have i : (w.inv.scale d).swapY = Weight.scale (w.inv.2.1,w.inv.1,w.inv.2.2) d.swapY := by
    unfold Values.swapY scale Values.x Values.y Values.z Values.xy Values.xz Values.yz
    dsimp only
    rw [mul_comm w.inv.2.1 w.inv.1]
  have j : (w.inv.scale d).swapZ = Weight.scale (w.inv.2.2,w.inv.2.1,w.inv.1) d.swapZ := by
    unfold Values.swapZ scale Values.x Values.y Values.z Values.xy Values.xz Values.yz
    dsimp only
    rw [mul_comm w.inv.2.2 w.inv.2.1,mul_comm w.inv.2.2 w.inv.1,mul_comm w.inv.2.1 w.inv.1]
  obtain ⟨x,y,z⟩ := h.inv
  rw [i,j,(show Weight.positive (w.inv.2.1,w.inv.1,w.inv.2.2) from ⟨y,x,z⟩).ratios,
    (show Weight.positive (w.inv.2.2,w.inv.2.1,w.inv.1) from ⟨z,y,x⟩).ratios] at e
  exact e

def adjust (u : Weight) (p : Params) : Params := (p.cycle,u.1*p.x,u.2.1*p.y,u.2.2*p.z)

theorem observe_adjust (w u : Weight) (p : Params) :
    w.scale (u.adjust p).observe = Weight.scale
      (w.1*u.1,w.2.1*u.2.1,w.2.2*u.2.2) p.observe := by
  simp only [scale,adjust,Params.observe,Params.cycle,Params.x,Params.y,Params.z,
    Values.x,Values.y,Values.z,Values.xy,Values.xz,Values.yz,Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem valid_adjust (s : p.valid .allowed) (u : Weight) (h : u.positive)
    (k : u.1 < 1 ∧ u.2.1 < 1 ∧ u.2.2 < 1) : (u.adjust p).valid .allowed := by
  have j {x y : ℝ} (a : Params.stem .allowed x) (b : 0 < y) (c : y < 1) :
      Params.stem .allowed (y*x) :=
    ⟨mul_pos b a.1,sub_pos.mpr ((mul_lt_of_lt_one_left a.1 c).trans (sub_pos.mp a.2))⟩
  exact ⟨s.1,j s.2.1 h.1 k.1,j s.2.2.1 h.2.1 k.2.1,j s.2.2.2 h.2.2 k.2.2⟩

theorem shrink (s : u.supports .allowed (inflate t d)) (a : u.positive) (b : w.positive)
    (e : 1 < t) (k : u.1 < t*w.1 ∧ u.2.1 < t*w.2.1 ∧ u.2.2 < t*w.2.2) :
    w.supports .allowed d := by
  obtain ⟨p,h,j⟩ := s
  obtain ⟨x,y,z⟩ := a
  obtain ⟨X,Y,Z⟩ := b
  have t₀ : 0 < t := by linarith
  let v : Weight := (u.1/(t*w.1),u.2.1/(t*w.2.1),u.2.2/(t*w.2.2))
  have i : v.positive := ⟨by change 0 < _/(_*_); positivity,
    by change 0 < _/(_*_); positivity,by change 0 < _/(_*_); positivity⟩
  have r := valid_adjust h v i ⟨(div_lt_one (by positivity)).mpr k.1,
    (div_lt_one (by positivity)).mpr k.2.1,(div_lt_one (by positivity)).mpr k.2.2⟩
  have eq := (show Weight.positive (t,t,t) from ⟨t₀,t₀,t₀⟩).scale_inv d
  change u.scale p.observe = Weight.scale (t,t,t) d at j
  rw [←j] at eq
  refine ⟨_,r,?_⟩
  rw [observe_adjust,←eq]
  simp only [scale,Weight.inv,v,Values.x,Values.y,Values.z,Values.xy,Values.xz,Values.yz,
    Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> field_simp
end Weight

end TriangleRegions
