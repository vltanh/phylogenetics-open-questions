module

public import TriangleRegions.Inverse

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

variable {v : Ratio} {r : ℝ} {m : Mode} {c : Cycle} {d : Values} {p : Params}

theorem Cycle.valid.forward (h : c.valid m) :
    c.ratios.feasible c.odds m ∧ c.ratios.cycle c.odds = c := by
  have o := h.1.odds_pos
  have t := h.1.ratio
  obtain ⟨e,i,j⟩ := Cycle.chart_factors h rfl rfl
  have l : 0 < c.ratios.D c.odds :=
    pos_of_mul_pos_right (e.symm ▸ mul_pos t.1 o) h.K_pos.le
  have s : c.ratios.regular c.odds := ⟨t,o,l⟩
  refine ⟨(s.criteria h.1 i j).mpr h,?_⟩
  obtain ⟨a,b,x⟩ := h.1.coordinates
  obtain ⟨_,g,_⟩ := Cycle.geometry a b x
  have f := t.F_pos o
  have y := t.A_pos o
  have u := t.1
  refine Prod.ext ((div_eq_iff f.ne').mpr g.symm) (Prod.ext
    ((div_eq_iff (by positivity : c.ratios.A c.odds*(1+c.odds) ≠ 0)).mpr x.symm) ?_)
  unfold Ratio.cycle
  dsimp only
  apply Prod.ext
  · rw [i,mul_div_cancel_left₀ _ (by positivity)]
    rfl
  rw [j,mul_div_cancel_left₀ _ (by positivity)]
  rfl

theorem Params.valid.chart (h : p.valid m) :
    p.observe.feasible p.cycle.odds m ∧ p.observe.lift p.cycle.odds = p := by
  have s := h.1.forward.1.1
  have o := s.2.1
  have t := s.1.1
  obtain ⟨p₀,q₀,_⟩ := h.1.1.coordinates
  have l := (Cycle.chart_factors h.1 rfl rfl).1
  have e : p.observe.x*p.cycle.ratios.D p.cycle.odds =
      p.x*(p.cycle.ratios.u*p.cycle.odds) := by
    change p.x*p.cycle.K*_ = _
    rw [mul_assoc,l]
  have b : p.observe.y*(1+p.cycle.odds) = p.y*p.cycle.odds := by
    change p.y*p.cycle.P*_ = _
    rw [mul_assoc,p₀]
  have j : p.observe.z*p.cycle.ratios.A p.cycle.odds = p.z := by
    change p.z*p.cycle.Q*_ = _
    rw [mul_assoc,q₀,mul_one]
  constructor
  · unfold Values.feasible Values.J Values.Y Values.Z
    rw [h.ratios,e,b,j]
    refine ⟨h.pos,h.1.forward.1,?_,?_,h.2.2.2.2⟩
    · rw [mul_comm p.x,← mul_one_sub,Mode.lower_mul m (mul_pos t o)]
      exact h.2.1.2
    rw [mul_comm p.y,← mul_one_sub,Mode.lower_mul m o]
    exact h.2.2.1.2
  unfold Values.lift
  rw [h.ratios,h.1.forward.2,e,b,j,mul_div_cancel_right₀ _ (mul_pos t o).ne',
    mul_div_cancel_right₀ _ o.ne']
  rfl

namespace Values

theorem feasible.lift_valid (h : d.feasible r m) : (d.lift r).valid m := by
  have f := h.2.1.1
  have o := f.2.1
  have a := f.1.A_pos o
  have e := f.2.2
  have u := f.1.1
  have x := h.1.1
  have y := h.1.2.1
  have z := h.1.2.2.1
  refine ⟨h.2.1.valid_cycle,?_,?_,?_⟩
  · change Params.stem m (d.x * d.ratios.D r / (d.ratios.u*r))
    refine ⟨by positivity,?_⟩
    rw [← Mode.lower_mul m (mul_pos u o),mul_sub,mul_one,mul_div_cancel₀ _ (mul_pos u o).ne']
    exact h.2.2.1
  · change Params.stem m (d.y*(1+r)/r)
    refine ⟨by positivity,?_⟩
    rw [← Mode.lower_mul m o,mul_sub,mul_one,mul_div_cancel₀ _ o.ne']
    exact h.2.2.2.1
  exact ⟨mul_pos z a,h.2.2.2.2⟩

theorem determined {e : Values} (h : d.pos)
    (x : e.x = d.x) (y : e.y = d.y) (z : e.z = d.z) (rat : e.ratios = d.ratios) :
    e = d := by
  unfold ratios at rat
  rw [x,y,z,Prod.mk.injEq,Prod.mk.injEq] at rat
  have a := (mul_pos h.1 h.2.1).ne'
  have b := (mul_pos h.1 h.2.2.1).ne'
  have c := (mul_pos h.2.1 h.2.2.1).ne'
  exact Prod.ext x (Prod.ext y (Prod.ext z (Prod.ext
    ((div_left_inj₀ a).mp (sub_left_inj.mp rat.1))
    (Prod.ext ((div_left_inj₀ b).mp (sub_left_inj.mp rat.2.1))
      ((div_left_inj₀ c).mp (sub_right_inj.mp rat.2.2))))))

theorem feasible.inverse (h : d.feasible r m) :
    (d.lift r).observe = d ∧ (d.lift r).cycle.odds = r := by
  obtain ⟨eq,odds⟩ := h.2.1.inverse
  have f := h.2.1.1
  have o := f.2.1
  have d₀ := f.2.2
  have u := f.1.1
  obtain ⟨p,q,_⟩ := f.1.projections o
  refine ⟨determined h.1 ?_ ?_ ?_ (h.lift_valid.ratios.trans eq),odds⟩
  · change d.x * d.ratios.D r / (d.ratios.u*r) * (d.ratios.cycle r).K = d.x
    rw [div_mul_eq_mul_div,div_eq_iff (mul_pos u o).ne',mul_assoc,mul_comm (d.ratios.D r),f.factor]
  · change d.y * (1+r)/r * (d.ratios.cycle r).P = d.y
    rw [div_mul_eq_mul_div,div_eq_iff o.ne',mul_assoc,mul_comm (1+r),p]
  change d.z * d.ratios.A r * (d.ratios.cycle r).Q = d.z
  rw [mul_assoc,mul_comm (d.ratios.A r),q,mul_one]

theorem chart (d : Values) (m : Mode) : d.attainable m ↔ ∃ r, d.feasible r m := by
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨_,h.chart.1⟩
  rintro ⟨r,h⟩
  exact ⟨_,h.lift_valid,h.inverse.1⟩

end Values

end TriangleRegions
