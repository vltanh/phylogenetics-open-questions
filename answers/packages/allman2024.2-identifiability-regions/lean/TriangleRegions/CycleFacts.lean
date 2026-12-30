module

public import TriangleRegions.Defs

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

namespace Mode

variable {m : Mode} {x y : ℝ}

theorem lower_nonneg (h : m.lower x) : 0 ≤ x := by
  unfold lower at h
  split at h
  · exact h
  · exact h.le

theorem upper_nonneg (h : m.upper x) : 0 ≤ x := by
  unfold upper at h
  split at h
  · exact h.le
  · exact h

theorem lower_mul (m : Mode) (p : 0 < y) : m.lower (y*x) ↔ m.lower x := by
  unfold lower
  split
  · exact mul_nonneg_iff_of_pos_left p
  · exact mul_pos_iff_of_pos_left p

theorem upper_mul (m : Mode) (p : 0 < y) : m.upper (y*x) ↔ m.upper x := by
  unfold upper
  split
  · exact mul_pos_iff_of_pos_left p
  · exact mul_nonneg_iff_of_pos_left p

end Mode

namespace Cycle

variable {c : Cycle} {m : Mode}

theorem proper.mix_pos (h : c.proper) : 0 < c.mix :=
  mul_pos h.1 (sub_pos.mpr h.2.1)

theorem proper.P_pos (h : c.proper) : 0 < c.P :=
  add_pos h.1 (mul_pos (sub_pos.mpr h.2.1) h.2.2.1)

theorem proper.P_lt (h : c.proper) : c.P < 1 := by
  unfold P
  linarith [mul_pos (sub_pos.mpr h.2.1) (sub_pos.mpr h.2.2.2)]

theorem proper.Q_pos (h : c.proper) : 0 < c.Q :=
  add_pos (sub_pos.mpr h.2.1) (mul_pos h.1 h.2.2.1)

theorem proper.Q_lt (h : c.proper) : c.Q < 1 := by
  unfold Q
  linarith [mul_pos h.1 (sub_pos.mpr h.2.2.2)]

theorem valid.U_nonneg (h : c.valid m) : 0 ≤ c.U :=
  mul_nonneg (sq_nonneg _) (Mode.lower_nonneg h.2.1)

theorem valid.V_nonneg (h : c.valid m) : 0 ≤ c.V :=
  mul_nonneg (sq_nonneg _) (Mode.lower_nonneg h.2.2.2.1)

theorem valid.K_pos (h : c.valid m) : 0 < c.K :=
  add_pos_of_nonneg_of_pos (add_nonneg h.U_nonneg h.V_nonneg)
    (mul_pos h.1.mix_pos (by linarith [h.1.2.2.2]))

theorem valid.M_pos (h : c.valid m) : 0 < c.M :=
  add_pos_of_nonneg_of_pos (add_nonneg h.U_nonneg (mul_nonneg h.1.2.2.1.le h.V_nonneg))
    (mul_pos (by norm_num) h.1.mix_pos)

theorem valid.N_pos (h : c.valid m) : 0 < c.N :=
  add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg h.1.2.2.1.le h.U_nonneg) h.V_nonneg)
    (mul_pos (by norm_num) h.1.mix_pos)

theorem product_gap (c : Cycle) : c.P*c.Q - c.x = c.mix * (1-c.x)^2 := by
  unfold P Q mix
  ring

theorem proper.gap (h : c.proper) : c.x < c.P*c.Q := by
  rw [← sub_pos,product_gap]
  exact mul_pos h.mix_pos (sq_pos_of_pos (sub_pos.mpr h.2.2.2))

theorem proper.ratio (h : c.proper) : c.ratios.valid := by
  have p := mul_pos h.P_pos h.Q_pos
  exact ⟨sub_pos.mpr ((div_lt_one p).mpr h.gap),sub_lt_self _ (div_pos h.2.2.1 p)⟩

theorem mirror_valid (h : c.valid m) : c.mirror.valid m := by
  refine ⟨⟨sub_pos.mpr h.1.2.1,sub_lt_self 1 h.1.1,h.1.2.2⟩,
    h.2.2.2.1,h.2.2.2.2,h.2.1,h.2.2.1⟩

theorem mirror_eq (c : Cycle) :
    c.mirror.K = c.K ∧ c.mirror.P = c.Q ∧ c.mirror.Q = c.P ∧
    c.mirror.M = c.N ∧ c.mirror.N = c.M := by
  simp only [mirror,K,P,Q,M,N,U,V,mix,g,x,h,k]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

end Cycle

namespace Params

variable {p : Params} {m : Mode}

theorem valid.pos (h : p.valid m) : p.observe.pos := by
  obtain ⟨h,x,y,z⟩ := h
  exact ⟨mul_pos x.1 h.K_pos,mul_pos y.1 h.1.P_pos,mul_pos z.1 h.1.Q_pos,
    mul_pos (mul_pos x.1 y.1) h.M_pos,mul_pos (mul_pos x.1 z.1) h.N_pos,
    mul_pos (mul_pos y.1 z.1) h.1.2.2.1⟩

theorem valid.ratios (h : p.valid m) : p.observe.ratios = p.cycle.ratios := by
  obtain ⟨h,x,y,z⟩ := h
  have xp := x.1
  have yp := y.1
  have zp := z.1
  have l := h.K_pos
  have r := h.1.P_pos
  have s := h.1.Q_pos
  simp only [Values.ratios,Values.xy,Values.xz,Values.yz,Values.x,Values.y,Values.z,
    observe,Cycle.ratios,Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> field_simp

theorem mirror_value (p : Params) : p.mirror.observe = p.observe.mirror := by
  obtain ⟨k,l,r,m,n⟩ := p.cycle.mirror_eq
  change (p.x * p.cycle.mirror.K,p.z * p.cycle.mirror.P,p.y * p.cycle.mirror.Q,
    p.x*p.z*p.cycle.mirror.M,p.x*p.y*p.cycle.mirror.N,p.z*p.y*p.cycle.x) = _
  rw [k,l,r,m,n,mul_comm p.z p.y]
  rfl

end Params

end TriangleRegions
