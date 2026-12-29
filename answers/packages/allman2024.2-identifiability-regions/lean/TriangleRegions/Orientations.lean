module

public import TriangleRegions.Example

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

theorem Cycle.ratio_gap {c : Cycle} {m : Mode} (h : c.valid m) :
    c.K*(c.ratios.a+c.ratios.b+2*c.ratios.u) =
      c.ratios.u*(c.g*c.h+(1-c.g)*c.k+2) := by
  have a := h.K_pos
  have b := h.1.P_pos
  have d := h.1.Q_pos
  simp only [Cycle.ratios,Ratio.a,Ratio.b,Ratio.u]
  field_simp
  unfold Cycle.P Cycle.Q Cycle.K Cycle.M Cycle.N Cycle.U Cycle.V Cycle.mix
  ring

theorem Cycle.orientation {c : Cycle} {m : Mode} (h : c.valid m) :
    0 < c.ratios.a+c.ratios.b+2*c.ratios.u ∧ (0 < c.ratios.a ∨ 0 < c.ratios.b) := by
  have u := h.1.ratio.1
  have y := h.1.1
  have a := sub_pos.mpr h.1.2.1
  have z := Mode.lower_nonneg h.2.1
  have w := Mode.lower_nonneg h.2.2.2.1
  have k := mul_pos u (show 0 < c.g*c.h+(1-c.g)*c.k+2 by positivity)
  rw [← ratio_gap h] at k
  exact ⟨pos_of_mul_pos_right k h.K_pos.le,Ratio.positive_shift (m:=m) ⟨c,h,rfl⟩⟩

theorem limited_competition {p : Params} (h : p.valid .allowed) :
    ¬ (p.observe.swapY.attainable .closed ∧ p.observe.swapZ.attainable .closed) := by
  rintro ⟨y,z⟩
  have k := (Cycle.orientation h.1).2
  rw [← h.ratios] at k
  obtain ⟨_,s⟩ := (Values.chart _ _).mp y
  obtain ⟨_,t⟩ := (Values.chart _ _).mp z
  have i := s.2.1.1.1.1
  have j := t.2.1.1.1.1
  change 0 < 1-p.observe.xz/(p.observe.x*p.observe.z) at i
  change 0 < 1-p.observe.xy/(p.observe.y*p.observe.x) at j
  rw [mul_comm] at j
  change 0 < p.observe.xy/(p.observe.x*p.observe.y)-1 ∨
    0 < p.observe.xz/(p.observe.x*p.observe.z)-1 at k
  rcases k with k|k <;> linarith

end TriangleRegions
