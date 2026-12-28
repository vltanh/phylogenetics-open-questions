module

public import TriangleRegions.Faces

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Params

variable {p : Params} {m : Mode}

theorem valid.box (h : p.valid m) : p ∈ Icc 0 1 :=
  ⟨⟨⟨h.1.1.1.le,h.1.1.2.2.1.le,Mode.lower_nonneg h.1.2.1,Mode.lower_nonneg h.1.2.2.2.1⟩,
      h.2.1.1.le,h.2.2.1.1.le,h.2.2.2.1.le⟩,
    ⟨h.1.1.2.1.le,h.1.1.2.2.2.le,sub_nonneg.mp (Mode.upper_nonneg h.1.2.2.1),
      sub_nonneg.mp (Mode.upper_nonneg h.1.2.2.2.2)⟩,sub_nonneg.mp (Mode.lower_nonneg h.2.1.2),
      sub_nonneg.mp (Mode.lower_nonneg h.2.2.1.2),sub_nonneg.mp (Mode.lower_nonneg h.2.2.2.2)⟩

theorem box_dense (h : p ∈ Icc 0 1) : p ∈ closure {q : Params | q.valid .allowed} := by
  let I := Ioo (0 : ℝ) 1
  apply closure_mono (s:=(I ×ˢ I ×ˢ I ×ˢ I) ×ˢ I ×ˢ I ×ˢ I)
  · rintro ⟨⟨g,x,h,k⟩,X,Y,Z⟩ ⟨⟨a,b,c,d⟩,e,f,j⟩
    exact ⟨⟨⟨a.1,a.2,b.1,b.2⟩,c.1,sub_nonneg.mpr c.2.le,d.1,sub_nonneg.mpr d.2.le⟩,
      ⟨e.1,sub_pos.mpr e.2⟩,⟨f.1,sub_pos.mpr f.2⟩,⟨j.1,sub_pos.mpr j.2⟩⟩
  simp only [I,closure_prod_eq,closure_Ioo zero_ne_one]
  obtain ⟨⟨⟨a,b,c,d⟩,e,f,j⟩,⟨A,B,C,D⟩,E,F,J⟩ := h
  exact ⟨⟨⟨a,A⟩,⟨b,B⟩,⟨c,C⟩,d,D⟩,⟨e,E⟩,⟨f,F⟩,j,J⟩

theorem degenerate (d : p.observe.pos)
    (e : p.cycle.g = 0 ∨ p.cycle.g = 1 ∨ p.cycle.x = 1) :
    p.observe.ratios = (0,0,0) := by
  have a : p.observe.xy = p.observe.x*p.observe.y ∧
      p.observe.xz = p.observe.x*p.observe.z ∧ p.observe.yz = p.observe.y*p.observe.z := by
    simp only [Values.xy,Values.xz,Values.yz,Values.x,Values.y,Values.z,observe,
      Cycle.K,Cycle.P,Cycle.Q,Cycle.M,Cycle.N,Cycle.U,Cycle.V,Cycle.mix]
    rcases e with h|h|h <;> rw [h] <;> refine ⟨?_,?_,?_⟩ <;> ring
  unfold Values.ratios
  rw [a.1,a.2.1,a.2.2,div_self (mul_pos d.1 d.2.1).ne',div_self (mul_pos d.1 d.2.2.1).ne',
    div_self (mul_pos d.2.1 d.2.2.1).ne',sub_self]

theorem limiting (h : p ∈ Icc 0 1) (d : p.observe.pos) (nz : p.observe.ratios ≠ (0,0,0)) :
    p.valid .closed := by
  have nondeg : ¬ (p.cycle.g = 0 ∨ p.cycle.g = 1 ∨ p.cycle.x = 1) :=
    fun e => nz (degenerate d e)
  push Not at nondeg
  obtain ⟨⟨⟨a,b,c,k⟩,e,f,j⟩,⟨A,B,C,K⟩,E,F,J⟩ := h
  refine ⟨⟨⟨a.lt_of_ne (Ne.symm nondeg.1),A.lt_of_ne nondeg.2.1,?_,B.lt_of_ne nondeg.2.2⟩,
    c,sub_nonneg.mpr C,k,sub_nonneg.mpr K⟩,⟨?_,sub_nonneg.mpr E⟩,
    ⟨?_,sub_nonneg.mpr F⟩,⟨?_,sub_nonneg.mpr J⟩⟩
  · exact pos_of_mul_pos_right d.2.2.2.2.2 (mul_nonneg f j)
  · exact e.lt_of_ne fun hz => d.1.ne (by
      change 0 = p.x*p.cycle.K
      rw [← show 0 = p.x from hz,zero_mul])
  · exact f.lt_of_ne fun hz => d.2.1.ne (by
      change 0 = p.y*p.cycle.P
      rw [← show 0 = p.y from hz,zero_mul])
  exact j.lt_of_ne fun hz => d.2.2.1.ne (by
    change 0 = p.z*p.cycle.Q
    rw [← show 0 = p.z from hz,zero_mul])

end Params

theorem Values.limit_iff {d : Values} (s : d.pos) (nz : d.ratios ≠ (0,0,0)) :
    d ∈ closure {e : Values | e.attainable .allowed} ↔ d.attainable .closed := by
  have eq : {e : Values | e.attainable .allowed} =
      Params.observe '' {q : Params | q.valid .allowed} := rfl
  rw [eq]
  constructor
  · intro h
    have sub : {q : Params | q.valid .allowed} ⊆ Icc 0 1 := fun _ hq => Params.valid.box hq
    obtain ⟨p,hp,rfl⟩ := closure_minimal (image_mono sub)
      (isCompact_Icc.image Params.observe_continuous).isClosed h
    exact ⟨p,Params.limiting hp s nz,rfl⟩
  rintro ⟨p,hp,rfl⟩
  exact mem_closure_image Params.observe_continuous.continuousAt (Params.box_dense hp.box)

end TriangleRegions
