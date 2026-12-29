module

public import TriangleRegions.SmallBoundary

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Small

namespace Input

variable {p : Input}

theorem valid.contS (h : p.valid) : ContinuousAt aboveS p := by
  have a := h.1.1.P_pos
  have b := h.1.1.Q_pos
  unfold aboveS Cycle.P Cycle.Q Cycle.x Cycle.g c Input.a Input.b at *
  fun_prop (disch := positivity)

theorem valid.contA (h : p.valid) : ContinuousAt aboveA p := by
  have a := h.1.1.P_pos
  have b := h.1.K_pos
  unfold aboveA Cycle.M Cycle.K Cycle.P Cycle.U Cycle.V Cycle.mix Cycle.g Cycle.h Cycle.k
    Cycle.x c Input.a Input.b at *
  fun_prop (disch := positivity)

theorem S_boundary (p : Input) :
    boundary valid (fun q => q.aboveS.identifiedS) p ↔ p.valid ∧ p.aboveS.sFront := by
  constructor
  · intro s
    exact ⟨s.1,Point.sNecessary (boundary_push (range:=Point.inS) (fun q v => ⟨q,v,rfl⟩) s.1.contS s)⟩
  rintro ⟨h,a,b,d⟩
  have v : p.aboveS.inS := ⟨p,h,rfl⟩
  let f : ℝ → Input := fun t => (p.c,t*p.a,t*p.b)
  apply boundary_shrink h ((Point.identifiedS_iff v).mpr ⟨a,b⟩) f
    (by simp only [f,one_mul]; rfl) (by unfold f; fun_prop)
  intro t u w
  obtain ⟨s,x,i,y,j⟩ := h
  have g : (f t).valid := ⟨s,mul_pos u x,(mul_lt_of_lt_one_left x w).trans i,
    mul_pos u y,(mul_lt_of_lt_one_left y w).trans j⟩
  obtain ⟨⟨r,X,Y⟩,_⟩ := (Point.inS_iff _).mp v
  refine ⟨g,?_⟩
  rw [Point.identifiedS_iff (z:=(f t).aboveS) ⟨_,g,rfl⟩]
  rintro ⟨k,l⟩
  rcases d with d|d
  · have eq : (f t).aboveS.A = t*p.aboveS.A := mul_assoc t p.a p.c.P
    change 0 ≤ I p.aboveS.ρ (f t).aboveS.A at k
    rw [eq] at k
    unfold I at d k
    linarith [mul_pos (mul_pos (sub_pos.mpr w) X) (sq_pos_of_pos r)]
  have eq : (f t).aboveS.B = t*p.aboveS.B := mul_assoc t p.b p.c.Q
  change 0 ≤ I p.aboveS.ρ (f t).aboveS.B at l
  rw [eq] at l
  unfold I at d l
  linarith [mul_pos (mul_pos (sub_pos.mpr w) Y) (sq_pos_of_pos r)]

theorem A_boundary (p : Input) :
    boundary valid (fun q => q.aboveA.identifiedA) p ↔ p.valid ∧ p.aboveA.aFront := by
  constructor
  · intro s
    exact ⟨s.1,Point.aNecessary (boundary_push (range:=Point.inA) (fun q v => ⟨q,v,rfl⟩) s.1.contA s)⟩
  rintro ⟨h,d⟩
  have v : p.aboveA.inA := ⟨p,h,rfl⟩
  let f : ℝ → Input := fun t => (p.c,p.a,t*p.b)
  apply boundary_shrink h ((Point.identifiedA_iff v).mpr ⟨d.1,.inr d.2.2.le⟩) f
    (by simp only [f,one_mul]; rfl) (by unfold f; fun_prop)
  intro t u w
  obtain ⟨s,x,i,y,j⟩ := h
  have g : (f t).valid := ⟨s,x,i,mul_pos u y,(mul_lt_of_lt_one_left y w).trans j⟩
  have b := ((Point.inA_iff _).mp v).1.2.2
  refine ⟨g,?_⟩
  rw [Point.identifiedA_iff (z:=(f t).aboveA) ⟨_,g,rfl⟩]
  have eq : (f t).aboveA.B = t*p.aboveA.B := mul_assoc t p.b p.c.P
  have e := d.2.2
  rintro ⟨_,z|z⟩
  · exact d.2.1.not_ge z
  change V p.aboveA.ρ (f t).aboveA.B p.aboveA.A ≤ 0 at z
  rw [eq] at z
  unfold V at e z
  linarith [mul_pos (mul_pos (sub_pos.mpr w) b) (sq_pos_of_ne_zero d.gap)]

end Input

namespace Point

theorem S_boundary (z : Point) :
    boundary inS identifiedS z ↔ z.inS ∧ z.sFront := by
  refine ⟨fun h => ⟨h.1,sNecessary h⟩,?_⟩
  rintro ⟨⟨p,h,rfl⟩,s⟩
  exact boundary_push (fun q k => ⟨q,k,rfl⟩) h.contS ((Input.S_boundary p).mpr ⟨h,s⟩)

theorem A_boundary (z : Point) :
    boundary inA identifiedA z ↔ z.inA ∧ z.aFront := by
  refine ⟨fun h => ⟨h.1,aNecessary h⟩,?_⟩
  rintro ⟨⟨p,h,rfl⟩,s⟩
  exact boundary_push (fun q k => ⟨q,k,rfl⟩) h.contA ((Input.A_boundary p).mpr ⟨h,s⟩)

end Point

end Small

end TriangleRegions
