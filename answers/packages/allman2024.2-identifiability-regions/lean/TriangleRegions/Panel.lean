module

public import TriangleRegions.PanelDefs
public import TriangleRegions.ProfileBoundary

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Profile

variable {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C]
  {d e : Values} {v t : Panel A B C}

omit [Nonempty A] [Nonempty B] [Nonempty C] in
theorem Panel.mult_read (v : Panel A B C) (w : Weight) (d : Values) :
    (v.mult w).read d = v.read (w.scale d) := by
  funext i j k
  simp only [read,mult,Weight.scale,Values.x,Values.y,Values.z,Values.xy,Values.xz,
    Values.yz,Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem Panel.injective (h : v.pos) : Function.Injective v.read := by
  intro a b eq
  obtain ⟨i⟩ := ‹Nonempty A›
  obtain ⟨j⟩ := ‹Nonempty B›
  obtain ⟨k⟩ := ‹Nonempty C›
  have w : Weight.positive (v.1 i,v.2.1 j,v.2.2 k) := ⟨h.1 i,h.2.1 j,h.2.2 k⟩
  have u := congrFun (congrFun (congrFun eq i) j) k
  unfold read at u
  exact (w.scale_inv a).symm.trans
    ((congrArg (fun d => Weight.scale (Weight.inv (v.1 i,v.2.1 j,v.2.2 k)) d) u).trans
      (w.scale_inv b))

theorem Panel.proportional (h : d.pos) (s : e.pos) (u : v.pos) (k : t.read e = v.read d) :
    ∃ w : Weight, w.positive ∧ t = v.mult w ∧ w.scale e = d := by
  obtain ⟨i⟩ := ‹Nonempty A›
  obtain ⟨j⟩ := ‹Nonempty B›
  obtain ⟨l⟩ := ‹Nonempty C›
  let w : Weight := (d.x/e.x,d.y/e.y,d.z/e.z)
  have p : w.positive :=
    ⟨div_pos h.1 s.1,div_pos h.2.1 s.2.1,div_pos h.2.2.1 s.2.2.1⟩
  have at_pair (i : A) (j : B) (l : C) := congrFun (congrFun (congrFun k i) j) l
  have z : t = v.mult w := by
    refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun y => ?_) (funext fun z => ?_))
    · change t.1 x = v.1 x*(d.x/e.x)
      rw [← mul_div_assoc,eq_div_iff s.1.ne']
      exact congrArg Values.x (at_pair x j l)
    · change t.2.1 y = v.2.1 y*(d.y/e.y)
      rw [← mul_div_assoc,eq_div_iff s.2.1.ne']
      exact congrArg Values.y (at_pair i y l)
    change t.2.2 z = v.2.2 z*(d.z/e.z)
    rw [← mul_div_assoc,eq_div_iff s.2.2.1.ne']
    exact congrArg Values.z (at_pair i j z)
  rw [z,mult_read] at k
  exact ⟨w,p,z,injective u k⟩

theorem panel_match (h : d.pos) (u : v.pos) (T : Set (Panel A B C)) :
    (∃ t ∈ T, ∃ p : Params, p.valid .allowed ∧ t.read p.observe = v.read d) ↔
      ∃ w ∈ weights v T, w.supports .allowed d := by
  constructor
  · rintro ⟨t,a,p,s,e⟩
    obtain ⟨w,b,rfl,k⟩ := Panel.proportional h s.pos u e
    exact ⟨w,⟨b,a⟩,p,s,k⟩
  rintro ⟨w,⟨_,a⟩,p,s,rfl⟩
  exact ⟨_,a,p,s,v.mult_read w p.observe⟩

end Profile

end TriangleRegions
