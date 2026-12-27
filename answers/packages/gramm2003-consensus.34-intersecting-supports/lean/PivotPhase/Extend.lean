module
public import PivotPhase.Signs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PivotPhase
open Finset
open scoped Classical

variable {X R : Type*} {D : Petal X R} {c : X → Bool}

theorem sound (L : Local D) (P : pins D c) (G : signed D c) : proper D c := by
  have side (x y : X) (a : D.shared x) (b : ¬D.shared y)
      (hy : live D y) (h : ¬joint D x y) : c x ≠ c y := by
    obtain ⟨r,ry⟩ := hy.resolve_left fun n => b (L.kept y n)
    rw [P r y ry]
    have rx : ¬D.hit r x := fun u => h ⟨r,u,ry⟩
    by_cases e : alone D x
    · exact G.2 x e r ⟨rx,y,ry⟩
    have t : ∃ z, z ≠ x ∧ D.shared z := by
      by_contra! f
      exact e fun z => ⟨fun hz => by by_contra ne; exact f z ne hz,fun eq => eq.symm ▸ a⟩
    obtain ⟨z,ne,hz⟩ := t
    have twoXZ : two D x z := by
      obtain u|⟨u,p⟩|⟨u,v,w⟩ := L.narrow
      · exact False.elim (u x a)
      · exact False.elim (ne (((p z).mp hz).trans ((p x).mp a).symm))
      · have ax := (w.2 x).mp a
        have az := (w.2 z).mp hz
        exact ⟨ne.symm,fun i => by rw [w.2]; grind⟩
    have rz := (L.cover x z twoXZ r ⟨y,ry⟩).resolve_left rx
    rw [← P r z rz]
    exact G.1 x z ne.symm a hz
  intro x y ne hx hy h
  by_cases ax : D.shared x
  · by_cases ay : D.shared y
    · exact G.1 x y ne ax ay
    · exact side x y ax ay hy h
  by_cases ay : D.shared y
  · exact Ne.symm (side y x ay ax hx (by rintro ⟨r,a,b⟩; exact h ⟨r,b,a⟩))
  obtain ⟨r,rx⟩ := hx.resolve_left fun n => ax (L.kept x n)
  obtain ⟨s,sy⟩ := hy.resolve_left fun n => ay (L.kept y n)
  rw [P r x rx, P s y sy]
  exact L.privatePair x y ne ax ay r s rx (fun b => h ⟨r,rx,b⟩) sy (fun b => h ⟨s,b,sy⟩)

theorem complete (L : Local D) (P : pins D c) (fit : proper D c) :
    ∃ d, fixed D c d ∧ signed D d := by
  rcases L.narrow with none|⟨x,ax⟩|⟨x,y,xy⟩
  · exact ⟨c,fun _ _ => rfl, fun a _ _ ha => False.elim (none a ha),
      fun a h => False.elim (none a ((h a).mpr rfl))⟩
  · have sx := (ax x).mpr rfl
    suffices Q : ∃ d, fixed D c d ∧ ∀ r, ask D x r → d x ≠ D.bit r by
      obtain ⟨d,h,g⟩ := Q
      refine ⟨d,h,?_,?_⟩
      · intro i j ne a b
        exact False.elim (ne (((ax i).mp a).trans ((ax j).mp b).symm))
      · intro i a
        have e := (a x).mp sx
        subst i
        exact g
    by_cases hx : live D x
    · refine ⟨c,fun _ _ => rfl, ?_⟩
      rintro r ⟨rx,y,ry⟩
      have ne : x ≠ y := by rintro rfl; contradiction
      rw [← P r y ry]
      exact fit x y ne hx (Or.inr ⟨r,ry⟩) (fun b => rx (L.together x y ne sx b r ry))
    by_cases u : ∃ r, ask D x r
    · obtain ⟨r,hr⟩ := u
      refine ⟨fun i => if i = x then !(D.bit r) else c i,?_,?_⟩
      · intro i h
        have ne : i ≠ x := by rintro rfl; contradiction
        simp [ne]
      · intro s hs
        rw [← L.consistent x ax r s hr hs]
        simp
    · exact ⟨c,fun _ _ => rfl,fun r hr => False.elim (u ⟨r,hr⟩)⟩
  · have ne := xy.1
    have a := (xy.2 x).mpr (Or.inl rfl)
    have b := (xy.2 y).mpr (Or.inr rfl)
    suffices Q : ∃ d, fixed D c d ∧ d x ≠ d y by
      obtain ⟨d,h,g⟩ := Q
      refine ⟨d,h,?_,?_⟩
      · intro i j z u v
        have r := (xy.2 i).mp u
        have s := (xy.2 j).mp v
        grind
      · intro i u
        exact False.elim (ne (((u x).mp a).trans ((u y).mp b).symm))
    by_cases hx : live D x
    · by_cases hy : live D y
      · exact ⟨c,fun _ _ => rfl,fit x y ne hx hy (L.separate x y ne a b)⟩
      · refine ⟨fun i => if i = y then !(c x) else c i,?_,by simp [ne]⟩
        intro i h
        have z : i ≠ y := by rintro rfl; contradiction
        simp [z]
    · refine ⟨fun i => if i = x then !(c y) else c i,?_,by simp [ne.symm]⟩
      intro i h
      have z : i ≠ x := by rintro rfl; contradiction
      simp [z]

end PivotPhase
