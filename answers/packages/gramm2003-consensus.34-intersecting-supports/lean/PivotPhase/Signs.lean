module
public import PivotPhase.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PivotPhase
open Finset
open scoped Classical

variable {X R : Type*} {D : Petal X R} {c : X → Bool}

theorem test (L : Local D) (P : pins D c) : safe D c ↔ proper D c := by
  constructor
  · intro fit x y ne hx hy hj eq
    obtain ⟨a,b,miss,off⟩ := fit x y ne
    have d : a ≠ b := fun e => off (iff_of_true e eq)
    cases a <;> cases b <;> try contradiction
    · apply miss
      rcases hy with h|⟨r,h⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h,rfl⟩))
      · have z : ¬D.hit r x := fun u => hj ⟨r,u,h⟩
        exact Or.inl ⟨r,by simp [z],by simp [h]⟩
    · apply miss
      rcases hx with h|⟨r,h⟩
      · exact Or.inr (Or.inl ⟨h,rfl⟩)
      · have z : ¬D.hit r y := fun u => hj ⟨r,h,u⟩
        exact Or.inl ⟨r,by simp [h],by simp [z]⟩
  · intro h x y ne
    by_cases e : c x = c y
    · by_cases hx : live D x
      · by_cases hy : live D y
        · have b : joint D x y := by by_contra z; exact h x y ne hx hy z e
          obtain ⟨r,rx,ry⟩ := b
          by_cases ax : D.shared x
          · have z := L.together x y ne ax ⟨r,rx,ry⟩
            have ay : ¬D.next y := fun t => L.separate x y ne ax (L.kept y t) ⟨r,rx,ry⟩
            refine ⟨false,true,?_,by simp [diagonal,e]⟩
            simp [outside,ay]
            grind
          by_cases ay : D.shared y
          · have z := L.together y x ne.symm ay ⟨r,ry,rx⟩
            have a : ¬D.next x := fun t => ax (L.kept x t)
            refine ⟨true,false,?_,by simp [diagonal,e]⟩
            simp [outside,a]
            grind
          have nx : ¬D.next x := fun t => ax (L.kept x t)
          have ny : ¬D.next y := fun t => ay (L.kept y t)
          by_cases m : outside D x y true false
          · refine ⟨false,true,?_,by simp [diagonal,e]⟩
            intro u
            simp [outside,nx,ny] at m u
            obtain ⟨i,px,py⟩ := m
            obtain ⟨j,qx,qy⟩ := u
            exact L.privatePair x y ne ax ay i j px py qy qx
              ((P i x px).symm.trans (e.trans (P j y qy)))
          · exact ⟨true,false,m,by simp [diagonal,e]⟩
        · refine ⟨false,true,?_,by simp [diagonal,e]⟩
          simp [outside, live] at hy ⊢
          grind
      · refine ⟨true,false,?_,by simp [diagonal,e]⟩
        simp [outside, live] at hx ⊢
        grind
    · have b : ¬joint D x y := by
        rintro ⟨r,rx,ry⟩
        exact e ((P r x rx).trans (P r y ry).symm)
      exact ⟨true,true,by simpa [outside, joint] using b,by simp [diagonal,e]⟩

end PivotPhase
