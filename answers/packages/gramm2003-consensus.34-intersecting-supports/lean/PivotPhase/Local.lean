module
public import PivotPhase.Samples
public import PivotPhase.Extend
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PivotPhase
open Finset
open scoped Classical

variable {X R : Type*} {D : Petal X R} {c : X → Bool}

theorem triple (a b c : Bool) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : False := by
  cases a <;> cases b <;> cases c <;> contradiction

theorem small (A : samples D) (x y z : X) (sx : D.shared x) (sy : D.shared y)
    (sz : D.shared z) (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) : False := by
  obtain ⟨d,h,_,_⟩ := A {x,y,z} ∅ (by simp [sx,sy,sz]) (by simp [xy,yz,xz]) (by simp)
  exact triple _ _ _ (h x y xy (Or.inl (by simp)) (Or.inl (by simp)))
    (h y z yz (Or.inl (by simp)) (Or.inl (by simp)))
    (h x z xz (Or.inl (by simp)) (Or.inl (by simp)))

theorem bound (A : samples D) (kept : ∀ x, D.next x → D.shared x) : Local D := by
  refine ⟨?_,kept,?_,?_,?_,?_,?_⟩
  · by_cases hx : ∃ x, D.shared x
    · obtain ⟨x,sx⟩ := hx
      by_cases hy : ∃ y, y ≠ x ∧ D.shared y
      · obtain ⟨y,ne,sy⟩ := hy
        refine Or.inr (Or.inr ⟨x,y,ne.symm,fun z => ⟨?_,?_⟩⟩)
        · intro sz
          by_contra! h
          exact small A x y z sx sy sz ne.symm h.2.symm h.1.symm
        · rintro (rfl|rfl) <;> assumption
      · exact Or.inr (Or.inl ⟨x,fun y => ⟨fun a => by
          by_contra ne; exact hy ⟨y,ne,a⟩,fun e => e.symm ▸ sx⟩⟩)
    · exact Or.inl fun x h => hx ⟨x,h⟩
  · intro x y ne nx ny r s rx ry sy sx
    have a : (#{r,s} : ℕ) ≤ 2 := by by_cases e : r = s <;> simp [e]
    obtain ⟨d,h,_,p⟩ := A ∅ {r,s} (by simp) (by simp; omega) (fun _ => a)
    have i := p r (by simp) x rx (Or.inl ⟨rfl,nx⟩)
    have j := p s (by simp) y sy (Or.inl ⟨rfl,ny⟩)
    rw [← i,← j]
    exact h x y ne (Or.inr ⟨r,by simp,rx,ry⟩) (Or.inr ⟨s,by simp,sy,sx⟩)
  · rintro x y ne a ⟨s,sx,sy⟩ r ry
    by_contra rx
    have q : (#{r,s} : ℕ) ≤ 2 := by by_cases e : r = s <;> simp [e]
    obtain ⟨_,_,h,_⟩ := A {x} {r,s} (by simp [a]) (by simp; omega) (by simp)
    exact h x y ne (by simp) (Or.inr ⟨r,by simp,ry,rx⟩) s (by simp) sy sx
  · rintro x y ne a b ⟨r,rx,ry⟩
    obtain ⟨_,_,h,_⟩ := A {x,y} {r} (by simp [a,b]) (by simp [ne]) (by simp)
    exact h x y ne (by simp) (Or.inl (by simp)) r (by simp) ry rx
  · rintro x y ⟨ne,u⟩ r ⟨z,rz⟩
    by_contra! h
    have xz : x ≠ z := by rintro rfl; exact h.1 rz
    have yz : y ≠ z := by rintro rfl; exact h.2 rz
    obtain ⟨_,p,_,_⟩ := A {x,y} {r} (by simp [u]) (by simp [ne]) (by simp)
    exact triple _ _ _ (p x y ne (Or.inl (by simp)) (Or.inl (by simp)))
      (p y z yz (Or.inl (by simp)) (Or.inr ⟨r,by simp,rz,h.2⟩))
      (p x z xz (Or.inl (by simp)) (Or.inr ⟨r,by simp,rz,h.1⟩))
  · rintro x ax r s ⟨rx,y,ry⟩ ⟨sx,z,sz⟩
    have q : (#{r,s} : ℕ) ≤ 2 := by by_cases e : r = s <;> simp [e]
    obtain ⟨d,h,_,p⟩ := A {x} {r,s} (by simp [(ax x).mpr rfl]) (by simp; omega) (by simp)
    have a : x ≠ y := by rintro rfl; contradiction
    have b : x ≠ z := by rintro rfl; contradiction
    have j := p r (by simp) y ry (Or.inr ⟨x,by simp,a⟩)
    have k := p s (by simp) z sz (Or.inr ⟨x,by simp,b⟩)
    rw [← j, ← k]
    by_contra ne
    exact triple _ _ _ (h x y a (Or.inl (by simp)) (Or.inr ⟨r,by simp,ry,rx⟩)) ne
      (h x z b (Or.inl (by simp)) (Or.inr ⟨s,by simp,sz,sx⟩))

end PivotPhase
