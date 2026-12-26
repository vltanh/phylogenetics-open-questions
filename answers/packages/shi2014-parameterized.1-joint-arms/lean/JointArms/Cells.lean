module
public import JointArms.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointArms
open Finset
open scoped Classical

variable {X I C G H : Type}

theorem splitCherry {T : Profile X I} {a b : X} {arm : X → I → G} {c : X → C}
    (P : PathData T a b arm) (v : Valid T c) (d : c a ≠ c b) :
    Alone c a ∨ Alone c b := by
  by_contra h
  unfold Alone at h
  push Not at h
  obtain ⟨⟨x,hx,xa⟩,⟨y,hy,yb⟩⟩ := h
  apply P.cross x y ⟨xa, fun e => d (by rw [← hx,e])⟩
    ⟨fun e => d (by rw [← hy,e]),yb⟩ (fun e => d (by rw [← hx,← hy,e]))
  exact (v.1 a x b y (Ne.symm xa) (Ne.symm yb) hx.symm hy.symm).2 d P.first

theorem sameCell {T : Profile X I} {a b : X} {arm : X → I → G} {c : X → C}
    (P : PathData T a b arm) (v : Valid T c) (d : c a = c b)
    (x y : X) (hx : Away a b x) (hy : Away a b y) (e : c x = c y) :
    arm x = arm y := by
  by_cases h : x = y
  · rw [h]
  funext i
  exact (P.classify x y hx hy h i).mp
    (((v.1 a b x y P.ne h d e).1 P.first i).mp (P.cherry x y hx hy h))

theorem joined {a b : X} {arm : X → G} {c : X → C}
    (eq : c a = c b) (j : G)
    (pairs : ∀ x y, Away a b x → Away a b y → c x = c y → arm x = arm y)
    (choice : ∀ x, Away a b x → c x = c a → arm x = j) :
    Refines c (keep a b arm j) := by
  intro x y e
  unfold keep
  split_ifs with hx hy hy
  · rfl
  · have h : c y = c a := e.symm.trans (hx.elim (by rintro rfl; rfl)
        (by rintro rfl; exact eq.symm))
    exact (choice y (not_or.mp hy) h).symm
  · have h : c x = c a := e.trans (hy.elim (by rintro rfl; rfl)
        (by rintro rfl; exact eq.symm))
    exact choice x (not_or.mp hx) h
  exact pairs x y (not_or.mp hx) (not_or.mp hy) e

theorem unrooted {T : Profile X I} {a b : X} {arm : X → I → G} {c : X → C}
    (P : PathData T a b arm) (v : Valid T c) (other : ∃ x, Away a b x) :
    Alone c a ∨ Alone c b ∨ ∃ x, Away a b x ∧ Refines c (keep a b arm (arm x)) := by
  by_cases eq : c a = c b
  · right
    right
    have pair := sameCell P v eq
    by_cases ex : ∃ x, Away a b x ∧ c x = c a
    · obtain ⟨x,hx,h⟩ := ex
      exact ⟨x,hx,joined eq _ pair (fun y hy e => pair y x hy hx (e.trans h.symm))⟩
    obtain ⟨x,hx⟩ := other
    exact ⟨x,hx,joined eq _ pair (fun y hy e => (ex ⟨y,hy,e⟩).elim)⟩
  exact (splitCherry P v eq).imp_right Or.inl

theorem rooted {T : Profile X I} {a b : X} {arm : X → I → G} {c : X → C} {top : I → G}
    (P : Planted T a b arm top) (v : Valid T c) :
    Alone c a ∨ Alone c b ∨ Refines c (keep a b arm top) := by
  by_cases eq : c a = c b
  · refine Or.inr (Or.inr (joined eq _ (sameCell P.toPathData v eq) ?_))
    intro x hx h
    funext i
    exact (P.above x hx i).mp ((v.2 a b x P.ne (Ne.symm hx.1) (Ne.symm hx.2)
      eq h.symm P.first i).mp (P.sister x hx))
  exact (splitCherry P.toPathData v eq).imp_right Or.inl

end JointArms
