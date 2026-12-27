module

public import SplitRecall.Defs

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Relation
open Vertex

variable {r p h : ℕ} {u v w a b c : Vertex r p h} {bits : Fin r → Bool}


def height : Vertex r p h → ℕ
  | .spine i => i.val
  | .tip _ => p+2*r+2
  | .marker _ j => p+2*r+2+j.1.val

def position : Vertex r p h → ℕ
  | .spine i => i.val
  | .tip j => attachment (r := r) j
  | .marker s _ => slotIndex (p := p) s

abbrev Path (x y : Vertex r p h) := ReflTransGen parentChild x y

theorem height_strict (e : parentChild u v) : height u < height v := by
  cases u <;> cases v <;> simp [parentChild,height] at * <;> omega

theorem Root_ne (e : parentChild u v) : v ≠ root := by
  rintro rfl
  have z := height_strict e
  simp [height,root] at z

theorem parent_exists (v : Vertex r p h) (k : v ≠ root) : ∃ u, parentChild u v := by
  cases v with
  | spine i =>
    have z : i.val ≠ 0 := fun e => k (congrArg Vertex.spine (Fin.ext e))
    exact ⟨.spine ⟨i.val-1,by omega⟩,by simp [parentChild]; omega⟩
  | tip i => exact ⟨.spine (anchor r i),rfl⟩
  | marker s a =>
    by_cases e : a.1.val = 0
    · have k : slotIndex (p := p) s < p+2*r+2 := by
        unfold slotIndex; split <;> omega
      exact ⟨.spine ⟨_,k⟩,rfl,e⟩
    let z : Fin (h+1) := ⟨a.1.val-1,by omega⟩
    have g : z.val+1 = a.1.val := by unfold z; simp; omega
    have m : a.2.val / 2 < 2^z.val := by
      have k := a.2.isLt
      have z' : 2^a.1.val = 2^z.val * 2 := by rw [← g,pow_succ]
      omega
    exact ⟨.marker s ⟨z,⟨_,m⟩⟩,rfl,g,rfl⟩

theorem parent_unique (e : parentChild u w) (f : parentChild v w) : u = v := by
  cases w <;> cases u <;> cases v <;> simp [parentChild] at * <;> try omega
  case marker.spine.marker => simp [e.2] at f
  case marker.marker.spine => simp [f.2] at e
  case marker.marker.marker s a i b j c =>
    refine ⟨e.1.trans f.1.symm,?_⟩
    cases b with
    | mk k x =>
      cases c with
      | mk l y =>
        have eq : k=l := by simp at e f; omega
        subst l
        simp at e f
        exact congrArg (Sigma.mk k) (Fin.ext (e.2.2.trans f.2.2.symm))

theorem from_root (v : Vertex r p h) : Path root v := by
  induction eq : height v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases e : v = root
    · subst v; exact .refl
    obtain ⟨u,edge⟩ := parent_exists v e
    exact (ih _ ((height_strict edge).trans_eq eq) u rfl).tail edge

theorem path_height (h : Path u v) : height u ≤ height v := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (height_strict e).le

theorem comparable (p : Path a w) (q : Path b w) : Path a b ∨ Path b a := by
  induction p with
  | refl => exact .inr q
  | @tail x y s e ih =>
    rcases q.cases_tail with rfl|⟨z,t,f⟩
    · exact .inl (s.tail e)
    exact ih (parent_unique f e ▸ t)

private theorem child_below (e : parentChild u a) (f : parentChild u b)
    (p : Path a b) : a = b := by
  rcases p.cases_tail with rfl|⟨w,k,g⟩
  · rfl
  have q : Path a u := parent_unique g f ▸ k
  exact False.elim ((height_strict e).not_ge (path_height q))

theorem siblings (e : parentChild u a) (f : parentChild u b)
    (k : a ≠ b) (p : Path a w) (q : Path b w) : False := by
  rcases comparable p q with x|x
  · exact k (child_below e f x)
  exact k (child_below f e x).symm

theorem named_injective (bits : Fin r → Bool) :
    Function.Injective (namedVertex (p := p) (h := h) bits) := by
  rintro (x|⟨⟨s,i⟩,b⟩) (y|⟨⟨t,j⟩,c⟩) e <;> simp [namedVertex] at *
  · exact e
  obtain ⟨⟨k,rfl⟩,rfl⟩ := e
  cases s <;> cases t <;> cases g : bits i <;> simp [g] at *

theorem named_terminal (bits : Fin r → Bool) (x : Leaf r p h) (v : Vertex r p h) :
    ¬ parentChild (namedVertex bits x) v := by
  rcases x with _|⟨⟨s,i⟩,b⟩ <;> cases v <;> simp [namedVertex,parentChild]; omega

theorem named_ne_root (bits : Fin r → Bool) (x : Leaf r p h) :
    namedVertex bits x ≠ root := by
  rcases x with _|⟨⟨s,i⟩,b⟩ <;> simp [namedVertex,root]

theorem branch (bits : Fin r → Bool) (v : Vertex r p h)
    (k : ∀ x, namedVertex bits x ≠ v) : ∃ a b, parentChild v a ∧ parentChild v b ∧ a ≠ b := by
  cases v with
  | tip i => exact False.elim (k (.inl i) rfl)
  | marker s a =>
    rcases s with ⟨t,j⟩
    rcases a with ⟨⟨z,hz⟩,d⟩
    by_cases eq : z=h
    · subst z
      apply False.elim (k (.inr ((t != bits j,j),d)) _)
      cases t <;> cases g : bits j <;> simp [namedVertex,g]
    have m : d.val < 2^z := d.isLt
    let w : Fin (h+1) := ⟨z+1,by omega⟩
    have b : 2*d.val + 1 < 2^w.val := by change _ < 2^(z+1); rw [pow_succ]; omega
    refine ⟨.marker (t,j) ⟨w,⟨2*d.val,by omega⟩⟩,.marker (t,j) ⟨w,⟨_,b⟩⟩,?_,?_,?_⟩
    · simp [parentChild,w]
    · simp [parentChild,w]; omega
    simp [Fin.ext_iff]
  | spine i =>
    by_cases last : i.val=p+2*r+1
    · exact ⟨.tip ⟨p+2,by omega⟩,.tip ⟨p+3,by omega⟩,by simp [parentChild,attachment,last],
        by simp [parentChild,attachment,last],by simp [Fin.ext_iff]⟩
    let a : Vertex r p h := .spine ⟨i.val+1,by omega⟩
    have e : parentChild (.spine i) a := rfl
    have slotChild (s : Slot r) (eq : slotIndex (p := p) s = i.val) :
        ∃ b, parentChild (.spine i) b ∧ a ≠ b :=
      ⟨.marker s ⟨0,⟨0,by simp⟩⟩,⟨eq.symm,rfl⟩,by simp [a]⟩
    obtain ⟨b,g⟩ : ∃ b, parentChild (.spine i) b ∧ a ≠ b := by
      by_cases z : i.val=0
      · exact ⟨.tip 0,by simp [parentChild,attachment,z],by simp [a]⟩
      by_cases l : i.val ≤ r
      · exact slotChild (false,⟨i.val-1,by omega⟩) (by simp [slotIndex]; omega)
      by_cases c : i.val ≤ r+p
      · refine ⟨.tip ⟨i.val-r+1,by omega⟩,?_,by simp [a]⟩
        simp only [parentChild,attachment]; split_ifs <;> omega
      exact slotChild (true,⟨i.val-r-p-1,by omega⟩) (by simp [slotIndex]; omega)
    exact ⟨a,b,e,g⟩

end SplitRecall
