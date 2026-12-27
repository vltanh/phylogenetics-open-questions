module

public import TreeThresholds.Fork

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

namespace Obstruction
open Fork

variable (e m : ℕ)

abbrev Vertex := Fin (e+7+m)

def name (x : X e) : Vertex e m := ⟨x.val,by omega⟩
def root : Vertex e m := ⟨e+6+m,by omega⟩
def left : Vertex e m := ⟨e+4,by omega⟩
def right : Vertex e m := ⟨e+5,by omega⟩

variable {e m} {u v w : Vertex e m}

def arc (u v : Vertex e m) : Prop :=
  (u.val = e+6+m ∧ v.val < u.val) ∨
  (u.val = e+4 ∧ v.val ≤ 1) ∨
  (u.val = e+5 ∧ 1 ≤ v.val ∧ v.val ≤ 2) ∨
  (e+6 ≤ u.val ∧ (v.val = 0 ∨ v.val = 3))

lemma down (h : arc u v) : v.val < u.val := by
  unfold arc at h
  omega

lemma arc_trans (h : arc u v) (k : arc v w) : arc u w := by
  have hi := down h
  have hj := down k
  refine .inl ⟨?_,hj.trans hi⟩
  unfold arc at h k
  omega

lemma split (h : e+4 ≤ u.val) : ∃ v w, arc u v ∧ arc u w ∧ v ≠ w := by
  rcases lt_or_ge u.val (e+5) with h'|h'
  · refine ⟨name e m (a e),name e m (b e),?_⟩
    simp only [name,a,b,ne_eq,Fin.mk.injEq,arc]
    omega
  rcases lt_or_ge u.val (e+6) with h''|h''
  · refine ⟨name e m (b e),name e m (c e),?_⟩
    simp only [name,b,c,ne_eq,Fin.mk.injEq,arc]
    omega
  exact ⟨name e m (a e),name e m ⟨3,by omega⟩,
    .inr (.inr (.inr ⟨h'',.inl rfl⟩)),.inr (.inr (.inr ⟨h'',.inr rfl⟩)),by simp [name,a]⟩

def graph (e m : ℕ) : Diagram (X e) (Vertex e m) where
  edge := arc
  rank u := u.val
  lower := down
  leaf := name e m
  labels _ _ h := Fin.ext (congrArg (fun v : Vertex e m => v.val) h)
  sinks u := by
    constructor
    · intro h
      have hi : u.val < e+4 := by
        by_contra! hi
        obtain ⟨v,w,g,_⟩ := split hi
        exact h ⟨v,g⟩
      exact ⟨⟨u.val,hi⟩,rfl⟩
    rintro ⟨x,rfl⟩ ⟨w,k⟩
    simp only [arc,name] at k
    omega

lemma full (e m : ℕ) : (graph e m).NoUnary := by
  intro u v h
  change arc u v at h
  have hi : e+4 ≤ u.val := by unfold arc at h;omega
  obtain ⟨x,y,hx,hy,ne⟩ := split hi
  by_cases k : y = v
  · exact ⟨x,hx,k ▸ ne⟩
  exact ⟨y,hy,k⟩

lemma top (e m : ℕ) (v : Vertex e m) : (graph e m).Reach (root e m) v := by
  by_cases h : v.val = e+6+m
  · exact (show root e m = v from Fin.ext h.symm) ▸ .refl
  exact .single (show arc (root e m) v from .inl ⟨rfl,by simp only [root];omega⟩)

lemma reach_iff : (graph e m).Reach u v ↔ u = v ∨ arc u v := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | tail _ k ih =>
      rcases ih with rfl|g
      · exact .inr k
      exact .inr (arc_trans g k)
  rintro (rfl|h)
  · exact .refl
  exact .single h

end Obstruction

end TreeThresholdsDraft.Proof
