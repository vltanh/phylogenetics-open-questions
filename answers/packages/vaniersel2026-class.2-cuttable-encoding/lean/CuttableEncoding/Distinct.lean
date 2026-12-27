module

public import CuttableEncoding.Trivalent

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Switch

open Vertex

variable {h s : ℕ} {F : Frame h s} {f : Vertex h s ≃ Vertex h s}

structure Preserves (F : Frame h s) (f : Vertex h s ≃ Vertex h s) : Prop where
  link : ∀ a b, (grove F false).Adj a b ↔ (grove F true).Adj (f a) (f b)
  taxon : ∀ a, f (labels h s a) = labels h s a

variable (hf : Preserves F f)

include hf in
lemma fix_leaf (t : Address h) (i : Fin (s+2)) : f (leaf t i) = leaf t i :=
  hf.taxon (t,i)

include hf in
lemma fix_port (t : Address h) (i : Fin (s+2)) : f (port t i) = port t i := by
  have e := (hf.link (leaf t i) (port t i)).mp rfl
  rw [fix_leaf hf] at e
  exact e

include hf in
lemma fix_ends (r : Bool) (t : Address h) : f (parent F r t) = parent F r t := by
  let i := endAt s r
  have ht : (grove F false).Adj (port t i) (parent F r t) :=
    (grove F false).symmetric (parent_child F false r t)
  have e := (hf.link _ _).mp ht
  rw [fix_port hf,port_adj] at e
  rcases e with e|e|e
  · have he := f.injective (e.trans (fix_leaf hf _ _).symm)
    simp [parent] at he
  · cases r
    · simpa [prev,i,endAt] using e
    have he : f (parent F true t) = port t ⟨s,by omega⟩ := by simpa [prev,i,endAt] using e
    have eq := f.injective (he.trans (fix_port hf _ _).symm)
    simp [parent] at eq
  cases r
  · have he : f (parent F false t) = port t ⟨1,by omega⟩ := by simpa [next,i,endAt] using e
    have eq := f.injective (he.trans (fix_port hf _ _).symm)
    simp [parent] at eq
  simpa [next,i,endAt] using e

include hf in
lemma fix_deeper (r : Bool) (a : Hub) (w : Node h) (b : Bool)
    (ih : ∀ v : Node h, w.val.length < v.val.length →
      f (node r a v) = node r a v ∧ f (over false r a v) = over true r a v) :
    f (child F r a w b) = child F r a w b ∧ f (node r a w) = node r a w := by
  unfold child feed
  split
  · rename_i g
    obtain ⟨e,he⟩ := ih ⟨b::w.val,g⟩ (by simp)
    exact ⟨e,by simpa [over] using he⟩
  · rename_i g
    let t : Address h := (a,⟨b :: w.val,by
      rw [List.length_cons] at g ⊢
      have := w.property
      omega⟩)
    have he : parent F r ((channel F r).symm t) = node r a w := by
      simp [parent,t,List.Vector.toList]
    exact ⟨fix_port hf _ _,by rw [←he,fix_ends hf]⟩

include hf in
lemma fix_fork (r : Bool) (a : Hub) (w : Node h) :
    f (node r a w) = node r a w ∧ f (over false r a w) = over true r a w := by
  induction w using WellFounded.induction
    (measure (fun v : Node h => h+3 - v.val.length)).wf with
  | h w ih =>
    have step (b : Bool) := fix_deeper hf r a w b (fun v hv => ih v (by
      change h+3-v.val.length < h+3-w.val.length
      have := w.property
      omega))
    have keep := (step false).2
    refine ⟨keep,?_⟩
    have e := (hf.link (node r a w) (over false r a w)).mp (Or.inl rfl)
    rw [keep] at e
    have ne (b : Bool) : f (over false r a w) ≠ child F r a w b :=
      fun he => over_child_ne F false r a w b (f.injective (he.trans (step b).1.symm))
    exact e.resolve_right (fun g => g.elim (ne false) (ne true))

lemma distinct (F : Frame h s) :
    ¬SameCore (grove F false).Adj (grove F true).Adj (labels h s) (labels h s) := by
  rintro ⟨f,hf,hl⟩
  have fixed := fix_fork (show Preserves F f from ⟨hf,hl⟩)
  have ha : f (peak false) = peak false := (fixed false (false,false) (emptyNode _)).2
  have hb : f (peak false) = peak true := (fixed false (false,true) (emptyNode _)).2
  have := ha.symm.trans hb
  cases this

end Switch

end CuttableEncodingProof
