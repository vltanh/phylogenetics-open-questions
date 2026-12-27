module

public import OrderedDisplays.Connectivity
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network

variable {X : Type} {G F : Graph X} {u v w : Node X} {a b : Arc X}
  {p q r s : Route X} {i j k : Key X} {d l : ℝ} {z : Option (Node X)}

lemma Coincide.symm (C : Coincide G F) : Coincide F G := fun d i j => (C d i j).symm

lemma Coincide.linked (C : Coincide G F) (h : Linked G d i j) : Linked F d i j := by
  induction h with
  | single h => exact .single ((C _ _ _).mp h)
  | tail _ h ih => exact .tail ih ((C _ _ _).mp h)

lemma Coincide.route (C : Coincide G F) (S : Skeleton G) (hi : Realizes G i p) :
    ∃ q, Realizes F i q := by
  have e := (C (length p) i i).mp ⟨p,p,hi,hi,⟨p,self_suffix _,self_suffix _,le_rfl⟩,
    hi.1.compatible S⟩
  obtain ⟨q,_,h,_⟩ := e
  exact ⟨q,h⟩

lemma deepest (S : Skeleton G) (hi : Realizes G i p) (hr : Path G (some v) r)
    (hp : r <:+ p) :
    ∃ j q, Realizes G j q ∧ r <:+ q ∧ ∀ u : Route X, u <:+ p → u <:+ q → u <:+ r := by
  rcases suffix_split hp with he|⟨⟨x,a,d⟩,hx⟩
  · subst r
    exact ⟨i,p,hi,self_suffix _,fun _ h _ => h⟩
  obtain ⟨_,ht⟩ := hi.1.suffix hx
  have ha : a = some v := ht.entry.2.2.end_unique hr
  subst a
  obtain ⟨t,rfl⟩ := S.leaf ht.entry.2.1
  obtain ⟨y,l,hy,he⟩ := S.branch hr x
  obtain ⟨j,q,hj,hq,_⟩ := extend_longest S (.go he hr)
  refine ⟨j,q,hj,(List.suffix_cons _ _).trans hq,?_⟩
  intro s sp sq
  by_contra hs
  have aux {b : Step X} {u : Route X} (ht : s <:+ u) (hb : b::r <:+ u) :
      b::r <:+ s := by
    rcases List.suffix_or_suffix_of_suffix ht hb with hu|hu
    · exact (List.suffix_cons_iff.mp hu).elim (fun e => e ▸ self_suffix _) (fun h => (hs h).elim)
    · exact hu
  have h₁ := aux sp hx
  have h₂ := aux sq hq
  rcases List.suffix_or_suffix_of_suffix h₁ h₂ with e|e
  · have hh := e.eq_of_length rfl
    cases hh
    exact hy rfl
  · have hh := e.eq_of_length rfl
    cases hh
    exact hy rfl

lemma nonroot_of_lower (h : Path G z p) (hq : q <:+ p) (hd : 0 < length q) :
    ∃ x, Path G (some x) q := by
  obtain ⟨_|x,hx⟩ := h.suffix hq
  · cases hx
    exact (lt_irrefl _ hd).elim
  · exact ⟨x,hx⟩

lemma transfer_length (S : Skeleton G) (T : Skeleton F) (C : Coincide G F)
    (hi : Realizes G i p) (hi' : Realizes F i q) (hr : Path G (some v) r)
    (hp : r <:+ p) :
    ∃ s, s <:+ q ∧ length s = length r := by
  obtain ⟨j,p',hj,hp',hmax⟩ := deepest S hi hr hp
  obtain ⟨q',hj'⟩ := C.route S hj
  have lk := C.linked (common_linked S hi hj hr hp hp' le_rfl)
  obtain ⟨s,hs,hs',hd⟩ := linked_common T lk hi' hj'
  have hpos := hr.positive S
  obtain ⟨x,hx⟩ := nonroot_of_lower hi'.1 hs (hpos.trans_le hd)
  have back := C.symm.linked (common_linked T hi' hj' hx hs hs' le_rfl)
  obtain ⟨u,hu,hu',hl⟩ := linked_common S back hi hj
  exact ⟨s,hs,le_antisymm (hl.trans (hr.dist S (hmax u hu hu'))) hd⟩

lemma remaining (S : Skeleton G) (hi : Realizes G i p) (hr : Path G (some v) r)
    (hp : r <:+ p) : i.2 ≤ length r + height v := by
  have aux : ∀ {p : Route X} {u : Node X}, Path G (some u) p →
      r <:+ p → length p + height u ≤ length r + height v := by
    intro q x h hr'
    induction q generalizing x with
    | nil => cases h
    | cons c q ih =>
      rcases c with ⟨y,a,d⟩
      obtain ⟨hxy,hy,ha⟩ := h.entry
      cases hxy
      rcases List.suffix_cons_iff.mp hr' with e|hq
      · subst r
        have eq := Option.some.inj (hr.end_unique h)
        rw [eq]
      cases a with
      | none =>
        cases ha
        have hn := hq.eq_of_length (Nat.eq_zero_of_le_zero hq.length_le)
        subst r; cases hr
      | some u =>
        have he := ih ha hq
        rw [length_cons]
        change d + length q + height x ≤ _
        linarith [S.bound hy]
  simpa [height,hi.2] using aux hi.1 hp

lemma transfer_height (S : Skeleton G) (T : Skeleton F) (C : Coincide G F)
    (hi : Realizes G i p) (hi' : Realizes F i q)
    (hr : Path G (some v) r) (hs : Path F (some w) s)
    (hp : r <:+ p) (hq : s <:+ q) (he : length s = length r) :
    height v ≤ height w := by
  obtain ⟨j,p',hj,hp',hu⟩ := extend_longest S hr
  obtain ⟨q',hj'⟩ := C.route S hj
  have lk := C.linked (common_linked S hi hj hr hp hp' le_rfl)
  obtain ⟨a,ha,ha',hl⟩ := linked_common T lk hi' hj'
  have hs' := (hi'.1.nested T hq ha (he.le.trans hl)).trans ha'
  have hb := remaining T hj' hs hs'
  rw [hu,he] at hb
  exact le_of_add_le_add_left hb


end Network

end OrderedDisplays
