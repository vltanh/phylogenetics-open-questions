module

public import ReticulateTargets.Trim

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M : Network} {u v w x y z : ℕ} {p : Pair} {e : Arc}

structure PickAt (N : Network) (p : Pair) (e : Arc) : Prop where
  ne : p.1 ≠ p.2
  first : p.1 ∈ N.leaves
  second : p.2 ∈ N.leaves
  bases : ∃ u v, N.parents p.1 = {u} ∧ N.parents p.2 = {v} ∧
    ((u = v ∧ e = (u,p.1)) ∨ (u ≠ v ∧ N.inDegree u = 2 ∧ N.E v u ∧ e = (v,u)))

lemma PickAt.raw (h : N.PickAt p e) : N.pick p = suppress N.nodes.card (N.trim e) := by
  obtain ⟨ne,hx,hy,u,v,hu,hv,b⟩ := h
  rcases p with ⟨x,y⟩
  dsimp only at *
  rw [pick,ite_eq_right (by simp [ne,hx,hy]),toList_eq_singleton_iff.mpr hu,
      toList_eq_singleton_iff.mpr hv]
  rcases b with ⟨rfl,rfl⟩|⟨hne,hi,he,rfl⟩
  · simp [trim]
  change (v,u) ∈ N.arcs at he
  simp [trim,hne,hi,he]

lemma pick_cases (N : Network) (p : Pair) : N.pick p = N ∨ ∃ e, N.PickAt p e := by
  rcases p with ⟨x,y⟩
  rw [pick]
  split
  · exact .inl rfl
  rename_i h
  push Not at h
  split
  · rename_i u v hu hv
    have hx := toList_eq_singleton_iff.mp hu
    have hy := toList_eq_singleton_iff.mp hv
    split
    · rename_i eq
      exact .inr ⟨_,h.1,h.2.1,h.2.2,u,v,hx,hy,.inl ⟨eq,rfl⟩⟩
    rename_i ne
    split
    · rename_i e
      exact .inr ⟨_,h.1,h.2.1,h.2.2,u,v,hx,hy,.inr ⟨ne,e.1,e.2,rfl⟩⟩
    exact .inl rfl
  exact .inl rfl

lemma PickAt.edge (h : N.PickAt p e) : N.E e.1 e.2 := by
  obtain ⟨u,v,hu,hv,⟨_,rfl⟩|⟨_,_,he,rfl⟩⟩ := h.bases
  · exact (parents_unique.mp hu _).mpr rfl
  exact he

lemma PickAt.legal (h : N.PickAt p e) (b : N.Binary) :
    N.outDegree e.1 = 2 ∧ (e.2 ∈ N.leaves ∧ e.2 = p.1 ∨ N.inDegree e.2 = 2) := by
  obtain ⟨u,v,hu,hv,alt⟩ := h.bases
  have hx := (parents_unique.mp hu _).mpr rfl
  have hy := (parents_unique.mp hv _).mpr rfl
  have pair (w) (hw : N.E v w) (ne : w ≠ p.2) : N.outDegree v = 2 := by
    have t : ({w,p.2} : Finset ℕ) ⊆ N.children v := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl <;> simp [*]
    have hl : 2 ≤ N.outDegree v := by simpa [ne,outDegree] using card_le_card t
    exact hl.antisymm (b.loose.deg _ hy.left).1 |>.symm
  rcases alt with ⟨rfl,rfl⟩|⟨_,hi,he,rfl⟩
  · exact ⟨pair _ hx h.ne,.inl ⟨h.first,rfl⟩⟩
  have ne : u ≠ p.2 := by
    intro hu'
    have hz := (mem_leaf.mp h.second).2
    have := out_pos hx
    rw [hu'] at this
    omega
  exact ⟨pair _ he ne,.inr hi⟩

lemma PickAt.loose (h : N.PickAt p e) (b : N.Binary) : (N.trim e).Loose := by
  obtain ⟨ho,hi⟩ := h.legal b
  exact (N.trim_below _).loose b (trim_rooted b h.edge (hi.imp And.left id))
    (trim_leaf_sub ho)

lemma PickAt.moves (h : N.PickAt p e) (b : N.Binary) :
    (N.trim e).Moves (N.pick p) ∧ (N.pick p).Stable := by
  rw [h.raw]
  exact normalize (h.loose b).toRooted (card_le_card (N.trim_below e).nodes)

lemma PickAt.binary (h : N.PickAt p e) (b : N.Binary) : (N.pick p).Binary :=
  ((h.moves b).1.loose (h.loose b)).binary (h.moves b).2

lemma Binary.pick (h : N.Binary) (p : Pair) : (N.pick p).Binary := by
  rcases N.pick_cases p with he|⟨_,hp⟩
  · rwa [he]
  exact hp.binary h

lemma Binary.pick_subset (h : N.Binary) (p : Pair) : (N.pick p).leaves ⊆ N.leaves := by
  rcases N.pick_cases p with he|⟨_,hp⟩
  · rw [he]
  rw [(hp.moves h).1.leaves]
  exact trim_leaf_sub (hp.legal h).1

lemma PickAt.keep (h : N.PickAt p e) (b : N.Binary) (l : x ∈ N.leaves) (hne : x ≠ p.1) :
    x ∈ (N.pick p).leaves := by
  rw [(h.moves b).1.leaves]
  refine trim_leaf_keep l ?_
  rintro rfl
  have hi := b.loose.leaf _ l
  rcases (h.legal b).2 with ⟨_,he⟩|he
  · exact hne he
  omega

lemma Binary.pick_keep (h : N.Binary) (l : x ∈ N.leaves) (hne : x ≠ p.1) :
    x ∈ (N.pick p).leaves := by
  rcases N.pick_cases p with he|⟨_,hp⟩
  · rwa [he]
  exact hp.keep h l hne

lemma suppress_card_le (k : ℕ) (N : Network) : (suppress k N).arcs.card ≤ N.arcs.card := by
  induction k generalizing N with
  | zero => exact le_rfl
  | succ k ih =>
    rw [suppress]
    split
    · exact (ih _).trans card_erase_le
    split
    · exact le_rfl
    rename_i x tail list
    have hm : x ∈ (N.nodes.filter fun v => N.inDegree v = 1 ∧ N.outDegree v = 1).toList := by
      rw [list]; simp
    obtain ⟨hi,ho⟩ := (mem_filter.mp (mem_toList.mp hm)).2
    obtain ⟨u,hu⟩ := in_one.mp hi
    obtain ⟨w,hw⟩ := out_one.mp ho
    have he : (u,x) ∈ N.arcs := (parents_unique.mp hu _).mpr rfl
    simp only [toList_eq_singleton_iff.mpr hu,toList_eq_singleton_iff.mpr hw, List.headD_cons]
    refine (ih _).trans ((card_insert_le _ _).trans ?_)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt card_erase_le (card_erase_lt_of_mem he))

lemma PickAt.lt (h : N.PickAt p e) : (N.pick p).arcs.card < N.arcs.card := by
  rw [h.raw]
  exact (suppress_card_le _ _).trans_lt (card_erase_lt_of_mem h.edge)

lemma PickAt.changes (h : N.PickAt p e) : N.pick p ≠ N := by
  intro he
  have hh := h.lt
  rw [he] at hh
  exact lt_irrefl _ hh

lemma pick_lt (h : N.pick p ≠ N) : (N.pick p).arcs.card < N.arcs.card := by
  obtain ⟨_,hp⟩ := (N.pick_cases p).resolve_left h
  exact hp.lt

end
end Network
end ReticulateTargets
