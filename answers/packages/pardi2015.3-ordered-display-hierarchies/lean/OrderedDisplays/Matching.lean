module

public import OrderedDisplays.Skeleton

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network

variable {X : Type} {G F : Graph X} {u v w : Node X} {a b : Arc X}
  {p q r s : Route X} {i j k : Key X} {d l : ℝ} {z : Option (Node X)}

/-- A pair of marked route prefixes at the same position of a common key. -/
def Match (G F : Graph X) (p q : Route X) : Prop :=
  ∃ i s t, Realizes G i s ∧ Realizes F i t ∧ p <:+ s ∧ q <:+ t ∧ length p = length q

namespace Match

lemma symm (m : Match G F p q) : Match F G q p := by
  obtain ⟨i,s,t,hi,hi',hp,hq,he⟩ := m
  exact ⟨i,t,s,hi',hi,hq,hp,he.symm⟩

lemma len (m : Match G F p q) : length p = length q := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := m
  exact h

lemma height_eq (m : Match G F p q) (S : Skeleton G) (T : Skeleton F) (C : Coincide G F)
    (hp : Path G (some v) p) (hq : Path F (some w) q) : height v = height w := by
  obtain ⟨i,r,s,hi,hi',hr,hs,he⟩ := m
  exact le_antisymm (transfer_height S T C hi hi' hp hq hr hs he.symm)
    (transfer_height T S C.symm hi' hi hq hp hs hr he)

lemma reached (m : Match G F p q) (S : Skeleton G) (T : Skeleton F) (C : Coincide G F)
    (hp : Path G (some v) p) (hi : Realizes G i r) (hi' : Realizes F i s)
    (hr : p <:+ r) : q <:+ s := by
  obtain ⟨j,a,b,hj,hj',ha,hb,he⟩ := m
  have lk := C.linked (common_linked S hj hi hp ha hr le_rfl)
  obtain ⟨t,ht,ht',hl⟩ := linked_common T lk hj' hi'
  exact (hj'.1.nested T hb ht (he.ge.trans hl)).trans ht'

lemma unique (m : Match G F p q) (S : Skeleton G) (T : Skeleton F) (C : Coincide G F)
    (hp : Path G (some v) p) (m' : Match G F p s) : q = s := by
  obtain ⟨i,a,b,hi,hi',ha,hb,he⟩ := m'
  exact hi'.1.same_length T (m.reached S T C hp hi hi' ha) hb (m.len.symm.trans he)

lemma lower (m : Match G F p q) (S : Skeleton G) (T : Skeleton F) (C : Coincide G F)
    (hr : Path G (some v) r) (h : r <:+ p) :
    ∃ s w, Path F (some w) s ∧ s <:+ q ∧ Match G F r s := by
  obtain ⟨i,a,b,hi,hi',ha,hb,he⟩ := m
  obtain ⟨s,hs,hl⟩ := transfer_length S T C hi hi' hr (h.trans ha)
  obtain ⟨w,hw⟩ := nonroot_of_lower hi'.1 hs (by rw [hl]; exact hr.positive S)
  obtain ⟨_,hp⟩ := hi.1.suffix ha
  have le := hp.dist S h
  exact ⟨s,w,hw,hi'.1.nested T hs hb (by rw [hl,← he]; exact le),
    i,a,b,hi,hi',h.trans ha,hs,hl.symm⟩

lemma need (S : Skeleton G) (T : Skeleton F) (C : Coincide G F)
    (hp : Path G (some v) p) : ∃ q w, Path F (some w) q ∧ Match G F p q := by
  obtain ⟨i,a,hi,ha,_⟩ := extend_longest S hp
  obtain ⟨b,hi'⟩ := C.route S hi
  obtain ⟨q,hq,he⟩ := transfer_length S T C hi hi' hp ha
  obtain ⟨w,hw⟩ := nonroot_of_lower hi'.1 hq (by rw [he]; exact hp.positive S)
  exact ⟨q,w,hw,i,a,b,hi,hi',ha,hq,he.symm⟩

end Match

lemma Path.conflict (hp : Path G (some v) p) (hq : Path G (some v) q)
    (hn : p ≠ q) : ¬ Compatible p q := by
  intro hc
  apply hn
  suffices hh : ∀ {z p q}, Path G z p → Path G z q → Compatible p q → p = q from hh hp hq hc
  intro z p q h
  induction h generalizing q with
  | root => intro h _; cases h; rfl
  | go _ _ ih =>
    intro h hc
    cases h with
    | go _ hq =>
      have he := hc _ _ _ List.mem_cons_self List.mem_cons_self
      subst_vars
      rw [ih hq (fun _ _ _ ha hb => hc _ _ _ (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))]

lemma conflict_prefix {y : Option (Node X)} (hp : Path G z p) (hq : Path G y q)
    (hc : ¬ Compatible p q) :
    ∃ x r s, Path G (some x) r ∧ Path G (some x) s ∧ r <:+ p ∧ s <:+ q ∧ r ≠ s := by
  unfold Compatible at hc
  push Not at hc
  obtain ⟨x,a,b,ha,hb,hne⟩ := hc
  obtain ⟨l,r,rfl⟩ := List.append_of_mem ha
  obtain ⟨l',s,rfl⟩ := List.append_of_mem hb
  have hr := List.suffix_append l ((x,a)::r)
  have hs := List.suffix_append l' ((x,b)::s)
  obtain ⟨_,ht⟩ := hp.suffix hr
  obtain ⟨_,hu⟩ := hq.suffix hs
  exact ⟨x,_,_,.go ht.entry.2.1 ht.entry.2.2,.go hu.entry.2.1 hu.entry.2.2,
    hr,hs,fun he => by cases he; exact hne rfl⟩

lemma tied_clear (S : Skeleton G) (hp : Path G (some u) p) (he : height u = height v) :
    Clear S u v p :=
  fun _ _ hv => (hp.levels S hv).imp_right fun hl => ((S.tied _ _ he).symm.le.trans hl.le)

lemma transfer_conflict {x y : Node X} (S : Skeleton G) (T : Skeleton F) (C : Coincide G F)
    (hp : Path G (some u) p) (hq : Path G (some u) q) (hn : p ≠ q)
    (hr : Path F (some x) r) (hs : Path F (some y) s)
    (mp : Match G F p r) (mq : Match G F q s) : ¬ Compatible r s := by
  intro hc
  have he := (mp.height_eq S T C hp hr).symm.trans (mq.height_eq S T C hq hs)
  obtain ⟨i,j,a,b,hi,hj,ha,hb,hab⟩ := complete_of_clear T hr hs hc
    (tied_clear T hr he) (tied_clear T hs he.symm)
  have common : Common a b 0 := ⟨[],bottom_suffix _,bottom_suffix _,le_rfl⟩
  obtain ⟨a',b',hi',hj',_,hab'⟩ := (C 0 i j).mpr ⟨a,b,hi,hj,common,hab⟩
  have ha' := mp.symm.reached T S C.symm hr hi hi' ha
  have hb' := mq.symm.reached T S C.symm hs hj hj' hb
  exact hp.conflict hq hn (fun _ _ _ h k => hab' _ _ _ (ha'.subset h) (hb'.subset k))

end Network

end OrderedDisplays
