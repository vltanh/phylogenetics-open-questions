module

public import OrderedDisplays.Matching

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network

variable {X : Type} {G F : Graph X} {u v w : Node X} {a b : Arc X}
  {p q r s : Route X} {i j k : Key X} {d l : ℝ} {z : Option (Node X)}

/-- A collision of two prefixes with no earlier incompatible equal endpoint. -/
def First (G : Graph X) (p q : Route X) : Prop :=
  ∀ x r s, Path G (some x) r → Path G (some x) s →
    r <:+ p → s <:+ q → r ≠ s → r = p ∧ s = q

lemma first_meeting (hp : Path G (some v) p) (hq : Path G (some v) q) (hn : p ≠ q) :
    ∃ x r s, Path G (some x) r ∧ Path G (some x) s ∧
      r <:+ p ∧ s <:+ q ∧ r ≠ s ∧ First G r s := by
  classical
  let f (n : ℕ) := ∃ x r s, Path G (some x) r ∧ Path G (some x) s ∧
    r <:+ p ∧ s <:+ q ∧ r ≠ s ∧ r.length+s.length = n
  have ex : ∃ n, f n := ⟨_,v,p,q,hp,hq,self_suffix _,self_suffix _,hn,rfl⟩
  obtain ⟨x,r,s,hr,hs,hrp,hsq,hne,he⟩ := Nat.find_spec ex
  refine ⟨x,r,s,hr,hs,hrp,hsq,hne,?_⟩
  intro y a b ha hb har hbs hab
  have hmin : Nat.find ex ≤ a.length + b.length :=
    Nat.find_min' ex ⟨y,a,b,ha,hb,har.trans hrp,hbs.trans hsq,hab,rfl⟩
  have h₁ := har.length_le
  have h₂ := hbs.length_le
  exact ⟨har.eq_of_length (by omega),hbs.eq_of_length (by omega)⟩

lemma first_transfer {x y : Node X} (S : Skeleton G) (T : Skeleton F) (C : Coincide G F)
    (hp : Path G (some v) p) (hq : Path G (some v) q) (hn : p ≠ q)
    (hfirst : First G p q) (hr : Path F (some x) r) (hs : Path F (some y) s)
    (mp : Match G F p r) (mq : Match G F q s) : x = y := by
  obtain ⟨t,u,w,hu,hw,hur,hws,hne⟩ := conflict_prefix hr hs
    (transfer_conflict S T C hp hq hn hr hs mp mq)
  obtain ⟨a,i,ha,hap,ma⟩ := mp.symm.lower T S C.symm hu hur
  obtain ⟨b,j,hb,hbq,mb⟩ := mq.symm.lower T S C.symm hw hws
  obtain ⟨_,l,m,hl,hm,hla,hmb,hlm⟩ := conflict_prefix ha hb
    (transfer_conflict T S C.symm hu hw hne ha hb ma mb)
  have ⟨elp,emq⟩ := hfirst _ _ _ hl hm (hla.trans hap) (hmb.trans hbq) hlm
  have eap := hap.eq_of_length (Nat.le_antisymm hap.length_le (by rw [← elp]; exact hla.length_le))
  have ebq := hbq.eq_of_length (Nat.le_antisymm hbq.length_le (by rw [← emq]; exact hmb.length_le))
  subst a b
  have eur := ma.symm.unique S T C hp mp
  have ews := mb.symm.unique S T C hq mq
  subst u w
  exact Option.some.inj ((hr.end_unique hu).trans (hw.end_unique hs))

lemma common_shorter (S : Skeleton G) (hp : Path G (some v) p) (hq : Path G (some v) q)
    (hn : p ≠ q) (hr : r <:+ p) (hs : r <:+ q) :
    r.length < p.length ∧ r.length < q.length := by
  have hc := hp.conflict hq hn
  have h₁ : r ≠ p := by
    intro he
    subst r
    exact hc (fun _ _ _ ha hb => hq.compatible S _ _ _ (hs.subset ha) hb)
  have h₂ : r ≠ q := by
    intro he
    subst r
    exact hc (fun _ _ _ ha hb => hp.compatible S _ _ _ ha (hr.subset hb))
  exact ⟨lt_of_le_of_ne hr.length_le (fun e => h₁ (hr.eq_of_length e)),
    lt_of_le_of_ne hs.length_le (fun e => h₂ (hs.eq_of_length e))⟩

lemma ahead_of_common {y : Option (Node X)} {t : Route X} (S : Skeleton G)
    (hp : Path G (some v) p) (hq : Path G (some v) q) (hn : p ≠ q)
    (ht : Path G y t) (hs : Path G y s) (hpt : p <:+ t) (hqs : q <:+ s)
    (hrt : r <:+ t) (hrs : r <:+ s) : r.length < q.length := by
  have hc := hp.conflict hq hn
  have hrp : r <:+ p := by
    rcases List.suffix_or_suffix_of_suffix hrt hpt with e|e
    · exact e
    · exact (hc (fun _ _ _ ha hb => hs.compatible S _ _ _
        ((e.trans hrs).subset ha) (hqs.subset hb))).elim
  have hrq : r <:+ q := by
    rcases List.suffix_or_suffix_of_suffix hrs hqs with e|e
    · exact e
    · exact (hc (fun _ _ _ ha hb => ht.compatible S _ _ _
        (hpt.subset ha) ((e.trans hrt).subset hb))).elim
  exact (common_shorter S hp hq hn hrp hrq).2

end Network

end OrderedDisplays
