module

public import OrderedDisplays.Meetings
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network

variable {X : Type} {G F : Graph X} {u v w : Node X} {a b : Arc X}
  {p q r s : Route X} {i j k : Key X} {d l : ℝ} {z : Option (Node X)}

lemma length_append (p q : Route X) : length (p++q) = length p + length q := by
  induction p with
  | nil => simp [length]
  | cons c p ih => rw [List.cons_append,length_cons,ih,length_cons,add_assoc]

lemma splice {y : Option (Node X)} (h : Path G z (r++p))
    (hp : Path G y p) (hq : Path G y q) : Path G z (r++q) := by
  induction r generalizing z with
  | nil =>
    simp only [List.nil_append] at h ⊢
    rw [h.end_unique hp]
    exact hq
  | cons c r ih =>
    rcases c with ⟨v,a⟩
    obtain ⟨he,ha,ht⟩ := h.entry
    subst z
    exact .go ha (ih ht)

lemma splice_match {y : Option (Node X)} {m n : Route X}
    (mp : Match G F (m++p) (n++q))
    (hp : Path G z p) (hq : Path F y q) (hr : Path G z r) (hs : Path F y s)
    (he : length p = length q) (hr' : length r = length s) :
    Match G F (m++r) (n++s) := by
  obtain ⟨i,a,b,hi,hj,⟨u,rfl⟩,⟨v,rfl⟩,hm⟩ := mp
  have hi' := hi.1
  have hj' := hj.1
  rw [← List.append_assoc] at hi' hj'
  have ha := splice hi' hp hr
  have hb := splice hj' hq hs
  rw [List.append_assoc] at ha hb
  have hn := hi.2.trans hj.2.symm
  simp only [length_append] at hm hn
  exact ⟨(i.1,length (u++(m++r))),_,_,⟨ha,rfl⟩,
    ⟨hb,by simp only [length_append]; linarith⟩,
    List.suffix_append _ _,List.suffix_append _ _,by rw [length_append,length_append]; linarith⟩

lemma transfer_endpoint {x y : Node X} (S : Skeleton G) (T : Skeleton F) (C : Coincide G F)
    (hp : Path G (some v) p) (hq : Path G (some v) q)
    (hr : Path F (some x) r) (hs : Path F (some y) s)
    (mp : Match G F p r) (mq : Match G F q s) : x = y := by
  suffices key : ∀ n : ℕ, (∃ t, t <:+ p ∧ t <:+ q ∧ q.length ≤ t.length + n) → x = y by
    exact key q.length ⟨[],bottom_suffix _,bottom_suffix _,by simp⟩
  intro n
  induction n using Nat.strong_induction_on generalizing p r with
  | ind n ih =>
    rintro ⟨t,htp,htq,hl⟩
    by_cases hne : p = q
    · subst q
      have he := mp.unique S T C hp mq
      subst r
      exact Option.some.inj (hr.end_unique hs)
    obtain ⟨z,a,b,ha,hb,hap,hbq,hab,hf⟩ := first_meeting hp hq hne
    have lt := ahead_of_common S ha hb hab hp hq hap hbq htp htq
    obtain ⟨a',u',ha',har,ma⟩ := mp.lower S T C ha hap
    obtain ⟨b',w',hb',_,mb⟩ := mq.lower S T C hb hbq
    have eq := first_transfer S T C ha hb hab hf ha' hb' ma mb
    subst w'
    obtain ⟨m,rfl⟩ := hap
    obtain ⟨m',rfl⟩ := har
    have match' := splice_match mp ha ha' hb hb' ma.len mb.len
    have lb := hbq.length_le
    exact ih (q.length - b.length) (by omega) (splice hp ha hb) (splice hr ha' hb') match'
      ⟨b,List.suffix_append _ _,hbq,by omega⟩

lemma marked_subset (S : Skeleton G) (T : Skeleton F) (C : Coincide G F)
    (hp : Path G (some v) p) (hq : Path F (some w) q) (m : Match G F p q) :
    profile G v ⊆ profile F w := by
  rintro ⟨i,d⟩ ⟨a,r,hi,hr,ha,he⟩
  obtain ⟨b,hi'⟩ := C.route S hi
  obtain ⟨s,hb,hl⟩ := transfer_length S T C hi hi' hr ha
  obtain ⟨u,hs⟩ := nonroot_of_lower hi'.1 hb (by rw [hl]; exact hr.positive S)
  have h := transfer_endpoint S T C hp hr hq hs m ⟨i,a,b,hi,hi',ha,hb,hl.symm⟩
  subst u
  exact ⟨b,s,hi',hs,hb,hl.trans he⟩

lemma intrinsic_profiles (S : Skeleton G) (hp : Path G (some v) p)
    (he : profile G v = profile G w) : v = w := by
  obtain ⟨i,r,hi,hr,_⟩ := extend_longest S hp
  have hm : (i,length p) ∈ profile G v := ⟨r,p,hi,hp,hr,rfl⟩
  rw [he] at hm
  obtain ⟨q,s,hq,hs,hm,hl⟩ := hm
  have eq := S.separate hi hq
  subst q
  have es := hi.1.same_length S hm hr hl
  subst s
  exact Option.some.inj (hp.end_unique hs)

end Network

end OrderedDisplays
