module

public import CuttableEncoding.Prune

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

open SimpleGraph

variable {V W X : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {l : X ↪ V} {k : X ↪ W} {S : Finset X}

lemma fully_seen [Fintype V] [Fintype W] (left : Supported G l H k S)
    (right : Supported H k G l S) :
    ∀ p ∈ S, ∀ q ∈ S, G.Reachable (l p) (l q) → Seen G l H k p q := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases triples : ∃ v a b c, Trio G l S v a b c
    · obtain ⟨v,a,b,c,t,la,lb⟩ := cherry_exists left.frame triples
      obtain ⟨w,d,m,ka,kb,ea,eb,ab,_,bd⟩ := mirror_cherry left right t la lb
      have left' := supported_erase left t la lb m ka kb ea eb bd
      obtain ⟨x,h,_,_,bx⟩ := cherry_seen left t la lb
      have right' := supported_erase right m ka kb h la lb ea.symm eb.symm bx.flip
      have reduced := ih (S.erase a) (Finset.erase_ssubset t.ha) left' right'
      have restore (x) (hx : x ∈ S) (r : G.Reachable (l a) (l x)) : Seen G l H k a x := by
        by_cases ax : a = x
        · subst x
          exact ⟨r,.refl _,by rw [dist_self,dist_self]⟩
        by_cases bx' : b = x
        · exact bx' ▸ ab
        have seen := reduced b (Finset.mem_erase.mpr ⟨t.diff.symm,t.hb⟩) x
          (Finset.mem_erase.mpr ⟨Ne.symm ax,hx⟩) (exchange_reach t r)
        exact exchange_seen t.swap lb la m.swap kb ka eb ea hx bx' ax seen
      intro p hp q hq r
      by_cases pa : p = a
      · subst p
        exact restore q hq r
      by_cases qa : q = a
      · subst q
        exact (restore p hp r.symm).symm
      exact reduced p (Finset.mem_erase.mpr ⟨pa,hp⟩) q (Finset.mem_erase.mpr ⟨qa,hq⟩) r
    · intro p hp q hq r
      by_cases pq : p = q
      · subst q
        exact ⟨r,.refl _,by rw [dist_self,dist_self]⟩
      obtain ⟨x,hx,px,seen⟩ := left.pair p hp q hq pq r
      by_cases xq : x = q
      · exact xq ▸ seen
      obtain ⟨v,t⟩ := frame_trio left.frame hp hx hq px pq xq seen.1 r
      exact (triples ⟨v,p,x,q,t⟩).elim

end CuttableEncodingProof
