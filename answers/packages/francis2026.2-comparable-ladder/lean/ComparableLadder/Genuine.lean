module

public import ComparableLadder.Swap

@[expose] public section

namespace ComparableLadder

namespace Net
open Proof
open scoped Classical

variable {N : Net} {S T : Set ℕ} {u v w t p q r x y z a b c d l : ℕ}

theorem Fork.mandatory_other (H : N.normal) (F : N.Fork b r p q)
    (e : N.edge p a) (ha : a ∈ N.X) : ¬ N.reaches q a := by
  intro h
  obtain ⟨u,hu,he⟩ := path.back h (fun he => H.terminal ha (he ▸ F.right : N.edge a r))
  exact H.incomparable F.right F.left F.ne.symm ((parent_eq (H.noLeafRetic a ha) he e) ▸ hu)

theorem Fork.protect (H : N.normal) (F : N.Fork b r p q) (e : N.edge p a)
    (ha : a ∈ N.X) (hc : c ∈ N.zone q) : ¬ N.reaches p c := by
  intro h
  obtain ⟨cm,hv⟩ := zone_iff.mp hc
  rcases pair_reach H F ha e cm h with he|he
  · exact F.mandatory_other H e ha (he ▸ visible_reach H cm hv)
  exact F.flip.excluded H (he ▸ hv)

theorem Fork.wall (H : N.normal) (F : N.Fork b r p q)
    (ex : x ∈ N.zone p) (ey : y ∈ N.zone q) (hx : ¬ N.reaches q x) (hy : ¬ N.reaches p y)
    (e : N.edge u p) (h : ¬ N.reaches u q) :
    ∃ m ∈ N.X, m ∉ N.zone p ∧ m ∉ N.zone q ∧ m ≠ b ∧ ¬ N.displays x y m := by
  have hp := not_parent H F.isRetic F.left
  obtain ⟨v,G⟩ := H.binary e (H.separated e F.left F.isRetic)
  have hv : ¬ N.retic v := fun hr => h (F.upper H G hr)
  obtain ⟨m,hm,t⟩ := H.visible ((H.rooted G.right).thenEdge G.right)
  have hpm := avoid_sibling H G hp hv t
  have tm := (tree.edge G.right hv).trans t
  refine ⟨m,hm,?_,?_,?_,?_⟩
  · exact fun he => hpm (visible_reach H hm (zone_iff.mp he).2)
  · intro he
    have hqm := (zone_iff.mp he).2
    rcases tm.split (visible_reach H hm hqm) with hu|hu
    · exact H.incomparable F.right F.left F.ne.symm (hu.reach.thenEdge e)
    exact h hu.reach
  · exact fun he => hpm (he.symm ▸ (edge_path F.left).thenEdge F.edge)
  rintro ⟨w,S,hs,h₁,h₂⟩
  obtain ⟨xm,xv⟩ := zone_iff.mp ex
  obtain ⟨ym,yv⟩ := zone_iff.mp ey
  have hw := visible_into H ym xv h₁ h₂.reach hy
  have hw' := visible_into H xm yv h₂ h₁.reach hx
  have hu := dominates H tm S hs
  have hpw := enter_branch e hp .refl hw (fun h => h hu)
  exact H.incomparable F.left F.right F.ne (hpw.trans hw'.reach)

theorem Fork.blocked (H : N.normal) (F : N.Fork b r p q)
    (ha : a ∈ N.X) (e : N.edge p a) (hu : N.edge u p)
    (hx : x ∈ N.X) (na : x ≠ a) (nb : x ≠ b) (hy : N.visible u y) :
    ¬ N.displays a x y := by
  rintro ⟨w,S,hs,h₁,h₂⟩
  have hp := avoid_twin H e ha na h₁ h₂
  have hw := enter_branch hu (not_parent H F.isRetic F.left) .refl hp (fun h => h (hy _ hs))
  exact (pair_reach H F ha e hx (hw.trans h₂.reach)).elim na nb

theorem genuine (N : Net) (H : N.normal) (a b : ℕ) (W : Finset ℕ)
    (ho : N.Oriented a b W) : Candidate N.X N.displays a b W := by
  obtain ⟨ha,r,p,q,F,e,rfl⟩ := ho
  have hpa := dominates H (tree.edge e (H.noLeafRetic _ ha))
  have hqa := F.mandatory_other H e ha
  have hza := zone_iff.mpr ⟨ha,hpa⟩
  have hab : a ≠ b := fun he => hqa (he.symm ▸ (edge_path F.right).thenEdge F.edge)
  have sub (x : ℕ) (hx : x ∈ N.zone q) := (zone_iff.mp hx).1
  refine ⟨ha,F.leaf,hab,?_,fun {x} => sub x,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨d,l,D⟩ := F.flip.side H
    exact ⟨l,D.chosen H⟩
  · exact fun h => hqa (visible_reach H ha (zone_iff.mp h).2)
  · exact fun h => F.flip.excluded H (zone_iff.mp h).2
  · intro x hx hn hk
    exact joint H hx (edge_path e) ((edge_path F.left).thenEdge F.edge)
      (fun h => (pair_reach H F ha e hx h).elim hn hk)
  · intro c hc x hx hout hn
    have hv := (zone_iff.mp hc).2
    refine ⟨F.flip.zone_split H hv (sub c hc)
      (fun hh => hout (zone_iff.mpr ⟨hx,hh⟩)) hx hn,?_⟩
    intro hd
    obtain ⟨S,hs,hp,hq⟩ := visible_against H ha hpa hv hd
      (F.protect H e ha hc) hqa (sub c hc)
    exact (F.front H hs).elim (fun h => hp h.last) (fun h => hq h.last)
  · intro c hc d hd _
    exact F.exclude_visible H (sub c hc) (zone_iff.mp hc).2 (zone_iff.mp hd).2
  · intro c hc x hx _ _ hn
    exact F.compare H ha e hx hn hc
  · intro x hx y _ _ _ _ hn hy _ _ h hneg c hc
    exact F.replace_in H ha e hy hx hn h hneg hc
  intro c hc hall x hx _ na nb
  obtain ⟨u,hu⟩ := F.above H
  obtain ⟨v,hv⟩ := F.flip.above H
  rcases pair_placement H F hu hv with eq|h|h
  · subst v
    have hp := not_parent H F.isRetic F.left
    have hq := not_parent H F.isRetic F.right
    have hb : N.visible u b := by
      intro S hs
      rcases F.front H hs with h|h
      · exact (h.forced H hu hp).last
      exact (h.forced H hv hq).last
    have hm := visible_sub (dominates H (tree.edge hv hq)) (zone_iff.mp hc).2
    exact ⟨F.blocked H ha e hu hx na nb hm,F.blocked H ha e hu hx na nb hb⟩
  · obtain ⟨m,hm,hpm,hqm,hmb,he⟩ := F.wall H hza hc hqa (F.protect H e ha hc) hu h
    exact (he (hall m hm hqm (fun e => hpm (e.symm ▸ hza)) hmb)).elim
  obtain ⟨m,hm,hqm,hpm,hmb,he⟩ := F.flip.wall H hc hza (F.protect H e ha hc) hqa hv h
  exact (he (hall m hm hqm (fun e => hpm (e.symm ▸ hza)) hmb).rev).elim

end Net
end ComparableLadder
