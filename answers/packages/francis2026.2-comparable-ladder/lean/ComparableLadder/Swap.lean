module

public import ComparableLadder.Recognize

@[expose] public section

namespace ComparableLadder

namespace Net
open Proof
open scoped Classical

variable {N : Net} {S T : Set ℕ} {u v w t p q r x y z a b c d l : ℕ}

theorem visible_into (H : N.normal) (hx : x ∈ N.X) (hc : N.visible p c)
    (hw : N.path S w c) (ht : N.reaches w x) (ho : ¬ N.reaches p x) :
    N.path S w p := by
  rcases visible_split hw hc with hf|hf
  · have hr : N.reaches N.root w := by
      by_cases he : w = x
      · exact he.symm ▸ H.leaves _ hx
      obtain ⟨_,he',_⟩ := path.first ht he
      exact H.rooted he'
    exact (ho ((touch hr hf).2.trans ht)).elim
  exact hf

theorem visible_against (H : N.normal) (hx : x ∈ N.X) (hp : N.visible p x)
    (hq : N.visible q y) (h : N.displays x y z)
    (hpq : ¬ N.reaches p y) (hqp : ¬ N.reaches q x) (hy : y ∈ N.X) :
    ∃ S, N.path S N.root z ∧ p ∉ S ∧ q ∉ S := by
  obtain ⟨w,S,hs,h₁,h₂⟩ := h
  exact ⟨S,hs,(visible_into H hy hp h₁ h₂.reach hpq).last,
    (visible_into H hx hq h₂ h₁.reach hqp).last⟩

theorem avoid_twin (H : N.normal) (e : N.edge p a) (ha : a ∈ N.X)
    (hn : x ≠ a) (hw : N.path S w a) (hk : N.path S w x) :
    N.path S w p := by
  obtain ⟨u,hu,he⟩ := hw.back (by
    intro h
    exact hn ((h ▸ hk.reach : N.reaches a x).leaf H ha).symm)
  exact (parent_eq (H.noLeafRetic a ha) he e) ▸ hu

theorem pair_reach (H : N.normal) (F : N.Fork b r p q) (ha : a ∈ N.X)
    (e : N.edge p a) (hx : x ∈ N.X) (h : N.reaches p x) : x = a ∨ x = b := by
  obtain ⟨d,D⟩ := H.binary F.left (not_parent H F.isRetic F.left)
  have hd := (D.only a e).resolve_left (fun he => H.noLeafRetic a ha (he.symm ▸ F.isRetic))
  subst d
  obtain ⟨u,he,h₁⟩ := path.first h (fun eq => H.terminal hx (eq ▸ e : N.edge x a))
  rcases D.only u he with h₂|h₂
  · exact Or.inr (F.ends H (h₂ ▸ h₁ : N.reaches r x) hx).symm
  exact Or.inl ((h₂ ▸ h₁ : N.reaches a x).leaf H ha).symm

namespace Fork

variable (H : N.normal) (F : N.Fork b r p q)
include H F

theorem exclude_visible {x : ℕ} (hx : x ∈ N.X) (hv : N.visible q x)
    (h : N.visible q y) : ¬ N.displays b x y := by
  rintro ⟨w,S,h₁,h₂,h₃⟩
  have hq := h _ h₁
  have ne : x ≠ b := fun he => F.flip.excluded H (he ▸ hv)
  have hw := (F.back H h₂ h₃ hx ne).resolve_right fun h => h.last hq
  have hp : N.reaches N.root w := by
    by_cases he : w = p
    · exact he.symm ▸ H.rooted F.left
    obtain ⟨_,e,_⟩ := hw.first he
    exact H.rooted e
  rcases visible_split h₃ hv with h₄|h₄
  · exact H.incomparable F.right F.left F.ne.symm ((touch hp h₄).2.trans hw.reach)
  exact h₄.last hq

theorem replace_in (ha : a ∈ N.X) (e : N.edge p a)
    (hd : y ≠ a) (hx : x ∈ N.X) (hn : x ≠ b) (h : N.displays b x y)
    (hneg : ¬ N.displays a x y) (hc : c ∈ N.zone q) : N.displays c x y := by
  obtain ⟨w,S,h₁,h₂,h₃,hcl⟩ := h.paths
  rcases F.back H h₂ h₃ hx hn with h₄|h₄
  · have ho : a ∉ S := fun h => hd ((hcl a h).2.reach.leaf H ha).symm
    exact (hneg ⟨w,S,h₁,h₄.step e ho,h₃⟩).elim
  obtain ⟨cm,hv⟩ := zone_iff.mp hc
  exact ⟨w,S,h₁,h₄.trans (visible_avoid H hv (visible_reach H cm hv)
    (fun i hi => (hcl i hi).1) h₄.last),h₃⟩

theorem compare (ha : a ∈ N.X) (e : N.edge p a)
    (hx : x ∈ N.X) (hn : x ≠ b) (hc : c ∈ N.zone q) :
    N.displays c x a ↔ N.displays b x a := by
  have nq : ¬ N.reaches q a := by
    intro h
    obtain ⟨u,hu,he⟩ := path.back h (fun he => H.terminal ha (he ▸ F.right : N.edge a r))
    exact H.incomparable F.right F.left F.ne.symm ((parent_eq (H.noLeafRetic a ha) he e) ▸ hu)
  have hne : a ≠ b := by
    intro he
    have hp := parent_eq (H.noLeafRetic _ F.leaf) (he ▸ e : N.edge p b) F.edge
    exact parent_ne H F.left hp
  obtain ⟨cm,hv⟩ := zone_iff.mp hc
  constructor
  · intro h
    obtain ⟨w,S,h₁,h₂,h₃,hcl⟩ := h.paths
    rcases visible_split h₂ hv with hu|hu
    · have hw : N.reaches N.root w := by
        by_cases he : w = c
        · exact he.symm ▸ H.leaves _ cm
        obtain ⟨_,he',_⟩ := h₂.first he
        exact H.rooted he'
      exact joint H ha ((edge_path F.right).thenEdge F.edge)
        ((touch hw hu).2.trans h₃.reach) nq
    have hr : r ∉ S := fun h => hne (F.ends H (hcl _ h).2 ha).symm
    have hb : b ∉ S := fun h => hne ((hcl _ h).2.reach.leaf H F.leaf).symm
    exact ⟨w,S,h₁,(hu.step F.right hr).step F.edge hb,h₃⟩
  intro h
  obtain ⟨w,S,h₁,h₂,h₃,hcl⟩ := h.paths
  have hp := h₁.forced H e (H.noLeafRetic _ ha)
  have hw := (F.back H h₂ h₃ hx hn).resolve_left fun g => g.last hp.last
  exact ⟨w,S,h₁,hw.trans (visible_avoid H hv (visible_reach H cm hv)
    (fun i hi => (hcl i hi).1) hw.last),h₃⟩

end Fork
end Net
end ComparableLadder
