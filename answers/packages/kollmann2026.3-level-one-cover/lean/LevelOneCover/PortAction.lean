module

public import LevelOneCover.Port

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {B H T U : Network} {a b c x y : ℕ} {p : Pair} {e : Arc}

lemma Link.up_trim (h : B.Link x H) (he : B.E a b) (ne : b ≠ x) :
    (B.fill x H).trim (a,b) = (B.trim (a,b)).fill x H := by
  refine edge_ext rfl ?_
  intro u v
  rw [trim_edge,fill_edge,fill_edge]
  constructor
  · rintro ⟨hn,⟨w,hw,rfl⟩|e⟩
    · left; refine ⟨w,trim_edge.mpr ⟨?_,hw⟩,rfl⟩
      rintro ⟨rfl,rfl⟩
      exact hn ⟨rfl,remap_ne ne⟩
    exact .inr e
  rintro (⟨w,hw,rfl⟩|e)
  · obtain ⟨ha,hb⟩ := trim_edge.mp hw
    refine ⟨?_,.inl ⟨w,hb,rfl⟩⟩
    rintro ⟨rfl,hv⟩
    have eq : w = b := (Equiv.swap x H.root).injective
      ((h.remap_eq hb.right).symm.trans
        (hv.trans ((remap_ne ne).symm.trans (h.remap_eq he.right))))
    exact ha ⟨rfl,eq⟩
  exact ⟨fun k => h.free he (k.1 ▸ e.left),.inr e⟩

lemma Link.down_trim (h : B.Link x H) (he : H.E a b) :
    (B.fill x H).trim (a,b) = B.fill x (H.trim (a,b)) := by
  refine edge_ext rfl ?_
  intro u v
  rw [trim_edge,fill_edge,fill_edge,trim_edge]
  constructor
  · rintro ⟨hn,e|e⟩
    · exact .inl e
    exact .inr ⟨hn,e⟩
  rintro (⟨w,hw,t⟩|⟨ne,e⟩)
  · exact ⟨fun k => h.free hw (k.1.symm ▸ he.left),.inl ⟨w,hw,t⟩⟩
  exact ⟨ne,.inr e⟩

lemma Link.upper_step (h : B.Link x H) (hb : B.Binary) (hh : H.Binary)
    (hf : p.1 ∈ B.leaves.erase x) (hs : p.2 ∈ B.leaves.erase x) (hp : B.PickAt p e) :
    (B.fill x H).pick p = (B.pick p).fill x H := by
  have ne : e.2 ≠ x := by
    rcases (hp.legal hb).2 with ⟨_,eq⟩|hi
    · rw [eq]; exact (mem_erase.mp hf).1
    intro eq
    rw [eq] at hi
    have := hb.loose.leaf x h.hole
    omega
  have ht := h.top_sub (B.trim_below e).nodes (trim_leaf_keep h.hole ne)
  have hm := (hp.moves hb).1
  have moves := ht.move_top hh.rooted hm
  have hp' := (h.up_pick hf hs).mpr hp
  have k := (hp'.moves (h.binary hb hh)).1
  rw [h.up_trim hp.edge ne] at k
  exact k.unique moves (hp'.binary (h.binary hb hh)).stable
    ((ht.after_top hm).binary (hp.binary hb) hh).stable

lemma Link.lower_step (h : B.Link x H) (hb : B.Binary) (hh : H.Binary) (hp : H.PickAt p e) :
    (B.fill x H).pick p = B.fill x (H.pick p) := by
  have hu := h.bottom_sub (H.trim_below e).nodes
  have hm := (hp.moves hh).1
  have moves := hu.move_bottom hb.rooted (hb.loose.leaf _ h.hole) hm
  have hp' := (h.down_pick hb hh hp.first hp.second hp.ne).mpr hp
  have k := (hp'.moves (h.binary hb hh)).1
  rw [h.down_trim hp.edge] at k
  exact k.unique moves (hp'.binary (h.binary hb hh)).stable
    ((hu.after_bottom hm).binary hb (hp.binary hh)).stable

lemma Link.upper_pick (h : B.Link x H) (hb : B.Binary) (hh : H.Binary)
    (n₁ : p.1 ∉ H.leaves) (n₂ : p.2 ∉ H.leaves) (d₁ : p.1 ≠ x) (d₂ : p.2 ≠ x) :
    (B.fill x H).pick p = (B.pick p).fill x H := by
  rcases B.pick_cases p with eq|⟨e,hp⟩
  · rw [eq]
    rcases (B.fill x H).pick_cases p with g|⟨e,hp⟩
    · exact g
    have f := hp.first
    have s := hp.second
    rw [h.leaves,mem_union] at f s
    exact (((h.up_pick (f.resolve_right n₁) (s.resolve_right n₂)).mp hp).changes eq).elim
  exact h.upper_step hb hh (mem_erase.mpr ⟨d₁,hp.first⟩) (mem_erase.mpr ⟨d₂,hp.second⟩) hp

lemma Link.lower_pick (h : B.Link x H) (hb : B.Binary) (hh : H.Binary)
    (n₁ : p.1 ∉ B.leaves.erase x) (n₂ : p.2 ∉ B.leaves.erase x) :
    (B.fill x H).pick p = B.fill x (H.pick p) := by
  rcases H.pick_cases p with eq|⟨e,hp⟩
  · rw [eq]
    rcases (B.fill x H).pick_cases p with g|⟨e,hp⟩
    · exact g
    have f := hp.first
    have s := hp.second
    rw [h.leaves,mem_union] at f s
    exact (((h.down_pick hb hh (f.resolve_left n₁) (s.resolve_left n₂) hp.ne).mp hp).changes eq).elim
  exact h.lower_step hb hh hp

end
end Network
end LevelOneCover
