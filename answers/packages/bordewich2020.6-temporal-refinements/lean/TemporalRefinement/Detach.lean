module

public import TemporalRefinement.Rim

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}

variable {F : Finset V} {i a : ℕ}


theorem Base.rank_sum (h : Base G) :
    rank G = ∑ v ∈ G.vertices, ((pre G.arcs v).card - 1) := by
  have he (e : Arc) (he : e ∈ G.arcs) : e.2 ∈ G.vertices.erase G.root :=
    mem_erase.mpr ⟨h.no_root he,(h.edges e he).2⟩
  have hp (v : V) (hv : v ∈ G.vertices.erase G.root) :
      1 ≤ (pre G.arcs v).card := h.pos v (mem_erase.mp hv).2 (mem_erase.mp hv).1
  rw [← sum_erase_add _ _ h.root,Finset.sum_tsub_distrib _ hp,incoming_card_sum G he,
    sum_const,smul_eq_mul,mul_one,card_erase_of_mem h.root,h.zero,card_empty]
  have := card_pos.mpr ⟨_,h.root⟩
  unfold rank
  omega

namespace Fringe

variable (h : Fringe m G H X q p x D r)

include h


theorem charge : rank G = rank H + (D.card - 1) := by
  rw [h.top.rank_sum,h.stem.rank_sum,h.cut,sum_union h.clear]
  congr 1
  · exact sum_congr rfl fun v hv => by rw [h.old _ hv]
  unfold rim
  rw [sum_eq_single_of_mem r (mem_insert_self _ _),h.branch_count]
  intro v hv hn
  rcases mem_insert.mp ((mem_insert.mp hv).resolve_left hn) with he | he
  · rw [he,h.low_x,Nat.sub_self]
  obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  rw [h.shoots _ hd,card_singleton,Nat.sub_self]

theorem slot_low (hg : Fits m G X q) (hi : i ∈ D) : (pre G.arcs (p i)).card ≤ 1 := by
  by_contra! hh
  have he := (hg.high _ (h.old_sub (h.port hi)) hh).1
  rw [h.exits hi,card_insert_of_notMem (by simpa only [mem_singleton] using
    (h.distinct hi).2),card_singleton] at he
  omega

theorem old_tip (hv : v ∈ H.vertices) (hn : v ∉ D.image p) :
    v ∈ X.image q ↔ v ∈ (X.erase x).image p := by
  constructor
  · intro hh
    obtain ⟨i,hi,hei⟩ := mem_image.mp hh
    have ne := h.ne_old hv
    have hi' : i ∈ X.erase x := mem_erase.mpr ⟨fun he => ne.2.1
      (hei.symm.trans (congrArg q he)),hi⟩
    have hd : i ∉ D := fun hed => ne.2.2 i hed hei.symm
    exact mem_image.mpr ⟨i,hi',(h.rest _ hi' hd).symm.trans hei⟩
  intro hh
  obtain ⟨i,hi,hei⟩ := mem_image.mp hh
  have hd : i ∉ D := fun hed => hn (mem_image.mpr ⟨i,hed,hei⟩)
  exact mem_image.mpr ⟨i,(mem_erase.mp hi).2,(h.rest _ hi hd).trans hei⟩

theorem shrink (hg : Fits m G X q) : Fits m H (X.erase x) p := by
  refine ⟨h.stem,?_,?_,?_,h.slot,h.tag,?_,?_,?_⟩
  · obtain ⟨f,hf⟩ := hg.acyclic
    exact ⟨f,fun e he => hf e (h.lift_edge he)⟩
  · intro v hv he
    have hn : v ∉ D.image p := by
      intro hz
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
      exact ne_empty_iff_nonempty.mpr he (h.origin _ hd)
    have ho := h.same_exit hv hn
    obtain ⟨w,hw,h1⟩ := hg.child v (h.old_sub hv) (ho.symm ▸ he)
    rw [ho] at hw
    rw [h.old w (h.stem.ends (outgoing.mp hw)).2] at h1
    exact ⟨w,hw,h1⟩
  · obtain ⟨f,hf⟩ := hg.times
    refine ⟨f,?_⟩
    intro e he
    rw [← h.old e.2 (h.stem.edges _ he).2]
    exact hf e (h.lift_edge he)
  · intro v hv
    by_cases hn : v ∈ D.image p
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hn
      exact iff_of_true (mem_image_of_mem _ (h.inside hd)) (h.origin d hd)
    rw [← h.old_tip hv hn,← h.same_exit hv hn]
    exact hg.tip _ (h.old_sub hv)
  · intro v hv hle hs
    have hn : v ∉ D.image p := by
      intro hz
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
      exact ne_empty_iff_nonempty.mpr hs (h.origin _ hd)
    rw [← h.same_exit hv hn] at hs ⊢
    exact hg.low _ (h.old_sub hv) ((h.old _ hv).symm ▸ hle) hs
  intro v hv hh
  rw [← h.old _ hv] at hh ⊢
  have hn : v ∉ D.image p := by
    intro hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    have := h.slot_low hg hd
    omega
  rw [← h.same_exit hv hn]
  exact hg.high _ (h.old_sub hv) hh

end Fringe

end TemporalRefinement
