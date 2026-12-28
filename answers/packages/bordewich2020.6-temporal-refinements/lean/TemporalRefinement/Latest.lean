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


structure Event (m : Bool) (G : Graph) (X : Finset ℕ) (q : ℕ → V) (x : ℕ) (r : V) :
    Prop where
  label : x ∈ X
  present : r ∈ G.vertices
  paid : r ≠ q x → post G.arcs r = {q x}
  tail : r ≠ q x → pre G.arcs (q x) = {r}
  size : 0 < (pre G.arcs r).card
  cap : m = true → (pre G.arcs r).card ≤ 2
  sign : r = q x ↔ (pre G.arcs r).card = 1
  side : ∀ v ∈ pre G.arcs r, ∃ i ∈ X.erase x, post G.arcs v = {q i,r}

namespace Fits

variable (g : Fits m G X q)
include g

theorem unique_input (hi : i ∈ X) (he : (v,q i) ∈ G.arcs) : pre G.arcs (q i) = {v} := by
  have hle := g.tip_low hi
  refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr (incoming.mpr he)) ?_).symm
  rw [card_singleton]
  exact hle

theorem no_loop (he : (v,v) ∈ G.arcs) : False := by
  obtain ⟨f,hf⟩ := g.acyclic
  exact (lt_irrefl (f v)) (hf _ he)

theorem hybrid_side (hv : v ∈ pre G.arcs r) (hr : 2 ≤ (pre G.arcs r).card) :
    ∃ w, w ≠ r ∧ (pre G.arcs w).card = 1 ∧ post G.arcs v = {w,r} := by
  have hvr := incoming.mp hv
  have hmem := (g.ends hvr).1
  obtain ⟨w,hw,hl⟩ := g.child _ hmem ⟨_,outgoing.mpr hvr⟩
  have hne : w ≠ r := by
    intro he
    subst w
    omega
  have hsub : ({w,r} : Finset V) ⊆ post G.arcs v :=
    insert_subset hw (singleton_subset_iff.mpr (outgoing.mpr hvr))
  have hs : ({w,r} : Finset V).card = 2 :=
    card_eq_two.mpr ⟨_,_,hne,rfl⟩
  refine ⟨w,hne,hl,(eq_of_subset_of_card_le hsub ?_).symm⟩
  rw [hs]
  rcases le_or_gt (pre G.arcs v).card 1 with he | he
  · exact (g.low _ hmem he ⟨_,hw⟩).le
  rw [(g.high _ hmem he).1]
  decide

theorem latest_event (hn : 2 ≤ X.card) : ∃ x r, Event m G X q x r := by
  obtain ⟨f,hf⟩ := g.times
  let S := G.vertices.filter fun v => (post G.arcs v).Nonempty
  have hs : S.Nonempty := ⟨G.root,mem_filter.mpr ⟨g.root,g.root_inside hn⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image S f hs
  obtain ⟨hv',hvout⟩ := mem_filter.mp hv
  have later_tip (u w : V) (hu : f u = f v) (he : (u,w) ∈ G.arcs)
      (hw : (pre G.arcs w).card ≤ 1) : w ∈ X.image q := by
    have he' := hf (u,w) he
    dsimp only at he'
    rw [ite_eq_right (by omega : ¬2 ≤ (pre G.arcs w).card)] at he'
    have hw' := (g.ends he).2
    apply (g.tip _ hw').mpr
    by_contra hh
    have hm := hmax w (mem_filter.mpr ⟨hw',ne_empty_iff_nonempty.mp hh⟩)
    omega
  by_cases high : ∃ r ∈ G.vertices, 2 ≤ (pre G.arcs r).card ∧ f r = f v
  · obtain ⟨r,hr,hr2,hrf⟩ := high
    obtain ⟨hout,hcap⟩ := g.high _ hr hr2
    obtain ⟨w,hw,hlo⟩ := g.child _ hr (card_pos.mp (by omega))
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (later_tip _ _ hrf (outgoing.mp hw) hlo.le)
    have hx1 := g.unique_input hx (outgoing.mp hw)
    have hne : r ≠ q x := fun he => g.no_loop (he ▸ outgoing.mp hw)
    have hsingle : post G.arcs r = {q x} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr hw) (by rw [hout,card_singleton])).symm
    refine ⟨x,r,hx,hr,fun _ => hsingle,fun _ => hx1,by omega,
      fun hb => (hcap hb).le,iff_of_false hne (by omega),?_⟩
    intro u hu
    obtain ⟨w,_,hw1,hpost⟩ := g.hybrid_side hu hr2
    have hfu := hf (u,r) (incoming.mp hu)
    dsimp only at hfu
    rw [ite_eq_left hr2,hrf] at hfu
    have hew : (u,w) ∈ G.arcs := outgoing.mp (hpost.symm ▸ mem_insert_self _ _)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (later_tip _ _ hfu hew hw1.le)
    refine ⟨i,mem_erase.mpr ⟨?_,hi⟩,hpost⟩
    intro he
    subst i
    have hnear := incoming.mpr hew
    rw [hx1,mem_singleton] at hnear
    exact g.no_loop (hnear ▸ incoming.mp hu)
  have low : (pre G.arcs v).card ≤ 1 := by
    by_contra! hh
    exact high ⟨v,hv',hh,rfl⟩
  obtain ⟨w,z,hwz,he⟩ := card_eq_two.mp (g.low _ hv' low hvout)
  have leaf (u : V) (hu : u ∈ post G.arcs v) : u ∈ X.image q := by
    have heu := outgoing.mp hu
    refine later_tip _ _ rfl heu ?_
    by_contra! hh
    have hfu := hf (v,u) heu
    dsimp only at hfu
    rw [ite_eq_left (show 2 ≤ (pre G.arcs u).card from hh)] at hfu
    exact high ⟨u,(g.ends heu).2,hh,hfu.symm⟩
  have hw : w ∈ post G.arcs v := he.symm ▸ mem_insert_self _ _
  have hz : z ∈ post G.arcs v := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (leaf w hw)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (leaf z hz)
  have hpre := g.unique_input hx (outgoing.mp hz)
  refine ⟨x,q x,hx,g.point _ hx,fun hn => (hn rfl).elim,fun hn => (hn rfl).elim,
    by rw [hpre,card_singleton];decide,by simp [hpre],by simp [hpre],?_⟩
  intro u hu
  rw [hpre,mem_singleton] at hu
  exact ⟨i,mem_erase.mpr ⟨fun h => hwz (congrArg q h),hi⟩,hu.symm ▸ he⟩

end Fits

end TemporalRefinement
