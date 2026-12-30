module

public import MarkedSplits.Marker
public import MarkedSplits.Profile

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d p q u v w z : V} {e : Arc}

namespace Fresh

theorem src (h : Fresh G p c u z) : p ∈ G.vertices := (h.ends _ h.arc).1
theorem dst (h : Fresh G p c u z) : c ∈ G.vertices := (h.ends _ h.arc).2

theorem sep (h : Fresh G p c u z) (hv : v ∈ G.vertices) : v ≠ u ∧ v ≠ z :=
  ⟨ne_of_mem_of_not_mem hv h.new₁, ne_of_mem_of_not_mem hv h.new₂⟩

theorem old (_h : Fresh G p c u z) (he : (a,b) ∈ G.arcs) (hne : (a,b) ≠ (p,c)) :
    (a,b) ∈ (insertMarker G p c u z).arcs := by
  simp [insertMarker, he, hne]

theorem endpoints (h : Fresh G p c u z) (e : Arc)
    (he : e ∈ (insertMarker G p c u z).arcs) :
    e.1 ∈ (insertMarker G p c u z).vertices ∧ e.2 ∈ (insertMarker G p c u z).vertices := by
  simp only [insertMarker,mem_insert,mem_erase] at he ⊢
  rcases he with rfl|rfl|rfl|⟨_,he⟩
  · exact ⟨.inr (.inr h.src),.inl rfl⟩
  · exact ⟨.inl rfl,.inr (.inr h.dst)⟩
  · exact ⟨.inl rfl,.inr (.inl rfl)⟩
  exact ⟨.inr (.inr (h.ends _ he).1),.inr (.inr (h.ends _ he).2)⟩

private theorem replace_card {x : V} (S : Finset V) (hx : x ∈ S) (hu : u ∉ S) :
    (insert u (S.erase x)).card = S.card := by
  rw [card_insert_of_notMem (by simp [hu])]
  exact card_erase_add_one hx

theorem pre_count (h : Fresh G p c u z) (hv : v ∈ G.vertices) :
    (pre (insertMarker G p c u z).arcs v).card = (pre G.arcs v).card := by
  obtain ⟨hne,hne'⟩ := h.sep hv
  by_cases heq : v = c
  · subst v
    have hm : pre (insertMarker G p c u z).arcs c = insert u ((pre G.arcs c).erase p) := by
      ext x
      simp [insertMarker,hne,hne']
    rw [hm]
    exact replace_card _ (mem_pre.mpr h.arc) (fun hx => h.new₁ (h.ends _ (mem_pre.mp hx)).1)
  have hm : pre (insertMarker G p c u z).arcs v = pre G.arcs v := by
    ext x
    simp [insertMarker,hne,hne',heq]
  rw [hm]

theorem post_count (h : Fresh G p c u z) (hv : v ∈ G.vertices) :
    (post (insertMarker G p c u z).arcs v).card = (post G.arcs v).card := by
  obtain ⟨hne,hne'⟩ := h.sep hv
  by_cases heq : v = p
  · subst v
    have hm : post (insertMarker G p c u z).arcs p = insert u ((post G.arcs p).erase c) := by
      ext x
      simp [insertMarker,hne]
    rw [hm]
    exact replace_card _ (mem_post.mpr h.arc) (fun hx => h.new₁ (h.ends _ (mem_post.mp hx)).2)
  have hm : post (insertMarker G p c u z).arcs v = post G.arcs v := by
    ext x
    simp [insertMarker,hne,heq]
  rw [hm]

theorem degrees_u (h : Fresh G p c u z) :
    (pre (insertMarker G p c u z).arcs u).card = 1 ∧
    (post (insertMarker G p c u z).arcs u).card = 2 := by
  have hpre : pre (insertMarker G p c u z).arcs u = {p} := by
    ext x
    have hn : (x,u) ∉ G.arcs := fun he => h.new₁ (h.ends _ he).2
    simp [insertMarker,hn,(h.sep h.dst).1.symm,h.distinct]
  have hpost : post (insertMarker G p c u z).arcs u = {c,z} := by
    ext x
    have hn : (u,x) ∉ G.arcs := fun he => h.new₁ (h.ends _ he).1
    simp [insertMarker,hn,(h.sep h.src).1.symm]
  simp [hpre,hpost,(h.sep h.dst).2]

theorem degrees_z (h : Fresh G p c u z) :
    (pre (insertMarker G p c u z).arcs z).card = 1 ∧
    (post (insertMarker G p c u z).arcs z).card = 0 := by
  have hpre : pre (insertMarker G p c u z).arcs z = {u} := by
    ext x
    have hn : (x,z) ∉ G.arcs := fun he => h.new₂ (h.ends _ he).2
    simp [insertMarker,hn,(h.sep h.dst).2.symm,h.distinct.symm]
  have hpost : post (insertMarker G p c u z).arcs z = ∅ := by
    ext x
    have hn : (z,x) ∉ G.arcs := fun he => h.new₂ (h.ends _ he).1
    simp [insertMarker,hn,(h.sep h.src).2.symm,h.distinct.symm]
  simp [hpre,hpost]

end Fresh

end MarkedSplits
