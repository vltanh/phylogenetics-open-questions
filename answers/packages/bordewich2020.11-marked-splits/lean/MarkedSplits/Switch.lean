module

public import MarkedSplits.Reduction

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d p q u v w z : V} {e : Arc}

theorem rooted_iff {G : Graph} (hs : A ⊆ G.arcs)
    (hend : ∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)
    (ht : ∃ t : V → ℕ, ∀ e ∈ G.arcs, t e.1 < t e.2) :
    (∀ v ∈ G.vertices, reaches A G.root v) ↔
    (∀ v ∈ G.vertices, v ≠ G.root → ∃ u, (u,v) ∈ A) := by
  constructor
  · intro h v hv hn
    obtain ⟨u,_,hu⟩ := (h v hv).incoming hn
    exact ⟨u,hu⟩
  intro h v hv
  by_contra hn
  let S := G.vertices.filter fun u => ¬ reaches A G.root u
  obtain ⟨t,ht⟩ := ht
  obtain ⟨u,hu,hmin⟩ := S.exists_min_image t ⟨v,mem_filter.mpr ⟨hv,hn⟩⟩
  obtain ⟨hu,hno⟩ := mem_filter.mp hu
  obtain ⟨w,hw⟩ := h u hu (by rintro rfl;exact hno .refl)
  have hw' : w ∈ S := mem_filter.mpr ⟨(hend _ (hs hw)).1,fun hp => hno (hp.tail hw)⟩
  exact (ht _ (hs hw)).not_ge (hmin _ hw')

theorem image_extension {P : Profile} {H : Coloured} (hc : compact P H) (i : Fin 4) :
    ∃ A, H.paths i ⊆ A ∧ spanning H.G A := by
  have hchoose (v : V) : ∃ w,
      (v ∈ H.G.vertices → v ≠ H.G.root → (w,v) ∈ H.G.arcs) ∧
      ∀ x, (x,v) ∈ H.paths i → w = x := by
    by_cases hp : ∃ u, (u,v) ∈ H.paths i
    · obtain ⟨u,hu⟩ := hp
      have ht : thin (H.paths i) := hc.single i
      exact ⟨u,fun _ _ => hc.sub i hu,fun _ hx => ht.parent hu hx⟩
    have hnone (u x : V) (he : (x,v) ∈ H.paths i) : u = x := (hp ⟨x,he⟩).elim
    by_cases hv : v ∈ H.G.vertices ∧ v ≠ H.G.root
    · have hd := (hc.degree hv.1).1
      rw [ite_eq_right hv.2] at hd
      obtain ⟨w,hw⟩ := card_pos.mp hd
      exact ⟨w,fun _ _ => mem_pre.mp hw,hnone w⟩
    exact ⟨v,fun h₁ h₂ => (hv ⟨h₁,h₂⟩).elim,hnone v⟩
  choose f hf using hchoose
  let A := H.G.arcs.filter fun e => f e.2 = e.1
  have hsub : A ⊆ H.G.arcs := filter_subset _ _
  refine ⟨A,?_,hsub,?_,?_⟩
  · rintro ⟨a,b⟩ he
    exact mem_filter.mpr ⟨hc.sub i he,(hf b).2 a he⟩
  · intro v
    refine card_le_one_iff.mpr ?_
    intro a b ha hb
    have h₁ : f v = a := (mem_filter.mp (mem_pre.mp ha)).2
    have h₂ : f v = b := (mem_filter.mp (mem_pre.mp hb)).2
    exact h₁.symm.trans h₂
  apply (rooted_iff hsub hc.ends hc.acyclic).mpr
  intro v hv hn
  exact ⟨f v,mem_filter.mpr ⟨(hf v).1 hv hn,rfl⟩⟩

theorem split_mono (h : A ⊆ B) (p c u : V) : splitArc A p c u ⊆ splitArc B p c u := by
  by_cases ha : (p,c) ∈ A
  · simp only [splitArc,ha,h ha,ite_true]
    exact insert_subset_insert _ (insert_subset_insert _ (erase_subset_erase _ h))
  rw [splitArc,ite_eq_right ha]
  intro e he
  unfold splitArc
  split
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr
      ⟨ne_of_mem_of_not_mem he ha,h he⟩))
  exact h he

theorem split_extension (h : A ⊆ B) (p c u z : V) :
    splitArc A p c u ⊆ extendImage B p c u z :=
  fun _ he => mem_insert_of_mem (mem_insert_of_mem (split_mono h p c u he))

theorem extend_sub (h : Fresh G p c u z) (hs : A ⊆ G.arcs) :
    extendImage A p c u z ⊆ (insertMarker G p c u z).arcs := by
  intro e he
  rcases mem_insert.mp he with rfl|he
  · simp [insertMarker]
  rcases mem_insert.mp he with rfl|he
  · simp [insertMarker]
  have hm := split_mono hs p c u he
  simp only [splitArc,h.arc,ite_true,mem_insert,mem_erase] at hm
  rcases hm with rfl|rfl|⟨hne,he⟩
  · simp [insertMarker]
  · simp [insertMarker]
  exact h.old he hne

theorem ext_iff : (a,b) ∈ extendImage A p c u z ↔
    (a = p ∧ b = u) ∨ (a = u ∧ b = z) ∨
    (a = u ∧ b = c ∧ (p,c) ∈ A) ∨ ((a,b) ∈ A ∧ (a,b) ≠ (p,c)) := by
  by_cases he : (p,c) ∈ A
  · simp [extendImage,splitArc,he]
    tauto
  have hne : (a,b) ∈ A → ¬(a = p ∧ b = c) := by rintro h ⟨rfl,rfl⟩; exact he h
  simp [extendImage,splitArc,he]
  tauto

private theorem lift_unique (h : Fresh G p c u z) (hs : A ⊆ G.arcs) (ht : thin A)
    (he : (a,v) ∈ extendImage A p c u z) (hf : (b,v) ∈ extendImage A p c u z) : a = b := by
  have huc := (h.sep h.dst).1
  have hsep (x y : V) (he : (x,y) ∈ A) : y ≠ u ∧ y ≠ z := h.sep (h.ends _ (hs he)).2
  rcases ext_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,hpc⟩|⟨ha,hna⟩
  · rcases ext_iff.mp hf with ⟨rfl,_⟩|⟨_,hh⟩|⟨_,hh,_⟩|⟨hh,_⟩
    · rfl
    · exact (h.distinct hh).elim
    · exact (huc hh.symm).elim
    · exact ((hsep _ _ hh).1 rfl).elim
  · rcases ext_iff.mp hf with ⟨_,hh⟩|⟨rfl,_⟩|⟨rfl,_,_⟩|⟨hh,_⟩
    · exact (h.distinct hh.symm).elim
    · rfl
    · rfl
    · exact ((hsep _ _ hh).2 rfl).elim
  · rcases ext_iff.mp hf with ⟨_,hh⟩|⟨rfl,_⟩|⟨rfl,_,_⟩|⟨hh,hn⟩
    · exact (huc hh).elim
    · rfl
    · rfl
    · exact (hn (Prod.ext (ht.parent hh hpc) rfl)).elim
  rcases ext_iff.mp hf with ⟨_,hh⟩|⟨_,hh⟩|⟨_,rfl,hpc⟩|⟨hb,_⟩
  · exact ((hsep _ _ ha).1 hh).elim
  · exact ((hsep _ _ ha).2 hh).elim
  · exact (hna (Prod.ext (ht.parent ha hpc) rfl)).elim
  · exact ht.parent ha hb

theorem lift_spanning {G : Graph} {p c u z : V} {A : Finset Arc}
    (h : Fresh G p c u z) (ha : spanning G A) :
    spanning (insertMarker G p c u z) (extendImage A p c u z) := by
  refine ⟨extend_sub h ha.1,?_,?_⟩
  · intro v
    exact card_le_one_iff.mpr fun h₁ h₂ =>
      lift_unique h ha.1 ha.2.1 (mem_pre.mp h₁) (mem_pre.mp h₂)
  intro v hv
  rcases mem_insert.mp hv with rfl|hv
  · exact (old_path_in_marked_image A p c v z G.root p (ha.2.2 _ h.src)).tail
      (mem_insert_self _ _)
  rcases mem_insert.mp hv with rfl|hv
  · exact new_marker_reachable A p c u v G.root (ha.2.2 _ h.src)
  exact old_path_in_marked_image A p c u z G.root v (ha.2.2 v hv)

end MarkedSplits
