module

public import MarkedSplits.Restriction

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d p q u v w z : V} {e : Arc}
variable {n : ℕ} {T : Fin 4 → Finset Arc}

@[simp] theorem marker_tips (n : ℕ) (X : Finset ℕ) : tips (insert n X) = insert (.inl n) (tips X) :=
  image_insert _ _ _

private theorem marker_degree (hc : compact P H) (h : Fresh H.G p c u (.inl n))
    (v : V) (hv : v ∈ (insertMarker H.G p c u (.inl n)).vertices) :
    (if v = H.G.root then (pre (insertMarker H.G p c u (.inl n)).arcs v).card = 0
      else 1 ≤ (pre (insertMarker H.G p c u (.inl n)).arcs v).card) ∧
    (post (insertMarker H.G p c u (.inl n)).arcs v).card =
      (if v = H.G.root then 1 else if v ∈ tips (insert n P.taxa) then 0 else 2) := by
  obtain ⟨hru,hrz⟩ := h.sep hc.root_mem
  rcases mem_insert.mp hv with rfl|hv
  · have ht : v ∉ tips P.taxa := fun ht => h.new₁ (hc.tip_mem ht)
    simp [hru.symm,h.degrees_u,h.distinct,ht]
  rcases mem_insert.mp hv with rfl|hv
  · simp [hrz.symm,h.degrees_z]
  rw [h.pre_count hv,h.post_count hv]
  simp only [marker_tips,mem_insert,(h.sep hv).2,false_or]
  exact hc.degree hv

theorem split_other (he : (a,b) ∈ A) (hn : (a,b) ≠ (p,c)) :
    (a,b) ∈ splitArc A p c u := by
  unfold splitArc
  split
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hn,he⟩))
  exact he

theorem step_used (hc : compact P H) (h : Fresh H.G p c u (.inl n))
    (ht : ∀ i, H.paths i ⊆ T i) (he : e ∈ (markerStep H P.taxa p c u n T).G.arcs) :
    ∃ i, e ∈ (markerStep H P.taxa p c u n T).paths i := by
  simp only [markerStep,insertMarker,mem_insert,mem_erase] at he
  rcases he with rfl|rfl|rfl|⟨hne,he⟩
  · exact ⟨0,(marker_stem _ _ _ _ _ _).1⟩
  · obtain ⟨i,hi⟩ := hc.used h.arc
    exact ⟨i,hc.split_live (ht i) p c u n (by simp [splitArc,hi])⟩
  · exact ⟨0,(marker_stem _ _ _ _ _ _).2⟩
  obtain ⟨i,hi⟩ := hc.used he
  exact ⟨i,hc.split_live (ht i) p c u n (split_other hi hne)⟩

theorem step_compact {P : Profile} {H : Coloured} {p c u : V} {n : ℕ}
    {T : Fin 4 → Finset Arc} (hc : compact P H) (h : Fresh H.G p c u (.inl n))
    (ht : ∀ i, H.paths i ⊆ T i ∧ spanning H.G (T i)) :
    let J := markerStep H P.taxa p c u n T
    compact (recording (insert n P.taxa) J) J := by
  let J := markerStep H P.taxa p c u n T
  have htips : tips (insert n P.taxa) ⊆ J.G.vertices := by
    rw [marker_tips]
    exact (insert_subset_insert _ hc.tip_mem).trans (subset_insert _ _)
  refine ⟨mem_insert_of_mem (mem_insert_of_mem hc.root_mem),?_,htips,h.endpoints,?_,
    marker_degree hc h,fun _ he => step_used hc h (fun i => (ht i).1) he,?_⟩
  · change H.G.root ∉ tips (insert n P.taxa)
    simp [hc.not_tip,(h.sep hc.root_mem).2]
  · obtain ⟨t,ht'⟩ := hc.acyclic
    exact marker_acyclic _ _ _ _ _ h.arc h.ends h.new₁ h.new₂ h.distinct t ht'
  intro i
  have hs := lift_spanning h (ht i).2
  refine ⟨(live_sub _ _).trans hs.1,?_,fun _ he => hs.support h.endpoints he,rfl⟩
  intro x hx
  exact live_tip (hs.2.2 _ (htips (tip_iff.mpr hx))) hx

theorem step_agrees {P : Profile} {H : Coloured} {p c u : V} {n : ℕ}
    {T : Fin 4 → Finset Arc} (hc : compact P H) (h : Fresh H.G p c u (.inl n))
    (ht : ∀ i, H.paths i ⊆ T i ∧ spanning H.G (T i)) :
    let J := markerStep H P.taxa p c u n T
    agrees P (recording (insert n P.taxa) J) J :=
  ⟨subset_insert _ _,fun i => old_clades hc h (ht i).1 (ht i).2⟩

theorem two_posts (ha : (v,a) ∈ A) (hb : (v,b) ∈ A) (hne : a ≠ b) :
    2 ≤ (post A v).card := by
  by_contra hn
  exact hne (card_le_one_iff.mp (Nat.le_of_not_gt hn) (mem_post.mpr ha) (mem_post.mpr hb))

theorem step_hidden {P : Profile} {H : Coloured} {p c u : V} {n : ℕ}
    {T : Fin 4 → Finset Arc} (hc : compact P H) (h : Fresh H.G p c u (.inl n))
    (hp : (post H.G.arcs p).card = 2) (ht : ∀ i, H.paths i ⊆ T i) :
    hidden (markerStep H P.taxa p c u n T) ⊆ (hidden H).erase p := by
  let J := markerStep H P.taxa p c u n T
  intro v hv
  obtain ⟨hm,hdeg,hn⟩ := mem_filter.mp hv
  have stem (i : Fin 4) : (p,u) ∈ J.paths i ∧ (u,.inl n) ∈ J.paths i :=
    marker_stem _ _ _ _ _ _
  have sub (i : Fin 4) : splitArc (H.paths i) p c u ⊆ J.paths i :=
    hc.split_live (ht i) p c u n
  have hp' : v ≠ p := by
    rintro rfl
    obtain ⟨w,hw,hne⟩ := exists_mem_ne (show 1 < (post H.G.arcs v).card by omega) c
    obtain ⟨i,hi⟩ := hc.used (mem_post.mp hw)
    have he := sub i (split_other hi (fun he => hne (Prod.mk.inj he).2))
    exact (hn i).not_ge (two_posts he (stem i).1 (h.sep (hc.ends _ (mem_post.mp hw)).2).1)
  refine mem_erase.mpr ⟨hp',?_⟩
  rcases mem_insert.mp hm with rfl|hm
  · obtain ⟨i,hi⟩ := hc.used h.arc
    have he : (v,c) ∈ J.paths i := sub i (by simp [splitArc,hi])
    exact ((hn i).not_ge (two_posts he (stem i).2 (h.sep h.dst).2)).elim
  rcases mem_insert.mp hm with rfl|hm
  · exact ((by decide : 0 ≠ 2) (h.degrees_z.2.symm.trans hdeg)).elim
  refine mem_filter.mpr ⟨hm,(h.post_count hm).symm.trans hdeg,fun i => ?_⟩
  refine lt_of_le_of_lt (card_le_card ?_) (hn i)
  intro w hw
  exact mem_post.mpr (sub i (split_other (mem_post.mp hw) (fun he => hp' (Prod.mk.inj he).1)))

end MarkedSplits
