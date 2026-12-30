module

public import MarkedSplits.Hull
public import MarkedSplits.Laminar

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d u v w : V} {e : Arc}

theorem compact.cut_top (hc : compact P H) (hv : v ∈ H.G.vertices) :
    ∃ u ∈ H.G.vertices, top (kept H.G) u ∧ reaches (kept H.G) u v := by
  obtain ⟨t,ht⟩ := hc.acyclic
  let R := H.G.vertices.filter fun z => reaches (kept H.G) z v
  have hm : v ∈ R := mem_filter.mpr ⟨hv,.refl⟩
  obtain ⟨z,hz,hmin⟩ := R.exists_min_image t ⟨v,hm⟩
  obtain ⟨hmem,hz⟩ := mem_filter.mp hz
  refine ⟨z,hmem,?_,hz⟩
  intro u hu
  have he := kept_sub _ hu
  have h' : u ∈ R := mem_filter.mpr ⟨(hc.ends _ he).1,hz.head hu⟩
  exact (ht _ he).not_ge (hmin u h')

private theorem top_forced (hc : compact P H) (ht : top (kept H.G) u)
    (hz : reaches (kept H.G) v w) (i : Fin 4) (hu : reaches (H.paths i) u w) :
    reaches (H.paths i) u v := by
  induction hz with
  | refl => exact hu
  | @tail x y hx he ih =>
    rcases Relation.ReflTransGen.cases_tail hu with rfl|⟨z,hz,hf⟩
    · exact (ht x he).elim
    obtain ⟨ha,hdeg⟩ := mem_filter.mp he
    obtain rfl := card_le_one_iff.mp hdeg (mem_pre.mpr ha) (mem_pre.mpr (hc.sub i hf))
    exact ih hz

theorem compact.cut_label (hc : compact P H) (ha : a ∈ labels P.taxa) (hv : v ≠ H.G.root) :
    a ∈ tips (desc (H.paths 0) P.taxa v) ↔ reaches (H.paths 0) v (labelVertex H.G a) := by
  rcases mem_insert.mp ha with rfl|ha
  · constructor
    · simp [plant,tips]
    intro h
    have hr : top (H.paths 0) H.G.root := fun u hu => hc.no_root (hc.sub 0 hu) rfl
    exact (hv (h.eq_of_top hr)).elim
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  simp [desc,hx,labelVertex]

theorem compact.cuts_valid (hc : compact P H) : cuts H P.taxa ⊆ tests P := by
  intro C hC
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hC
  let D := desc (H.paths 0) P.taxa v
  change tips D ∈ tests P
  have hsub : D ⊆ P.taxa := filter_subset _ _
  by_cases h₀ : D.card = 0
  · have hd : tips D = ∅ := by simp [card_eq_zero.mp h₀,tips]
    rw [hd]
    exact mem_insert_self _ _
  by_cases h₁ : D = P.taxa
  · rw [h₁]
    exact mem_insert_of_mem (mem_insert_self _ _)
  apply mem_insert_of_mem
  apply mem_insert_of_mem
  apply mem_union.mpr
  by_cases h₂ : D.card = 1
  · obtain ⟨x,hx⟩ := card_eq_one.mp h₂
    have hm : x ∈ P.taxa := hsub (hx.symm ▸ mem_singleton_self x)
    exact .inr (mem_image.mpr ⟨.inl x, tip_iff.mpr hm, by simp [hx,tips]⟩)
  have hr : D ∈ P.rows 0 := by
    rw [← hc.row 0]
    exact mem_filter.mpr ⟨mem_image.mpr ⟨v,(mem_filter.mp hv).1,rfl⟩,by omega,h₁⟩
  exact .inl (mem_image.mpr ⟨D,hr,rfl⟩)

private theorem cut_reaches (hc : compact P H) (ha : a ∈ labels P.taxa)
    (hb : b ∈ labels P.taxa) (h : sameSide (cuts H P.taxa) a b)
    (hv : v ∈ H.G.vertices) (ht : top (kept H.G) v)
    (hz : reaches (kept H.G) v (labelVertex H.G a)) :
    reaches (H.paths 0) v (labelVertex H.G b) := by
  by_cases he : v = H.G.root
  · subst v
    exact hc.root_label hb 0
  have hm : v ∈ tops H.G := mem_filter.mpr ⟨hv, he, ht⟩
  have htest : tips (desc (H.paths 0) P.taxa v) ∈ cuts H P.taxa := mem_image_of_mem _ hm
  exact (hc.cut_label hb he).mp ((h _ htest).mp
    ((hc.cut_label ha he).mpr ((hc.retained ha hz).2.2 0).1))

theorem cut_characterization {P : Profile} {H : Coloured} {a b : V}
    (hc : compact P H) (ha : a ∈ labels P.taxa) (hb : b ∈ labels P.taxa) :
    undirected (kept H.G) (labelVertex H.G a) (labelVertex H.G b) ↔
      sameSide (cuts H P.taxa) a b := by
  constructor
  · intro h C hC
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hC
    obtain ⟨_,hne,ht⟩ := mem_filter.mp hv
    obtain ⟨z,hza,hzb⟩ := (kept_thin _).crown h
    rw [hc.cut_label ha hne,hc.cut_label hb hne]
    exact ⟨fun h => (top_forced hc ht hza 0 h).trans ((hc.retained hb hzb).2.2 0).1,
      fun h => (top_forced hc ht hzb 0 h).trans ((hc.retained ha hza).2.2 0).1⟩
  intro h
  obtain ⟨u,hu,htu,hua⟩ := hc.cut_top (hc.label_mem ha)
  obtain ⟨v,hv,htv,hvb⟩ := hc.cut_top (hc.label_mem hb)
  have hub := cut_reaches hc ha hb h hu htu hua
  have hva := cut_reaches hc hb ha (fun _ hC => (h _ hC).symm) hv htv hvb
  have huv := (top_forced hc htu hvb 0 hub).mono (hc.sub 0)
  have hvu := (top_forced hc htv hua 0 hva).mono (hc.sub 0)
  obtain rfl := huv.antisymm hc.acyclic hvu
  exact hua.und.symm.trans hvb.und

theorem deletion_bound {P : Profile} {H : Coloured} (hc : compact P H) :
    (deletionForest H P.taxa).card ≤ rank H.G + 1 := by
  let R := H.G.vertices.filter fun v => 2 ≤ (pre H.G.arcs v).card
  let B (u : V) := (labels P.taxa).filter fun a => reaches (kept H.G) u (labelVertex H.G a)
  have hsub : deletionForest H P.taxa ⊆ (insert H.G.root R).image B := by
    intro C hC
    obtain ⟨a,ha,rfl⟩ := mem_deletion.mp hC
    obtain ⟨u,hu,ht,hz⟩ := hc.cut_top (hc.label_mem ha)
    have hmem : u ∈ insert H.G.root R := by
      by_cases hr : u = H.G.root
      · exact mem_insert.mpr (.inl hr)
      have hp := (hc.degree hu).1
      rw [ite_eq_right hr] at hp
      obtain ⟨p,hp'⟩ := card_pos.mp hp
      have hlarge : 2 ≤ (pre H.G.arcs u).card := by
        by_contra hn
        exact ht p (mem_filter.mpr ⟨mem_pre.mp hp', Nat.le_of_not_gt hn⟩)
      exact mem_insert_of_mem (mem_filter.mpr ⟨hu,hlarge⟩)
    refine mem_image.mpr ⟨u,hmem,?_⟩
    ext b
    rw [mem_block]
    simp only [B,mem_filter]
    constructor
    · exact fun h => ⟨h.1, hz.und.symm.trans h.2.und⟩
    rintro ⟨hb,hab⟩
    obtain ⟨z,hzu,hzb⟩ := (kept_thin _).crown (hz.und.trans hab)
    obtain rfl := hzu.eq_of_top ht
    exact ⟨hb,hzb⟩
  have hr : R.card ≤ rank H.G := reticulations_bounded_by_rank H.G hc.root_mem
    (fun e he => (hc.ends _ he).2) hc.root_empty fun v hv hne => by
      have hp := (hc.degree hv).1
      rwa [ite_eq_right hne] at hp
  exact (card_le_card hsub).trans (card_image_le.trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right hr 1)))

end MarkedSplits
