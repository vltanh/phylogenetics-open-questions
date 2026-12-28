module

public import MarkedSplits.Insert

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d p q u v w z : V} {e : Arc}

theorem undirected.map (f : V → V) (hm : ∀ x y, (x,y) ∈ A → undirected B (f x) (f y))
    (h : undirected A a b) : undirected B (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    rcases he with he|he
    · exact ih.trans (hm _ _ he)
    exact ih.trans (hm _ _ he).symm

theorem Fresh.block_link (h : Fresh G p c u z) (ha : a ∈ G.vertices) (hb : b ∈ G.vertices) :
    undirected (kept (insertMarker G p c u z)) a b ↔ undirected (kept G) a b := by
  let f (x : V) := if x = u ∨ x = z then p else x
  have orig {x : V} (hx : x ∈ G.vertices) : f x = x := by simp [f,(h.sep hx).1,(h.sep hx).2]
  have forward (x y : V) (he : (x,y) ∈ kept (insertMarker G p c u z)) :
      undirected (kept G) (f x) (f y) := by
    obtain ⟨he,hd⟩ := mem_filter.mp he
    change (pre (insertMarker G p c u z).arcs y).card ≤ 1 at hd
    simp only [insertMarker,mem_insert,mem_erase,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,he⟩
    · rw [orig h.src,show f _ = x by simp [f]]
      exact .refl
    · rw [orig h.dst,show f x = p by simp [f]]
      rw [h.pre_count h.dst] at hd
      exact (reaches.one (mem_filter.mpr ⟨h.arc,hd⟩)).und
    · simp only [f,true_or,ite_true,or_true]
      exact .refl
    obtain ⟨hx,hy⟩ := h.ends _ he
    rw [orig hx,orig hy]
    rw [h.pre_count hy] at hd
    exact (reaches.one (mem_filter.mpr ⟨he,hd⟩)).und
  constructor
  · intro hab
    simpa [orig ha,orig hb] using hab.map f forward
  refine undirected.map id ?_
  intro x y he
  obtain ⟨he,hd⟩ := mem_filter.mp he
  have hd' : (pre (insertMarker G p c u z).arcs y).card ≤ 1 :=
    (h.pre_count (h.ends _ he).2).trans_le hd
  by_cases heq : (x,y) = (p,c)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    have h₁ : (x,u) ∈ kept (insertMarker G x y u z) :=
      mem_filter.mpr ⟨by simp [insertMarker], h.degrees_u.1.le⟩
    have h₂ : (u,y) ∈ kept (insertMarker G x y u z) :=
      mem_filter.mpr ⟨by simp [insertMarker],hd'⟩
    exact ((reaches.one h₁).tail h₂).und
  exact (reaches.one (mem_filter.mpr ⟨h.old he heq,hd'⟩)).und

theorem block_eq (h : undirected (kept G) (labelVertex G a) (labelVertex G b)) :
    block G X a = block G X b := by
  ext c
  rw [mem_block,mem_block]
  exact and_congr_right fun _ => ⟨fun h' => h.symm.trans h',fun h' => h.trans h'⟩

theorem labels_mono (h : X ⊆ Y) : labels X ⊆ labels Y :=
  insert_subset_insert _ (tips_subset h)

theorem restrict_blocks (hx : X ⊆ Y) (H : Coloured) :
    restrictForest (deletionForest H Y) X =
      (labels X).image fun a => block H.G Y a ∩ labels X := by
  ext C
  constructor
  · intro h
    obtain ⟨hC,hn⟩ := mem_filter.mp h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hC
    obtain ⟨a,_,rfl⟩ := mem_deletion.mp hB
    obtain ⟨b,hb⟩ := hn
    obtain ⟨hb,hb'⟩ := mem_inter.mp hb
    refine mem_image.mpr ⟨b,hb',?_⟩
    rw [block_eq (mem_block.mp hb).2]
    rfl
  intro h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  have ha' := labels_mono hx ha
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_deletion.mpr ⟨a,ha',rfl⟩,rfl⟩,
    a,mem_inter.mpr ⟨mem_block.mpr ⟨ha',.refl⟩,ha⟩⟩

theorem insert_forest {P : Profile} {H J : Coloured} {p c u z : V} {Y : Finset ℕ}
    (hc : compact P H) (h : Fresh H.G p c u z)
    (hG : J.G = insertMarker H.G p c u z) (hx : P.taxa ⊆ Y) :
    restrictForest (deletionForest J Y) P.taxa = deletionForest H P.taxa := by
  rw [restrict_blocks hx J, hG]
  apply image_congr
  intro a ha
  ext b
  change _ ↔ b ∈ block H.G P.taxa a
  rw [mem_inter,mem_block,mem_block]
  by_cases hb : b ∈ labels P.taxa
  · have hu : ∀ x, labelVertex (insertMarker H.G p c u z) x = labelVertex H.G x := by
      intro x; cases x <;> rfl
    rw [hu,hu,h.block_link (hc.label_mem ha) (hc.label_mem hb)]
    simp [hb,labels_mono hx hb]
  simp [hb]

theorem restrict_trans (hx : X ⊆ Y) (F : Forest) :
    restrictForest (restrictForest F Y) X = restrictForest F X := by
  have hxy : labels Y ∩ labels X = labels X := inter_eq_right.mpr (labels_mono hx)
  change insert plant (tips Y) ∩ insert plant (tips X) = _ at hxy
  ext C
  simp only [restrictForest,mem_filter,mem_image]
  refine and_congr_left fun hn => ?_
  constructor
  · rintro ⟨D,⟨⟨E,hE,rfl⟩,_⟩,rfl⟩
    refine ⟨E,hE,?_⟩
    rw [inter_assoc,hxy]
    rfl
  rintro ⟨D,hD,rfl⟩
  refine ⟨D ∩ labels Y,⟨⟨D,hD,rfl⟩,?_⟩,?_⟩
  · obtain ⟨a,ha⟩ := hn
    exact ⟨a,mem_inter.mpr ⟨(mem_inter.mp ha).1,labels_mono hx (mem_inter.mp ha).2⟩⟩
  · unfold labels
    rw [inter_assoc,hxy]
    rfl

theorem clades_project (G : Graph) (A : Finset Arc) (hx : X ⊆ Y) :
    clades G A X = ((clades G A Y).image (· ∩ X)).filter fun C => 2 ≤ C.card ∧ C ≠ X := by
  have hdesc (v : V) : desc A Y v ∩ X = desc A X v := by
    ext x
    simp only [desc,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hx h.1,h.2⟩,h.1⟩⟩
  ext C
  simp only [clades,mem_filter,mem_image]
  refine and_congr_left fun h => ?_
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨desc A Y v,⟨⟨v,hv,rfl⟩,?_,?_⟩,hdesc v⟩
    · exact h.1.trans (card_le_card (by rw [← hdesc v];exact inter_subset_left))
    intro he
    exact h.2 ((hdesc v).symm.trans (by rw [he,inter_eq_right.mpr hx]))
  rintro ⟨D,⟨⟨v,hv,rfl⟩,_⟩,rfl⟩
  exact ⟨v,hv,(hdesc v).symm⟩

theorem agrees.trans {R : Profile} (ha : agrees P Q H) (hb : agrees Q R J)
    (hc : compact Q H) : agrees P R J := by
  refine ⟨ha.1.trans hb.1,fun i => ?_⟩
  rw [← ha.2 i, clades_project _ _ ha.1, clades_project H.G _ ha.1,hb.2 i,hc.row i]

end MarkedSplits
