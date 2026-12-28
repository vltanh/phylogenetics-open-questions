module

public import MarkedSplits.Paths
public import MarkedSplits.Model

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d u v w : V} {e : Arc}

theorem reaches.one (he : (u,v) ∈ A) : reaches A u v := Relation.ReflTransGen.single he

theorem reaches.und (ha : reaches A a b) : undirected A a b := by
  induction ha with
  | refl => exact .refl
  | tail _ he ih => exact Relation.ReflTransGen.tail ih (.inl he)

theorem undirected.symm (ha : undirected A a b) : undirected A b a := by
  induction ha with
  | refl => exact .refl
  | tail _ he ih => exact Relation.ReflTransGen.head (Or.symm he) ih

theorem undirected.trans (ha : undirected A a b) (hb : undirected A b c) :
    undirected A a c := Relation.ReflTransGen.trans ha hb

theorem thin.parent (h : thin A) (he : (a,b) ∈ A) (hf : (c,b) ∈ A) : a = c :=
  card_le_one_iff.mp (h _) (mem_pre.mpr he) (mem_pre.mpr hf)

theorem thin.comparable (h : thin A) (ha : reaches A a d) (hb : reaches A b d) :
    reaches A a b ∨ reaches A b a := by
  induction ha with
  | refl => exact .inr hb
  | @tail x y hx he ih =>
    rcases Relation.ReflTransGen.cases_tail hb with rfl|⟨z,hz,hf⟩
    · exact .inl (Relation.ReflTransGen.tail hx he)
    obtain rfl := h.parent he hf
    exact ih hz

theorem thin.crown (h : thin A) (hab : undirected A a b) :
    ∃ z, reaches A z a ∧ reaches A z b := by
  induction hab with
  | refl => exact ⟨_,.refl,.refl⟩
  | @tail x y _ he ih =>
    obtain ⟨z,ha,hx⟩ := ih
    rcases he with he|he
    · exact ⟨z,ha,hx.tail he⟩
    rcases Relation.ReflTransGen.cases_tail hx with rfl|⟨u,hu,hf⟩
    · exact ⟨y,ha.head he,.refl⟩
    obtain rfl := h.parent he hf
    exact ⟨z,ha,hu⟩

theorem reaches.eq_of_top (h : reaches A a b) (hb : top A b) : a = b := by
  rcases Relation.ReflTransGen.cases_tail h with he|⟨c,_,he⟩
  · exact he.symm
  · exact (hb c he).elim

theorem reaches.antisymm (ht : ∃ t : V → ℕ, ∀ e ∈ A, t e.1 < t e.2)
    (ha : reaches A a b) (hb : reaches A b a) : a = b := by
  obtain ⟨t,ht⟩ := ht
  rcases Relation.ReflTransGen.cases_tail hb with he|⟨c,hc,he⟩
  · exact he
  · exact (lt_irrefl (t c) ((ht _ he).trans_le ((ha.trans hc).le ht))).elim

theorem kept_sub (G : Graph) : kept G ⊆ G.arcs := filter_subset _ _

theorem kept_thin (G : Graph) : thin (kept G) := by
  intro v
  refine card_le_one_iff.mpr ?_
  intro a b ha hb
  obtain ⟨ha,hdeg⟩ := mem_filter.mp (mem_pre.mp ha)
  exact card_le_one_iff.mp hdeg (mem_pre.mpr ha) (pre_mono (kept_sub G) v hb)

theorem compact.label_mem (hc : compact P H) (ha : a ∈ labels P.taxa) :
    labelVertex H.G a ∈ H.G.vertices := by
  rcases mem_insert.mp ha with rfl|ha
  · exact hc.root_mem
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact hc.tip_mem (mem_image_of_mem _ hx)

theorem compact.root_label (hc : compact P H) (ha : a ∈ labels P.taxa) (i : Fin 4) :
    reaches (H.paths i) H.G.root (labelVertex H.G a) := by
  rcases mem_insert.mp ha with rfl|ha
  · exact .refl
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact hc.root_tip i hx

theorem compact.visible_label (hc : compact P H) (ha : a ∈ labels P.taxa) :
    labelVertex H.G a ∉ hidden H := by
  intro hh
  have hd := (hc.degree (hc.label_mem ha)).2
  have htwo := (mem_filter.mp hh).2.1
  rcases mem_insert.mp ha with rfl|ha
  · simp [plant,labelVertex] at hd htwo
    omega
  have hm : labelVertex H.G a ∈ tips P.taxa := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ hx
  rw [ite_eq_left hm] at hd
  split at hd <;> omega

theorem compact.visible_shared (hc : compact P H) (ha : ∀ i, (u,v) ∈ H.paths i) :
    u ∉ hidden H := by
  intro hh
  have hm := (mem_filter.mp hh).2.1
  obtain ⟨w,hw,hne⟩ := exists_mem_ne (show 1 < (post H.G.arcs u).card by omega) v
  obtain ⟨i,hi⟩ := hc.used (mem_post.mp hw)
  exact shared_arc_excludes_hidden _ _ _ _ i ha hi hne.symm hh

theorem compact.forced (hc : compact P H) (he : (u,v) ∈ kept H.G) (i : Fin 4)
    (hv : reaches (H.paths i) H.G.root v) : (u,v) ∈ H.paths i := by
  obtain ⟨hm,hdeg⟩ := mem_filter.mp he
  obtain ⟨z,_,hz⟩ := hv.incoming (hc.no_root hm)
  obtain rfl := card_le_one_iff.mp hdeg (mem_pre.mpr hm) (mem_pre.mpr (hc.sub i hz))
  exact hz

theorem compact.retained (hc : compact P H) {z : V} (ha : a ∈ labels P.taxa)
    (hz : reaches (kept H.G) z (labelVertex H.G a)) :
    (∀ i, reaches (H.paths i) H.G.root z) ∧
    z ∉ hidden H ∧
    ∀ i, reaches (H.paths i) z (labelVertex H.G a) ∧
      ∀ v ∈ hidden H, reaches (avoid (H.paths i) v) z (labelVertex H.G a) := by
  induction hz using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨hc.root_label ha,hc.visible_label ha,fun _ => ⟨.refl,fun _ _ => .refl⟩⟩
  | @head u w he _ ih =>
    have hs : ∀ i, (u,w) ∈ H.paths i := fun i => hc.forced he i (ih.1 i)
    have hu := hc.visible_shared hs
    refine ⟨fun i => (hc.image i (hs i)).2.1,hu,fun i => ⟨(ih.2.2 i).1.head (hs i),?_⟩⟩
    intro v hv
    exact ((ih.2.2 i).2 v hv).head (mem_filter.mpr
      ⟨hs i, Ne.symm (ne_of_mem_of_not_mem hv hu), Ne.symm (ne_of_mem_of_not_mem hv ih.2.1)⟩)

theorem mem_deletion {C : Finset V} : C ∈ deletionForest H X ↔
    ∃ a ∈ labels X, block H.G X a = C := mem_image

theorem mem_block : b ∈ block G X a ↔
    b ∈ labels X ∧ undirected (kept G) (labelVertex G a) (labelVertex G b) := mem_filter

theorem block_rel {C : Finset V} (hC : C ∈ deletionForest H X) (ha : a ∈ C)
    (hb : b ∈ C) :
    a ∈ labels X ∧ b ∈ labels X ∧ undirected (kept H.G) (labelVertex H.G a) (labelVertex H.G b) := by
  obtain ⟨c,_,rfl⟩ := mem_deletion.mp hC
  obtain ⟨ha,ha'⟩ := mem_block.mp ha
  obtain ⟨hb,hb'⟩ := mem_block.mp hb
  exact ⟨ha,hb,ha'.symm.trans hb'⟩

theorem hidden_off_hull {P : Profile} {H : Coloured} {v : V} {C : Finset V} (i : Fin 4)
    (hc : compact P H) (hv : v ∈ hidden H) (hC : C ∈ deletionForest H P.taxa) :
    ¬ onHull H.G (H.paths i) C v := by
  rintro ⟨a,ha,ha'|⟨b,hb,hb'⟩⟩
  · exact hc.visible_label (block_rel hC ha ha).1 (ha'.symm ▸ hv)
  obtain ⟨ha,hb,hab⟩ := block_rel hC ha hb
  obtain ⟨z,hza,hzb⟩ := (kept_thin _).crown hab
  have h₁ := ((hc.retained ha hza).2.2 i).2 v hv
  have h₂ := ((hc.retained hb hzb).2.2 i).2 v hv
  exact hb' (h₁.und.symm.trans h₂.und)

theorem outside_hull {P : Profile} {H : Coloured} {v : V} {C : Finset V} (i : Fin 4)
    (_hp : good P) (hc : compact P H) (hv : v ∈ hidden H)
    (_hi : (post (H.paths i) v).Nonempty) (hC : C ∈ deletionForest H P.taxa) :
    ¬ onHull H.G (H.paths i) C v := by
  exact hidden_off_hull i hc hv hC

end MarkedSplits
