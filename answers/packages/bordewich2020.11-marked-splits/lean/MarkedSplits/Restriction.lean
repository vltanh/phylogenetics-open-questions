module

public import MarkedSplits.Pruning

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d p q u v w z : V} {e : Arc}
variable {n : ℕ} {i : Fin 4}

theorem Fresh.split_map (h : Fresh G p c u z) (hs : A ⊆ G.arcs)
    (hp : reaches (splitArc A p c u) v w) :
    reaches A (if v = u then c else v) (if w = u then c else w) := by
  refine reaches.map (fun x => if x = u then c else x) ?_ hp
  intro x y he
  have orig (hxy : (x,y) ∈ A) :
      reaches A (if x = u then c else x) (if y = u then c else y) := by
    obtain ⟨hx,hy⟩ := h.ends _ (hs hxy)
    rw [ite_eq_right (h.sep hx).1,ite_eq_right (h.sep hy).1]
    exact reaches.one hxy
  unfold splitArc at he
  split at he
  next hpc =>
    rcases mem_insert.mp he with he|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [ite_eq_right (h.sep h.src).1,ite_eq_left rfl]
      exact reaches.one hpc
    rcases mem_insert.mp he with he|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [ite_eq_left rfl,ite_eq_right (h.sep h.dst).1]
      exact .refl
    exact orig (mem_erase.mp he).2
  exact orig he

private theorem split_desc (h : Fresh G p c u z) (hs : A ⊆ G.arcs)
    (ht : tips X ⊆ G.vertices) (hv : v ∈ G.vertices) :
    desc (splitArc A p c u) X v = desc A X v := by
  ext x
  simp only [desc,mem_filter]
  refine and_congr_right fun hx => ⟨fun hp => ?_,split_arc_preserves_path _ _ _ _ _ _⟩
  have hl : (.inl x : V) ∈ G.vertices := ht (tip_iff.mpr hx)
  simpa only [ite_eq_right (h.sep hv).1,ite_eq_right (h.sep hl).1] using h.split_map hs hp

private theorem new_empty (ht : tips X ⊆ G.vertices) (hv : v ∉ G.vertices)
    (hno : ∀ w, (v,w) ∉ A) : desc A X v = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  rcases Relation.ReflTransGen.cases_head hp with he|⟨w,he,_⟩
  · exact hv (he.symm ▸ ht (tip_iff.mpr hx))
  exact hno w he

theorem split_clades {G : Graph} {p c u z : V} {A : Finset Arc} {X : Finset ℕ}
    (h : Fresh G p c u z) (hs : A ⊆ G.arcs) (ht : tips X ⊆ G.vertices) :
    clades (insertMarker G p c u z) (splitArc A p c u) X = clades G A X := by
  ext C
  simp only [clades,mem_filter,mem_image]
  refine and_congr_left fun hd => ?_
  constructor
  · rintro ⟨v,hv,rfl⟩
    rcases mem_insert.mp hv with rfl|hv
    · by_cases he : (p,c) ∈ A
      · refine ⟨c,h.dst,?_⟩
        ext x
        simp only [desc,mem_filter]
        refine and_congr_right fun hx => ⟨fun hp => ?_,fun hp => ?_⟩
        · exact (split_arc_preserves_path A p c v c _ hp).head (by simp [splitArc,he])
        have hl : (.inl x : V) ∈ G.vertices := ht (tip_iff.mpr hx)
        simpa only [ite_true,ite_eq_right (h.sep hl).1] using h.split_map hs hp
      have hno : ∀ w, (v,w) ∉ splitArc A p c v := by
        intro w hw
        rw [splitArc,ite_eq_right he] at hw
        exact h.new₁ (h.ends _ (hs hw)).1
      have := hd.1
      rw [new_empty ht h.new₁ hno,card_empty] at this
      omega
    rcases mem_insert.mp hv with rfl|hv
    · have hno : ∀ w, (v,w) ∉ splitArc A p c u := by
        intro w hw
        have hem : (v,w) ∈ (insertMarker G p c u v).arcs :=
          extend_sub h hs (split_extension (Subset.refl A) _ _ _ _ hw)
        have hp := card_pos.mpr ⟨w,mem_post.mpr hem⟩
        exact hp.ne' h.degrees_z.2
      have := hd.1
      rw [new_empty ht h.new₂ hno,card_empty] at this
      omega
    exact ⟨v,hv,(split_desc h hs ht hv).symm⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨v,mem_insert_of_mem (mem_insert_of_mem hv),split_desc h hs ht hv⟩

theorem old_clades {P : Profile} {H : Coloured} {i : Fin 4} {A : Finset Arc}
    {p c u : V} {n : ℕ} (hc : compact P H) (h : Fresh H.G p c u (.inl n))
    (hs : H.paths i ⊆ A) (ha : spanning H.G A) :
    clades (insertMarker H.G p c u (.inl n))
      (live (extendImage A p c u (.inl n)) (insert n P.taxa)) P.taxa = P.rows i := by
  let B := extendImage A p c u (.inl n)
  have hb : spanning (insertMarker H.G p c u (.inl n)) B := lift_spanning h ha
  have hr : top B H.G.root := by
    intro w hw
    have hp := card_pos.mpr ⟨w,mem_pre.mpr (hb.1 hw)⟩
    exact hp.ne' ((h.pre_count hc.root_mem).trans hc.root_empty)
  have hdesc : desc (live B (insert n P.taxa)) P.taxa = desc (splitArc (H.paths i) p c u) P.taxa := by
    funext v
    ext x
    simp only [desc,mem_filter]
    refine and_congr_right fun hx => ⟨fun hp => ?_, fun hp => hp.mono (hc.split_live hs _ _ _ _)⟩
    have hp' := hp.mono (live_sub _ _)
    have hpath := split_arc_preserves_path _ p c u _ _ (hc.root_tip i hx)
    exact hb.2.1.suffix (split_extension hs p c u _) hr hpath hp'
  rw [← hc.row i,← split_clades h (hc.sub i) hc.tip_mem]
  exact congrArg (fun f => ((insertMarker H.G p c u (.inl n)).vertices.image f).filter
    fun C => 2 ≤ C.card ∧ C ≠ P.taxa) hdesc

end MarkedSplits
