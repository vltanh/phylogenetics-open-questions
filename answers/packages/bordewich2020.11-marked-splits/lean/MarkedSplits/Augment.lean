module

public import MarkedSplits.Cuts

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d u v w : V} {e : Arc}
variable {F T : Forest} {R : Finset V}

private theorem rep_block (hf : restrictForest (deletionForest J Q.taxa) P.taxa = F)
    (ha : a ∈ labels Q.taxa) :
    representative F a ∈ reps P Q F ∧ representative F a ∈ block J.G Q.taxa a := by
  unfold representative
  split
  next hex =>
    let C := hex.choose
    have hc : C ∈ F := hex.choose_spec.1
    have haC : a ∈ C := hex.choose_spec.2
    have hp : pick C ∈ C := by
      have hn : C.Nonempty := ⟨a,haC⟩
      simp only [pick,dite_eq_left hn]
      exact hn.choose_spec
    refine ⟨mem_union.mpr (.inl (mem_image_of_mem _ hc)),?_⟩
    let p := pick C
    have hp' : p ∈ C := hp
    rw [← hf] at hc
    obtain ⟨D,hD,hCD⟩ := mem_image.mp (mem_filter.mp hc).1
    rw [← hCD] at haC hp'
    have hb := block_rel hD (mem_inter.mp haC).1 (mem_inter.mp hp').1
    exact mem_block.mpr hb.2
  next hem =>
    have hn : a ∉ labels P.taxa := by
      intro hm
      let D := block J.G Q.taxa a
      have hm' : a ∈ D ∩ labels P.taxa :=
        mem_inter.mpr ⟨mem_block.mpr ⟨ha,.refl⟩,hm⟩
      apply hem
      refine ⟨D ∩ labels P.taxa,?_,hm'⟩
      rw [← hf]
      exact mem_filter.mpr ⟨mem_image.mpr ⟨D,mem_deletion.mpr ⟨a,ha,rfl⟩,rfl⟩,a,hm'⟩
    refine ⟨mem_union.mpr (.inr ?_),mem_block.mpr ⟨ha,.refl⟩⟩
    rcases mem_insert.mp ha with he|ht
    · exact (hn (mem_insert.mpr (.inl he))).elim
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact tip_iff.mpr (mem_sdiff.mpr ⟨hx,fun hy => hn (mem_insert_of_mem (tip_iff.mpr hy))⟩)

private theorem same_project (ha : a ∈ R) (hb : b ∈ R) :
    sameSide (project T R) a b ↔ sameSide T a b := by
  constructor
  · intro h C hC
    have hi : C ∩ R ∈ project T R := mem_image_of_mem (· ∩ R) hC
    simpa [ha,hb] using h _ hi
  intro h C hC
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hC
  simpa [ha,hb] using h _ hD

theorem recover_forest {P Q : Profile} {J : Coloured} {F : Forest}
    (hc : compact Q J) (hf : restrictForest (deletionForest J Q.taxa) P.taxa = F) :
    reconstruct Q.taxa F (project (cuts J Q.taxa) (reps P Q F)) = deletionForest J Q.taxa := by
  change (labels Q.taxa).image _ = (labels Q.taxa).image (block J.G Q.taxa)
  apply Finset.image_congr
  intro a ha
  obtain ⟨hRa,ha'⟩ := rep_block hf ha
  obtain ⟨ha',ha''⟩ := mem_block.mp ha'
  ext b
  rw [mem_filter,mem_block]
  refine and_congr_right fun hb => ?_
  obtain ⟨hRb,hb'⟩ := rep_block hf hb
  obtain ⟨hb',hb''⟩ := mem_block.mp hb'
  rw [same_project hRa hRb, ← cut_characterization hc ha' hb']
  exact ⟨fun h => (ha''.trans h).trans hb''.symm,
    fun h => (ha''.symm.trans h).trans hb''⟩

theorem augmented_complete {P Q : Profile} {J : Coloured} {F : Forest}
    (hc : compact Q J) (hf : restrictForest (deletionForest J Q.taxa) P.taxa = F) :
    deletionForest J Q.taxa ∈ candidates P Q F := by
  refine mem_image.mpr ⟨_,mem_powerset.mpr ?_,recover_forest hc hf⟩
  exact image_mono _ hc.cuts_valid

theorem augmented_forest_list :
    ∃ c : ℕ, ∀ (P Q : Profile) (F : Forest) (k j : ℕ), good P → good Q →
    P.taxa ⊆ Q.taxa → (Q.taxa \ P.taxa).card = j → F.card ≤ k+1 →
    ∃ L : Finset Forest, L.card ≤ 2^(c*(k+j+1)) ∧
      ∀ J, compact Q J → agrees P Q J → rank J.G ≤ k →
        restrictForest (deletionForest J Q.taxa) P.taxa = F → deletionForest J Q.taxa ∈ L := by
  refine ⟨3,?_⟩
  intro P Q F k j _ hq _ hj hf
  refine ⟨candidates P Q F, (candidates_bound P Q F hq).trans ?_,?_⟩
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  exact fun _ hc _ _ hres => augmented_complete hc hres

end MarkedSplits
