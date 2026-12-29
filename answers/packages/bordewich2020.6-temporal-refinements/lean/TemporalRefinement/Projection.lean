module

public import TemporalRefinement.Rows

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}


def Projects (P Q : Profile) (f : ℕ → ℕ) : Prop :=
  P.taxa.image f = Q.taxa ∧ ∀ u ∈ Q.rows, ∃ t ∈ P.rows,
    ∀ B ∈ u, ∃ A ∈ t, ∀ i ∈ P.taxa, f i ∈ B ↔ i ∈ A

variable {f : ℕ → ℕ}

theorem Projects.restrict_to {R : Profile} (h : Projects P Q f) (hr : good R)
    (hs : (P.taxa.erase x).image f = R.taxa)
    (hp : ∀ u ∈ R.rows, ∃ v ∈ Q.rows, ∀ B ∈ u, ∃ C ∈ v,
      ∀ i ∈ R.taxa, i ∈ B ↔ i ∈ C) :
    Projects (restrict P x) R f := by
  refine ⟨hs,?_⟩
  intro u hu
  obtain ⟨v,hv,huv⟩ := hp u hu
  obtain ⟨t,ht,hvt⟩ := h.2 v hv
  refine ⟨_,restrict_mem.mpr ⟨_,ht,rfl⟩,?_⟩
  intro B hB
  obtain ⟨C,hC,hbc⟩ := huv B hB
  obtain ⟨A,hA,hca⟩ := hvt C hC
  have hz (i : ℕ) (hi : i ∈ P.taxa.erase x) : f i ∈ B ↔ i ∈ A.erase x := by
    obtain ⟨hne,hin⟩ := mem_erase.mp hi
    have hfi : f i ∈ R.taxa := hs ▸ mem_image_of_mem f hi
    rw [hbc (f i) hfi,hca i hin,mem_erase,and_iff_right hne]
  refine ⟨_,prune_mem.mpr ⟨⟨_,hA,rfl⟩,?_,?_⟩,hz⟩
  · have hc := (hr.2.2 u hu).1 B hB
    suffices B ⊆ (A.erase x).image f from hc.2.1.trans ((card_le_card this).trans card_image_le)
    intro y hy
    have hf := hc.1 hy
    rw [← hs,mem_image] at hf
    obtain ⟨i,hi,rfl⟩ := hf
    exact mem_image_of_mem f ((hz i hi).mp hy)
  · intro he
    have hc := (hr.2.2 u hu).1 B hB
    apply hc.2.2
    refine Subset.antisymm hc.1 ?_
    intro y hy
    rw [← hs,mem_image] at hy
    obtain ⟨i,hi,rfl⟩ := hy
    exact (hz i hi).mpr (he.symm ▸ hi)

theorem Plays.project (h : Plays m P k) (hq : good Q) (hp : Projects P Q f) :
    Plays m Q k := by
  induction h generalizing Q with
  | @done P k hn =>
    apply Plays.done
    rw [← hp.1]
    have hn' := card_pos.mpr hq.1
    rw [← hp.1] at hn'
    have : (P.taxa.image f).card ≤ P.taxa.card := card_image_le
    omega
  | @pick P x j k D hm tail budget ih =>
    by_cases hh : f x ∈ (P.taxa.erase x).image f
    · have he : (P.taxa.erase x).image f = Q.taxa := by
        have h0 := congrArg (Finset.image f) (insert_erase hm.live)
        rw [image_insert,insert_eq_of_mem hh,hp.1] at h0
        exact h0
      have hu := hp.restrict_to hq he (fun u hu => ⟨u,hu,fun B hB =>
        ⟨B,hB,fun _ _ => Iff.rfl⟩⟩)
      exact (ih hq hu).weaken (by omega)
    · have he : (P.taxa.erase x).image f = Q.taxa.erase (f x) := by
        have h0 := congrArg (Finset.image f) (insert_erase hm.live)
        rw [image_insert,hp.1] at h0
        rw [← h0, erase_insert hh]
      have hm' : Move m Q (f x) (D.image f) := by
        refine ⟨hp.1 ▸ mem_image_of_mem f hm.live,he ▸ image_subset_image hm.inside,
          hm.donors.image _,fun hb => card_image_le.trans (hm.binary hb),?_⟩
        intro u hu
        obtain ⟨t,ht,hut⟩ := hp.2 u hu
        obtain ⟨d,hd,hs⟩ := hm.cover t ht
        refine ⟨_,mem_image_of_mem f hd,?_⟩
        intro B hB
        obtain ⟨A,hA,ha⟩ := hut B hB
        rw [ha x hm.live,ha d (mem_erase.mp (hm.inside hd)).2,hs A hA]
      refine .pick hm' (ih (hm'.good hq) (hp.restrict_to (hm'.good hq) he ?_)) ?_
      · intro u hu
        obtain ⟨v,hv,rfl⟩ := restrict_mem.mp hu
        refine ⟨v,hv,?_⟩
        intro B hB
        obtain ⟨⟨C,hC,rfl⟩,_⟩ := prune_mem.mp hB
        exact ⟨C,hC,fun i hi => by rw [mem_erase,and_iff_right (mem_erase.mp hi).1]⟩
      · exact (Nat.add_le_add_left (Nat.sub_le_sub_right card_image_le 1) _).trans budget

theorem shared_play (hp : good P) (h : Shared P x y) :
    Plays m P k ↔ Plays m (restrict P x) k := by
  constructor
  · intro hs
    let f (i : ℕ) := if i = x then y else i
    refine hs.project ((h.move m).good hp) (f := f) ⟨?_,?_⟩
    · apply Subset.antisymm
      · intro i hi
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
        by_cases he : a = x
        · rw [show f a = y from ite_eq_left he]
          exact mem_erase.mpr ⟨h.2.2.1.symm,h.2.1⟩
        · rw [show f a = a from ite_eq_right he]
          exact mem_erase.mpr ⟨he,ha⟩
      · intro i hi
        obtain ⟨hne,hin⟩ := mem_erase.mp hi
        exact mem_image.mpr ⟨i,hin,ite_eq_right hne⟩
    · intro u hu
      obtain ⟨t,ht,rfl⟩ := restrict_mem.mp hu
      refine ⟨t,ht,?_⟩
      intro B hB
      obtain ⟨⟨C,hC,rfl⟩,_⟩ := prune_mem.mp hB
      refine ⟨C,hC,?_⟩
      intro i _
      by_cases he : i = x
      · subst i
        rw [show f x = y from ite_eq_left rfl,mem_erase,and_iff_right h.2.2.1.symm,h.2.2.2 t ht C hC]
      · rw [show f i = i from ite_eq_right he,mem_erase,and_iff_right he]
  · intro hs
    exact .pick (h.move m) hs (by simp)

end TemporalRefinement
