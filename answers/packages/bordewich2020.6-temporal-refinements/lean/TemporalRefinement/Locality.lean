module

public import TemporalRefinement.Rows

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}


theorem mem_small : x ∈ small P k ↔
    ∃ t ∈ P.rows, ∃ C ∈ t, C.card ≤ k+1 ∧ x ∈ C := by
  simp only [small,mem_biUnion,mem_filter,id_eq,and_assoc]

theorem small_after (hj : j < k) : small (restrict P x) j ⊆ small P k := by
  intro y hy
  obtain ⟨t,ht,C,hC,hc,hy⟩ := mem_small.mp hy
  obtain ⟨u,hu,rfl⟩ := restrict_mem.mp ht
  obtain ⟨⟨B,hB,rfl⟩,_⟩ := prune_mem.mp hC
  refine mem_small.mpr ⟨u,hu,B,hB,?_,(mem_erase.mp hy).2⟩
  by_cases hx : x ∈ B
  · rw [card_erase_of_mem hx] at hc
    omega
  · rw [erase_eq_of_notMem hx] at hc
    omega

theorem sib_before (hp : TemporalRefinement.good P) (ht : t ∈ P.rows) (hk : 1 ≤ k) (hx : x ∉ small P k)
    (hy : y ∈ P.taxa.erase x) (hz : z ∈ P.taxa.erase x) (h : sib (prune P.taxa x t) y z) :
    sib t y z := by
  intro C hC
  have hs : 2 ≤ (C.erase x).card := by
    by_cases hcx : x ∈ C
    · have hh : ¬ C.card ≤ k+1 := fun he => hx (mem_small.mpr ⟨t,ht,C,hC,he,hcx⟩)
      rw [card_erase_of_mem hcx]
      omega
    · rw [erase_eq_of_notMem hcx]
      exact ((hp.2.2 t ht).1 C hC).2.1
  by_cases he : C.erase x = P.taxa.erase x
  · have hy' : y ∈ C.erase x := he.symm ▸ hy
    have hz' : z ∈ C.erase x := he.symm ▸ hz
    exact iff_of_true (mem_erase.mp hy').2 (mem_erase.mp hz').2
  · have hh := h (C.erase x) (prune_mem.mpr ⟨⟨C,hC,rfl⟩,hs,he⟩)
    rwa [mem_erase,mem_erase,and_iff_right (mem_erase.mp hy).1,
      and_iff_right (mem_erase.mp hz).1] at hh

theorem reduced_after (hp : TemporalRefinement.good P) (hr : Reduced P) (hk : 1 ≤ k) (hx : x ∉ small P k) :
    Reduced (restrict P x) := by
  intro y z h
  obtain ⟨hy,hz,hne,hu⟩ := h
  refine hr y z ⟨(mem_erase.mp hy).2,(mem_erase.mp hz).2,hne,?_⟩
  exact fun t ht => sib_before hp ht hk hx hy hz (hu _ (restrict_mem.mpr ⟨_,ht,rfl⟩))

theorem mates_after (hp : TemporalRefinement.good P) (hk : 1 ≤ k) (hx : x ∉ small P k)
    (hy : y ∈ (restrict P x).taxa) : mates (restrict P x) y ⊆ mates P y := by
  intro z hz
  obtain ⟨⟨hne,hz⟩,u,hu,hs⟩ := mem_mates.mp hz
  obtain ⟨t,ht,rfl⟩ := restrict_mem.mp hu
  exact mem_mates.mpr ⟨⟨hne,(mem_erase.mp hz).2⟩,t,ht,sib_before hp ht hk hx hy hz hs⟩

theorem Move.positive (h : Move m P x D) (hr : Reduced P) : 2 ≤ D.card := by
  have hpos := card_pos.mpr h.donors
  by_contra! hD
  obtain ⟨y,rfl⟩ := card_eq_one.mp (show D.card = 1 from by omega)
  have hy := mem_erase.mp (h.inside (mem_singleton_self _))
  refine hr x y ⟨h.live,hy.2,hy.1.symm,?_⟩
  intro t ht
  obtain ⟨z,hz,hs⟩ := h.cover t ht
  rwa [mem_singleton.mp hz] at hs

theorem Move.trim (h : Move m P x D) (hp : TemporalRefinement.good P) :
    Move m P x (D ∩ mates P x) := by
  have hsub := inter_subset_left (s₁ := D) (s₂ := mates P x)
  have hc (t : Row) (ht : t ∈ P.rows) : ∃ y ∈ D ∩ mates P x, sib t x y := by
    obtain ⟨y,hy,hs⟩ := h.cover t ht
    exact ⟨y,mem_inter.mpr ⟨hy,mem_mates.mpr ⟨mem_erase.mp (h.inside hy),t,ht,hs⟩⟩,hs⟩
  obtain ⟨t,ht⟩ := hp.2.1
  obtain ⟨y,hy,_⟩ := hc t ht
  exact ⟨h.live,hsub.trans h.inside,⟨_,hy⟩,fun hb => (card_le_card hsub).trans (h.binary hb),hc⟩

theorem Move.before (h : Move m (restrict P x) y D) (hp : TemporalRefinement.good P)
    (hk : 1 ≤ k) (hx : x ∉ small P k) : Move m P y D := by
  refine ⟨(mem_erase.mp h.live).2,h.inside.trans
    (erase_subset_erase _ (erase_subset _ _)),h.donors,h.binary,?_⟩
  intro t ht
  obtain ⟨z,hz,hs⟩ := h.cover _ (restrict_mem.mpr ⟨_,ht,rfl⟩)
  exact ⟨z,hz,sib_before hp ht hk hx h.live (mem_erase.mp (h.inside hz)).2 hs⟩

theorem Move.after (h : Move m P x D) (hne : x ≠ y) (hy : y ∉ D) :
    Move m (restrict P y) x D := by
  refine ⟨mem_erase.mpr ⟨hne,h.live⟩,?_,h.donors,h.binary,?_⟩
  · intro z hz
    obtain ⟨hzx,hzp⟩ := mem_erase.mp (h.inside hz)
    exact mem_erase.mpr ⟨hzx,mem_erase.mpr ⟨fun he => hy (he ▸ hz),hzp⟩⟩
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := restrict_mem.mp hu
    obtain ⟨z,hz,hs⟩ := h.cover t ht
    exact ⟨z,hz,hs.prune hne (fun he => hy (he ▸ hz))⟩

theorem expand_mono {A : Finset ℕ} (hj : j ≤ k) : expand P A j ⊆ expand P A k := by
  induction hj with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (by rw [expand];exact subset_union_left)

theorem expand_inside (hp : TemporalRefinement.good P) (i : ℕ) : expand P (small P k) i ⊆ P.taxa := by
  induction i with
  | zero =>
    intro x hx
    obtain ⟨t,ht,C,hC,_,hx⟩ := mem_small.mp hx
    exact ((hp.2.2 t ht).1 C hC).1 hx
  | succ n ih =>
    intro x hx
    rw [expand] at hx
    rcases mem_union.mp hx with hh | hh
    · exact ih hh
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hh
    exact (mem_mates.mp hy).1.2

theorem candidates_after (hp : TemporalRefinement.good P) (hm : Move m P x D) (hj : j < k)
    (hx : x ∉ small P k) :
    candidates (restrict P x) j ⊆ expand P (small P k) j := by
  suffices ∀ i, expand (restrict P x) (small (restrict P x) j) i ⊆
      expand P (small P k) i from this j
  intro i
  induction i with
  | zero => exact small_after hj
  | succ i ih =>
    rw [expand,expand]
    apply union_subset_union ih
    intro z hz
    obtain ⟨y,hy,hs⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨y,ih hy,mates_after hp (by omega : 1 ≤ k) hx
      (expand_inside (hm.good hp) i hy) hs⟩

theorem first_local (hp : TemporalRefinement.good P) (hr : Reduced P) (hs : Plays m P k)
    (hn : 2 ≤ P.taxa.card) :
    ∃ x ∈ candidates P k, ∃ D ⊆ mates P x, Move m P x D ∧
      ∃ j, Plays m (restrict P x) j ∧ j + (D.card - 1) ≤ k := by
  induction hs with
  | done h => omega
  | @pick P x j k D hm ht hb ih =>
    have hd := hm.positive hr
    have hj : j < k := by omega
    have one : 1 ≤ k := by omega
    have htrim := hm.trim hp
    have hcost := card_le_card (inter_subset_left (s₁ := D) (s₂ := mates P x))
    have ok (he : x ∈ candidates P k) :
        ∃ z ∈ candidates P k, ∃ E ⊆ mates P z, Move m P z E ∧
          ∃ i, Plays m (restrict P z) i ∧ i + (E.card - 1) ≤ k :=
      ⟨x,he,_,inter_subset_right,htrim,j,ht,by omega⟩
    by_cases hx : x ∈ small P k
    · exact ok (expand_mono (Nat.zero_le k) hx)
    have hq := hm.good hp
    have hred := reduced_after hp hr one hx
    have hmany : 2 ≤ (restrict P x).taxa.card := by
      by_contra! hh
      have size := card_pos.mpr hq.1
      have he : 2 = P.taxa.card := by
        rw [restrict_taxa,card_erase_of_mem hm.live] at hh
        omega
      have hsub := card_le_card hm.inside
      rw [card_erase_of_mem hm.live] at hsub
      omega
    obtain ⟨y,hy,E,hE,hyM,r,hs,hb'⟩ := ih hq hred hmany
    have hin := candidates_after hp hm hj hx hy
    have hy' := mem_erase.mp hyM.live
    by_cases hmem : y ∈ mates P x
    · have hxy : x ∈ mates P y := by
        obtain ⟨_,t,ht,hs⟩ := mem_mates.mp hmem
        exact mem_mates.mpr ⟨⟨hy'.1.symm,hm.live⟩,t,ht,hs.symm⟩
      apply ok
      apply expand_mono (show j+1 ≤ k from hj)
      rw [expand]
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨y,hin,hxy⟩))
    · have hnot : y ∉ D ∩ mates P x := fun he => hmem (mem_inter.mp he).2
      refine ⟨y,expand_mono hj.le hin,E,hE.trans (mates_after hp one hx hyM.live),
        hyM.before hp one hx, r + ((D ∩ mates P x).card - 1),?_,by omega⟩
      rw [restrict_comm] at hs
      exact .pick (htrim.after hy'.1.symm hnot) hs (le_refl _)

end TemporalRefinement
