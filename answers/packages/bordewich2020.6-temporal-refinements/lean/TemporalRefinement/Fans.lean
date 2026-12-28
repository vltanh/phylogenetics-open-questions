module

public import TemporalRefinement.Statements
public import TemporalRefinement.Markers

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}


theorem Width.prune (h : Width P k) (x : ℕ) : Width (restrict P x) k := by
  intro u hu A ha he
  obtain ⟨t,ht,rfl⟩ := restrict_mem.mp hu
  refine h t ht _ (ha.trans (erase_subset _ _)) ?_
  intro C hc a hai hac b hbi hbc hne
  have ha' : a ∈ C.erase x := mem_erase.mpr ⟨(mem_erase.mp (ha hai)).1,hac⟩
  have hb' : b ∈ C.erase x := mem_erase.mpr ⟨(mem_erase.mp (ha hbi)).1,hbc⟩
  by_cases heq : C.erase x = P.taxa.erase x
  · exact (ha.trans heq.ge).trans (erase_subset _ _)
  have hs : 2 ≤ (C.erase x).card := one_lt_card.mpr ⟨_,ha',_,hb',hne⟩
  have hg := prune_mem.mpr ⟨⟨_,hc,rfl⟩,hs,heq⟩
  exact (he _ hg a hai ha' b hbi hb' hne).trans (erase_subset _ _)

theorem all_children (hc : C ∈ insert X t) (hi : x ∈ C) (hn : 2 ≤ C.card)
    (ht : RowOk X t) : ∃ D ∈ children X t C, x ∈ D := by
  let S := (hierarchy X t).filter fun F => F ⊂ C ∧ x ∈ F
  have hx := inside_top ht hc hi
  have hs : ({x} : Finset ℕ) ⊂ C := by
    apply ssubset_iff_of_subset (singleton_subset_iff.mpr hi) |>.mpr
    by_contra! h
    have hle : C ⊆ {x} := fun i hi => h i hi
    have := card_le_card hle
    simp at this
    omega
  have he : S.Nonempty := by
    refine ⟨{x},mem_filter.mpr ⟨?_,hs,mem_singleton_self _⟩⟩
    exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hx))
  obtain ⟨D,hD,hd⟩ := exists_max_image S Finset.card he
  obtain ⟨hD',hdc,hxD⟩ := mem_filter.mp hD
  refine ⟨D,mem_filter.mpr ⟨hD',hdc,?_⟩,hxD⟩
  rintro ⟨E,hE,hde,hec⟩
  exact (not_le_of_gt (card_lt_card hde)) (hd E (mem_filter.mpr ⟨hE,hec,hde.subset hxD⟩))

theorem width_degree (hp : good P) (hn : 2 ≤ P.taxa.card) : Width P (maxDegree P) := by
  intro t ht A ha hf
  have hok : RowOk P.taxa t := hp.2.2 t ht
  let S := (insert P.taxa t).filter fun C => A ⊆ C
  have he : S.Nonempty := ⟨P.taxa,mem_filter.mpr ⟨mem_insert_self _ _,ha⟩⟩
  obtain ⟨C,hC,hmin⟩ := exists_min_image S Finset.card he
  obtain ⟨hc,hac⟩ := mem_filter.mp hC
  have hsz : 2 ≤ C.card := by
    rcases mem_insert.mp hc with he | he
    · exact he.symm ▸ hn
    exact (hok.1 C he).2.1
  have hh (x : ℕ) (hx : x ∈ A) := all_children hc (hac hx) hsz hok
  choose! f hf' hfx using hh
  have hle : A.card ≤ degree P.taxa t C := by
    apply card_le_card_of_injOn f hf'
    intro x hx y hy hxy
    by_contra hne
    have hy' : y ∈ f x := hxy.symm ▸ hfx y hy
    have hs : 2 ≤ (f x).card := one_lt_card.mpr ⟨x,hfx x hx,y,hy',hne⟩
    obtain ⟨hd,hdc,_⟩ := mem_filter.mp (hf' x hx)
    obtain he | he := mem_insert.mp ((internal_hier hs).mp hd)
    · have hsub := hdc.subset.trans (inside_top hok hc)
      exact hdc.2 (by rw [he];exact inside_top hok hc)
    have hi := hf _ he x hx (hfx x hx) y hy hy' hne
    exact (not_le_of_gt (card_lt_card hdc))
      (hmin (f x) (mem_filter.mpr ⟨mem_insert_of_mem he,hi⟩))
  exact hle.trans ((le_sup (f := degree P.taxa t) ((internal_hier hsz).mpr hc)).trans
    (le_sup (f := fun u => (hierarchy P.taxa u).sup (degree P.taxa u)) ht))

theorem sib_class_bound {d : ℕ} (h : Width P d) (ht : t ∈ P.rows)
    (x : ℕ) : (P.taxa.filter fun y => sib t x y).card ≤ d := by
  refine h t ht _ (filter_subset _ _) ?_
  intro C hc a ha hac _ _ _ _ b hb
  exact ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2 C hc).mp hac

end TemporalRefinement
