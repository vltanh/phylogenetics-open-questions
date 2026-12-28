module

public import TemporalRefinement.Crossings

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}


theorem cover_below (hr : Reduced P) (hx : x ∈ P.taxa) (hy : y ∈ P.taxa)
    (hne : x ≠ y) (hle : up P x y) :
    ∃ z, (x,z) ∈ covers P ∧ up P z y := by
  let Q := P.taxa.filter fun z => x ≠ z ∧ up P x z ∧ up P z y
  have hh : Q.Nonempty := ⟨y,mem_filter.mpr ⟨hy,hne,hle,up.refl _ _⟩⟩
  obtain ⟨z,hz,hmin⟩ := exists_min_image Q (level P) hh
  obtain ⟨hz',hxz,hq,hzy⟩ := mem_filter.mp hz
  refine ⟨z,cover_mem.mpr ⟨⟨hx,hz'⟩,hxz,hq,?_⟩,hzy⟩
  intro b hb hxb hbz
  by_cases hn : b = x
  · exact Or.inl hn
  right
  by_contra hne'
  exact (not_le_of_gt (hbz.level_lt hr hb hz' hne'))
    (hmin b (mem_filter.mpr ⟨hb,Ne.symm hn,hxb,hbz.trans hzy⟩))

theorem forced_failure (h : Tracks P E) (hr : Reduced P) (he : e ∈ E \ forced P) :
    e.1 ∈ (covers P \ E).image Prod.fst ∨ e.2 ∈ (covers P \ E).image Prod.snd := by
  obtain ⟨he',hn⟩ := mem_sdiff.mp he
  by_cases hc : e ∈ covers P
  · by_contra hh
    apply hn
    refine mem_filter.mpr ⟨hc,?_⟩
    intro g hg hsame
    by_cases hi : g ∈ E
    · exact hsame.elim (fun h1 => h.out hi he' h1) (fun h2 => h.inc hi he' h2)
    have hv := mem_sdiff.mpr ⟨hg,hi⟩
    exact (hh (hsame.imp (fun h1 => mem_image.mpr ⟨g,hv,h1⟩)
      (fun h2 => mem_image.mpr ⟨g,hv,h2⟩))).elim
  obtain ⟨hx,hy⟩ := h.ends _ he'
  obtain ⟨hne,hle⟩ := h.forward _ he'
  obtain ⟨z,hz,_⟩ := cover_below hr hx hy hne hle
  have hne' : (e.1,z) ∉ E := fun hh => hc (h.out hh he' rfl ▸ hz)
  exact Or.inl (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hz,hne'⟩,rfl⟩)

theorem forced_loss (h : Tracks P E) (hr : Reduced P) :
    E.card ≤ (forced P).card + 2*(covers P \ E).card := by
  let M := covers P \ E
  let L := (E \ forced P).filter fun e => e.1 ∈ M.image Prod.fst
  let R := (E \ forced P).filter fun e => e.2 ∈ M.image Prod.snd
  have aux (f : Link → ℕ) (hf : Set.InjOn f (E : Set Link)) :
      ((E \ forced P).filter fun e => f e ∈ M.image f).card ≤ M.card := by
    apply (card_le_card_of_injOn f _ _).trans (card_image_le (s := M) (f := f))
    · exact fun _ he => (mem_filter.mp he).2
    exact hf.mono ((filter_subset _ _).trans sdiff_subset)
  have hl : L.card ≤ M.card := aux _ h.out
  have hu : R.card ≤ M.card := aux _ h.inc
  have hcover : E ⊆ forced P ∪ (L ∪ R) := by
    intro e he
    by_cases hn : e ∈ forced P
    · exact mem_union_left _ hn
    have hd := mem_sdiff.mpr ⟨he,hn⟩
    exact mem_union_right _ (mem_union.mpr ((forced_failure h hr hd).imp
      (fun he => mem_filter.mpr ⟨hd,he⟩) (fun he => mem_filter.mpr ⟨hd,he⟩)))
  have := (card_le_card hcover).trans (card_union_le _ _)
  have := card_union_le L R
  change E.card ≤ (forced P).card + 2*M.card
  omega

end TemporalRefinement
