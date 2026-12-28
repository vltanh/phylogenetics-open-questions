module

public import TemporalRefinement.Strips
public import TemporalRefinement.Observed

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}


theorem cover_mem : (x,y) ∈ covers P ↔ (x ∈ P.taxa ∧ y ∈ P.taxa) ∧
    x ≠ y ∧ up P x y ∧ ∀ z ∈ P.taxa, up P x z → up P z y → z = x ∨ z = y := by
  simp only [covers,mem_filter,mem_product]

theorem forced_tracks (P : Profile) : Tracks P (forced P) := by
  constructor
  · exact fun _ he => mem_product.mp (mem_filter.mp (mem_filter.mp he).1).1
  · exact fun _ he => ⟨(mem_filter.mp (mem_filter.mp he).1).2.1,
      (mem_filter.mp (mem_filter.mp he).1).2.2.1⟩
  · exact fun _ he _ hg hh => (mem_filter.mp hg).2 _ (mem_filter.mp he).1 (Or.inl hh)
  exact fun _ he _ hg hh => (mem_filter.mp hg).2 _ (mem_filter.mp he).1 (Or.inr hh)

theorem cross_separate (h : Tracks P E) (hr : Reduced P) (he : (x,y) ∈ covers P \ E)
    (ha : a ∈ sinks P E) (hb : b ∈ sinks P E) (hx : path E x a) (hy : path E y b) :
    a ≠ b := by
  intro eq
  subst b
  obtain ⟨hm,hfalse⟩ := mem_sdiff.mp he
  obtain ⟨_,hne,hle,hmin⟩ := cover_mem.mp hm
  have path' := h.before hr (mem_sdiff.mp ha).1 hx hy hle.level_le
  rcases Relation.ReflTransGen.cases_head path' with he' | ⟨c,hc,hcy⟩
  · exact hne he'
  obtain ⟨hn,hup⟩ := h.forward _ hc
  have hce := (hmin c (h.ends _ hc).2 hup (h.along hcy)).resolve_left (Ne.symm hn)
  exact hfalse (hce ▸ hc)

theorem cross_exclusion (h : Tracks P E) (hr : Reduced P) (hs : SparseCuts P E)
    {a' b' : ℕ} (ha : a' ∈ sinks P E) (hb : b' ∈ sinks P E) (hne : a' ≠ b')
    (hx : path E x a') (hy : path E y b') (ha' : path E a a') (hb' : path E b b')
    (he : (x,y) ∈ covers P) (hg : (a,b) ∈ covers P) (hle : level P x ≤ level P a) :
    x = a := by
  obtain ⟨_,_,hxy,hmin⟩ := cover_mem.mp he
  obtain ⟨⟨hap,_⟩,_,hab,_⟩ := cover_mem.mp hg
  have hxa := h.before hr (mem_sdiff.mp ha).1 hx ha' hle
  by_contra hn
  have hh : ¬up P a y := by
    intro hu
    have heq := (hmin a hap (h.along hxa) hu).resolve_left (Ne.symm hn)
    exact hne (h.same_sink ha hb ha' (heq.symm ▸ hy))
  unfold up at hh
  push Not at hh
  obtain ⟨t,ht,C,hc,hac,hyc⟩ := hh
  have hxc : x ∉ C := fun h => hyc (hxy t ht C hc h)
  obtain ⟨e,he,he',he''⟩ := h.on_side (a := a') ht hc
    ⟨x,mem_filter.mpr ⟨h.start hx (mem_sdiff.mp ha).1,hx⟩,
      a,mem_filter.mpr ⟨hap,ha'⟩,hxc,hac⟩
  obtain ⟨g,hg,hg',hg''⟩ := h.on_side (a := b') ht hc
    ⟨y,mem_filter.mpr ⟨h.start hy (mem_sdiff.mp hb).1,hy⟩,
      b,mem_filter.mpr ⟨h.start hb' (mem_sdiff.mp hb).1,hb'⟩,hyc,hab t ht C hc hac⟩
  have heq := hs t ht C hc e he g hg he' hg'
  subst g
  exact hne (h.same_sink ha hb he'' hg'')

theorem cross_bound (h : Tracks P E) (hr : Reduced P) (hs : SparseCuts P E) :
    (covers P \ E).card ≤ (sinks P E).card ^ 2 := by
  choose! endAt part leg using (fun x hx => h.exists_sink hr (x := x) hx)
  let code (e : Link) := (endAt e.1,endAt e.2)
  rw [pow_two,← card_product]
  refine card_le_card_of_injOn code ?_ ?_
  · rintro ⟨x,y⟩ he
    obtain ⟨hx,hy⟩ := (cover_mem.mp (mem_sdiff.mp he).1).1
    exact mem_product.mpr ⟨part _ hx,part _ hy⟩
  rintro ⟨x,y⟩ he ⟨a,b⟩ hg heq
  change (endAt x,endAt y) = (endAt a,endAt b) at heq
  obtain ⟨hx,hy⟩ := (cover_mem.mp (mem_sdiff.mp he).1).1
  obtain ⟨ha,hb⟩ := (cover_mem.mp (mem_sdiff.mp hg).1).1
  have hx' := leg x hx
  have hy' := leg y hy
  have ha' := leg a ha
  have hb' := leg b hb
  rw [← (Prod.mk.inj heq).1] at ha'
  rw [← (Prod.mk.inj heq).2] at hb'
  have hne := cross_separate h hr he (part _ hx) (part _ hy) hx' hy'
  have he' := (mem_sdiff.mp he).1
  have hg' := (mem_sdiff.mp hg).1
  have hxa : x = a := by
    rcases le_total (level P x) (level P a) with hl | hl
    · exact cross_exclusion h hr hs (part _ hx) (part _ hy) hne hx' hy' ha' hb' he' hg' hl
    exact (cross_exclusion h hr hs (part _ hx) (part _ hy) hne ha' hb' hx' hy' hg' he' hl).symm
  subst a
  have hsound {i j : ℕ} (hi : i ∈ P.taxa) (hxj : (x,j) ∈ covers P) (hxi : (x,i) ∈ covers P)
      (hij : path E i j) : i = j :=
    ((cover_mem.mp hxj).2.2.2 i hi (cover_mem.mp hxi).2.2.1
      (h.along hij)).resolve_left (cover_mem.mp hxi).2.1.symm
  refine Prod.ext rfl ?_
  rcases h.join hy' hb' with hij | hij
  · exact hsound hy hg' he' hij
  exact (hsound hb he' hg' hij).symm

end TemporalRefinement
