module

public import TemporalRefinement.Routes

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}


theorem Tracks.same_sink (h : Tracks P E) (ha : a ∈ sinks P E) (hb : b ∈ sinks P E)
    (p : path E x a) (q : path E x b) : a = b := by
  rcases h.fork p q with hh | hh
  · exact end_silent ha hh
  exact (end_silent hb hh).symm

theorem Tracks.before (h : Tracks P E) (hr : Reduced P) (hz : z ∈ P.taxa)
    (p : path E x z) (q : path E y z) (hle : level P x ≤ level P y) : path E x y := by
  rcases h.join p q with hh | hh
  · exact hh
  by_cases he : y = x
  · rw [he]
    exact path.refl _
  exact (not_le_of_gt ((h.along hh).level_lt hr (h.start q hz) (h.start p hz) he) hle).elim

theorem Tracks.on_side (h : Tracks P E) (ht : t ∈ P.rows) (hc : C ∈ t)
    (hs : splits C (P.taxa.filter fun x => path E x a)) :
    ∃ e ∈ E, breaks C e ∧ path E e.2 a := by
  obtain ⟨x,hx,y,hy,hcx,hcy⟩ := hs
  have hp := (mem_filter.mp hx).2
  have hca := h.along (mem_filter.mp hy).2 t ht C hc hcy
  obtain ⟨e,he,hb,_,hp'⟩ := path.cross hp hcx hca
  exact ⟨e,he,hb,hp'⟩

theorem chart_of_tracks (hr : Reduced P) (h : Tracks P E)
    (hs : SparseCuts P E) (hc : Clean P E) : Chart P (sides P E) (level P) := by
  constructor
  · intro A ha
    obtain ⟨_,_,rfl⟩ := mem_image.mp ha
    exact filter_subset _ _
  · intro x hx
    obtain ⟨z,hz,hp⟩ := h.exists_sink hr hx
    exact ⟨_,mem_image_of_mem _ hz,mem_filter.mpr ⟨hx,hp⟩⟩
  · intro A ha B hb x hx hy
    obtain ⟨a,has,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hbs,rfl⟩ := mem_image.mp hb
    rw [h.same_sink has hbs (mem_filter.mp hx).2 (mem_filter.mp hy).2]
  · intro A ha x hx y hy hle
    obtain ⟨a,has,rfl⟩ := mem_image.mp ha
    exact h.along (h.before hr (mem_sdiff.mp has).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2 hle)
  · intro t ht C ht' A ha B hb hs' hs''
    obtain ⟨a,has,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hbs,rfl⟩ := mem_image.mp hb
    obtain ⟨e,he,he',ha'⟩ := h.on_side ht ht' hs'
    obtain ⟨g,hg,hg',hb'⟩ := h.on_side ht ht' hs''
    have heq := hs t ht C ht' e he g hg he' hg'
    subst g
    rw [h.same_sink has hbs ha' hb']
  intro t ht C ht' D hd A ha x hx y hy hle hcx hcy hdy z hz hdz
  obtain ⟨a,has,rfl⟩ := mem_image.mp ha
  have hp := h.before hr (mem_sdiff.mp has).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2 hle
  have hz' : path E x z ∧ path E z y := by
    by_contra hh
    exact hc x y ⟨hp,t,ht,C,ht',D,hd,hcx,hcy,hdy,z,hz,hdz,hh⟩
  exact ⟨mem_filter.mpr ⟨h.start hz'.2 (mem_filter.mp hy).1,hz'.2.trans (mem_filter.mp hy).2⟩,
    (h.along hz'.1).level_le,(h.along hz'.2).level_le⟩

theorem Chart.unique (h : Chart P S f) (hr : Reduced P) (ha : A ∈ S)
    (hx : x ∈ A) (hy : y ∈ A) (he : f x = f y) : x = y :=
  hr.anti (h.inside _ ha hx) (h.inside _ ha hy)
    (h.order _ ha _ hx _ hy he.le) (h.order _ ha _ hy _ hx he.ge)

theorem Chart.restrict (h : Chart P S f) (x : ℕ) :
    Chart (restrict P x) (S.image (fun A => A.erase x)) f := by
  constructor
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    exact erase_subset_erase _ (h.inside _ hb)
  · intro y hy
    obtain ⟨hne,hyp⟩ := mem_erase.mp hy
    obtain ⟨A,ha,hya⟩ := h.cover _ hyp
    exact ⟨_,mem_image_of_mem _ ha,mem_erase.mpr ⟨hne,hya⟩⟩
  · intro A ha B hb y hya hyb
    obtain ⟨U,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hb
    rw [h.apart U hu V hv y (mem_erase.mp hya).2 (mem_erase.mp hyb).2]
  · intro A ha a hA b hB hle u hu D hd hD
    obtain ⟨A,hAa,rfl⟩ := mem_image.mp ha
    obtain ⟨t,ht,rfl⟩ := restrict_mem.mp hu
    obtain ⟨⟨C,hc,rfl⟩,_⟩ := prune_mem.mp hd
    exact mem_erase.mpr ⟨(mem_erase.mp hB).1,h.order A hAa a (mem_erase.mp hA).2
      b (mem_erase.mp hB).2 hle t ht C hc (mem_erase.mp hD).2⟩
  · intro u hu D hd A ha B hb hA hB
    obtain ⟨U,hu',rfl⟩ := mem_image.mp ha
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hb
    obtain ⟨t,ht,rfl⟩ := restrict_mem.mp hu
    obtain ⟨⟨C,hc,rfl⟩,_⟩ := prune_mem.mp hd
    have old (A : Finset ℕ) (h : splits (C.erase x) (A.erase x)) : splits C A := by
      obtain ⟨a,ha,b,hb,hac,hbc⟩ := h
      obtain ⟨hne,ha'⟩ := mem_erase.mp ha
      exact ⟨a,ha',b,(mem_erase.mp hb).2,fun he => hac (mem_erase.mpr ⟨hne,he⟩),
        (mem_erase.mp hbc).2⟩
    rw [h.single t ht C hc U hu' V hv (old _ hA) (old _ hB)]
  intro u hu C hc D hd A ha a hA b hB hle hac hbc hbd z hz hn
  obtain ⟨t,ht,rfl⟩ := restrict_mem.mp hu
  obtain ⟨A,hAa,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨C,hCc,rfl⟩,_⟩ := prune_mem.mp hc
  obtain ⟨⟨D,hDd,rfl⟩,_⟩ := prune_mem.mp hd
  obtain ⟨hax,ha'⟩ := mem_erase.mp hA
  obtain ⟨hzx,hz'⟩ := mem_erase.mp hz
  obtain ⟨hza,hpos⟩ := h.interval _ ht _ hCc _ hDd _ hAa a ha' b (mem_erase.mp hB).2 hle
    (fun he => hac (mem_erase.mpr ⟨hax,he⟩)) (mem_erase.mp hbc).2 (mem_erase.mp hbd).2
    z hz' (fun he => hn (mem_erase.mpr ⟨hzx,he⟩))
  exact ⟨mem_erase.mpr ⟨hzx,hza⟩,hpos⟩

end TemporalRefinement
