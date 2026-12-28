module

public import TemporalRefinement.Rim

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}

variable {F : Finset V} {i a : ℕ}


def arcsFrom (F : Finset V) (preds : V → Finset V) : Finset Arc :=
  F.biUnion fun v => (preds v).image (fun w => (w,v))

theorem arcsFrom_mem {preds : V → Finset V} :
    (v,w) ∈ arcsFrom F preds ↔ w ∈ F ∧ v ∈ preds w := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := mem_biUnion.mp h
    obtain ⟨y,hy,he⟩ := mem_image.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨hu,hy⟩
  exact fun h => mem_biUnion.mpr ⟨w,h.1,mem_image.mpr ⟨_,h.2,rfl⟩⟩

theorem arcsFrom_pre {preds : V → Finset V} (hv : v ∈ F) :
    pre (arcsFrom F preds) v = preds v := by
  ext w
  rw [incoming,arcsFrom_mem,and_iff_right hv]

theorem fresh_fringe (hm : Move m P x D) (hh : Fits m H (P.taxa.erase x) p)
    (hq : Set.InjOn q P.taxa) (hr : r = q x ↔ D.card = 1)
    (he : r ≠ q x → r ∉ P.taxa.image q)
    (hf : Disjoint H.vertices (rim q D x r))
    (hrest : ∀ i ∈ P.taxa.erase x, i ∉ D → q i = p i) :
    ∃ G, Fringe m G H P.taxa q p x D r := by
  let W := H.vertices ∪ rim q D x r
  let inputs := fun v : V => if v ∈ H.vertices then pre H.arcs v else
    if v = r then D.image p else if v = q x then {r} else
    (D.filter fun i => q i = v).image p
  let G : Graph := ⟨W,arcsFrom W inputs,H.root⟩
  have hW : H.vertices ⊆ W := subset_union_left
  have hw : rim q D x r ⊆ W := subset_union_right
  have old (v : V) (hv : v ∈ H.vertices) : inputs v = pre H.arcs v := ite_eq_left hv
  have bran : inputs r = D.image p := by
    have hnr := disjoint_right.mp hf (mem_insert_self _ _)
    simp only [inputs,ite_eq_right hnr,ite_true]
  have hlast (hn : r ≠ q x) : inputs (q x) = {r} := by
    have hnx := disjoint_right.mp hf (mem_insert_of_mem (mem_insert_self _ _))
    simp only [inputs,ite_eq_right hnx,ite_eq_right hn.symm,ite_true]
  have shoot (i : ℕ) (hi : i ∈ D) : inputs (q i) = {p i} := by
    have hni := disjoint_right.mp hf (mem_insert_of_mem
      (mem_insert_of_mem (mem_image_of_mem _ hi)))
    obtain ⟨hn,hix⟩ := mem_erase.mp (hm.inside hi)
    have hqx : q i ≠ q x := fun he => hn (hq hix hm.live he)
    have hqr : q i ≠ r := by
      intro h
      by_cases hs : r = q x
      · exact hqx (h.trans hs)
      exact he hs (mem_image.mpr ⟨i,hix,h⟩)
    have hfilter : (D.filter fun j => q j = q i) = {i} := by
      ext j
      rw [mem_filter,mem_singleton]
      exact ⟨fun hh => hq (mem_erase.mp (hm.inside hh.1)).2 hix hh.2,
        fun h => h.symm ▸ And.intro hi rfl⟩
    simp only [inputs,ite_eq_right hni,ite_eq_right hqr,ite_eq_right hqx,hfilter,image_singleton]
  have step (v : V) (hv : v ∈ rim q D x r) :
      inputs v ⊆ W ∧ (inputs v).Nonempty := by
    have h0 : inputs r ⊆ W ∧ (inputs r).Nonempty := by
      rw [bran]
      refine ⟨?_,hm.donors.image _⟩
      intro w hw'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw'
      exact hW (hh.point _ (hm.inside hi))
    rcases mem_insert.mp hv with heq | hv
    · exact heq.symm ▸ h0
    rcases mem_insert.mp hv with heq | hv
    · by_cases hn : r = q x
      · exact (heq.trans hn.symm).symm ▸ h0
      rw [heq,hlast hn]
      exact ⟨singleton_subset_iff.mpr (hw (mem_insert_self _ _)),singleton_nonempty _⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rw [shoot i hi]
    exact ⟨singleton_subset_iff.mpr (hW (hh.point i (hm.inside hi))),singleton_nonempty _⟩
  have hg : Base G := by
    refine ⟨?_,hW hh.root,?_,?_⟩
    · rintro ⟨v,w⟩ he
      obtain ⟨hw',hv⟩ := arcsFrom_mem.mp he
      refine ⟨?_,hw'⟩
      rcases mem_union.mp hw' with ho | ho
      · rw [old _ ho] at hv
        exact hW (hh.ends (incoming.mp hv)).1
      exact (step _ ho).1 hv
    · exact (arcsFrom_pre (hW hh.root)).trans ((old _ hh.root).trans hh.zero)
    intro v hv hn
    rw [show pre G.arcs v = inputs v from arcsFrom_pre hv]
    rcases mem_union.mp hv with ho | ho
    · rw [old _ ho]
      exact hh.pos _ ho hn
    exact card_pos.mpr (step _ ho).2
  refine ⟨G,hg,hh.toBase,rfl,rfl,hf,hm.live,hm.inside,hm.donors,hm.binary,hr,he,hq,hh.inj,
    hrest,hh.point,?_,fun d hd => hh.terminal (hm.inside hd),?_,?_,?_⟩
  · exact fun v hv => (arcsFrom_pre (hW hv)).trans (old v hv)
  · exact fun d hd => (arcsFrom_pre (hw (mem_insert_of_mem (mem_insert_of_mem
      (mem_image_of_mem _ hd))))).trans (shoot d hd)
  · exact (arcsFrom_pre (hw (mem_insert_self _ _))).trans bran
  exact fun hn => (arcsFrom_pre (hw (mem_insert_of_mem (mem_insert_self _ _)))).trans (hlast hn)

end TemporalRefinement
