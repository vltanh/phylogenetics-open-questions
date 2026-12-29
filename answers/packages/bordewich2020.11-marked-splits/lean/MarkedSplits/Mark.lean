module

public import MarkedSplits.Step

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d p q u v w z : V} {e : Arc}

theorem marker_fresh (hc : compact P H) (he : (p,c) ∈ H.G.arcs) :
    ∃ n, Fresh H.G p c (.inr n) (.inl n) := by
  let f : V → ℕ := Sum.elim id id
  obtain ⟨n,hn⟩ := exists_nat_subset_range (H.G.vertices.image f)
  have hne (x : V) (hx : x ∈ H.G.vertices) : f x ≠ n :=
    (mem_range.mp (hn (mem_image_of_mem _ hx))).ne
  exact ⟨n,he,hc.ends,fun hx => hne _ hx rfl,fun hx => hne _ hx rfl,by simp⟩

private theorem select_split (hp : good P) (hc : compact P H) (j : ℕ)
    (hj : (hidden H).card ≤ j+1) :
    ∃ p, (post H.G.arcs p).card = 2 ∧ ((hidden H).erase p).card ≤ j := by
  by_cases hh : (hidden H).Nonempty
  · obtain ⟨p,hm⟩ := hh
    have := card_erase_add_one hm
    exact ⟨p,(mem_filter.mp hm).2.1,by omega⟩
  have hn := hp.1
  have hf := fork_count hc (card_pos.mp (by omega)) 0
  obtain ⟨p,hm⟩ := card_pos.mp (show 0 < (forks H.G (H.paths 0)).card by omega)
  obtain ⟨hp,hdeg⟩ := mem_filter.mp hm
  have hle := hdeg.trans (card_le_card (post_mono (hc.sub 0) p))
  refine ⟨p,?_,by simp [not_nonempty_iff_eq_empty.mp hh]⟩
  have hd := (hc.degree hp).2
  split_ifs at hd <;> omega

theorem mark_budget {P : Profile} {H : Coloured} (hp : good P) (hc : compact P H)
    (j : ℕ) (hj : (hidden H).card ≤ j) :
    ∃ Q J, good Q ∧ compact Q J ∧ agrees P Q J ∧
      (Q.taxa \ P.taxa).card = j ∧ rank J.G = rank H.G ∧
      hidden J = ∅ ∧ restrictForest (deletionForest J Q.taxa) P.taxa = deletionForest H P.taxa := by
  induction j generalizing P H with
  | zero =>
    refine ⟨P,H,hp,hc,⟨Subset.refl _,hc.row⟩,by simp,rfl,card_eq_zero.mp (by omega),?_⟩
    rw [restrict_blocks (Subset.refl _)]
    apply image_congr
    intro a _
    exact inter_eq_left.mpr (filter_subset _ _)
  | succ j ih =>
    obtain ⟨p,hp',hrem⟩ := select_split hp hc j hj
    obtain ⟨c,hc'⟩ := card_pos.mp (show 0 < (post H.G.arcs p).card by omega)
    obtain ⟨n,h⟩ := marker_fresh hc (mem_post.mp hc')
    choose T ht using image_extension hc
    let K := markerStep H P.taxa p c (.inr n) n T
    let R := recording (insert n P.taxa) K
    have hcomp : compact R K := step_compact hc h ht
    have hagr : agrees P R K := step_agrees hc h ht
    have hsize : R.taxa.card = P.taxa.card + 1 :=
      card_insert_of_notMem (fun hn => h.new₂ (hc.tip_mem (tip_iff.mpr hn)))
    have hgood : good R := hcomp.good (by have := hp.1;omega)
    have hhid : (hidden K).card ≤ j :=
      (card_le_card (step_hidden hc h hp' (fun i => (ht i).1))).trans hrem
    obtain ⟨Q,J,hQ,hJ,hagree,hcount,hrank,hhid',hres⟩ := ih hgood hcomp hhid
    have hagr' := hagr.trans hagree hcomp
    have hforest : restrictForest (deletionForest K R.taxa) P.taxa = deletionForest H P.taxa :=
      insert_forest hc h rfl hagr.1
    refine ⟨Q,J,hQ,hJ,hagr',?_,?_,hhid',?_⟩
    · have := card_sdiff_add_card_eq_card hagree.1
      have := card_sdiff_add_card_eq_card hagr'.1
      omega
    · exact hrank.trans (marker_rank _ _ _ _ _ h.arc h.ends h.new₁ h.new₂ h.distinct)
    rw [← restrict_trans hagr.1, hres, hforest]

theorem mark_invisible {P : Profile} {H : Coloured} (hp : good P) (hc : compact P H) :
    ∃ Q J, good Q ∧ compact Q J ∧ agrees P Q J ∧
      (Q.taxa \ P.taxa).card = (hidden H).card ∧ rank J.G = rank H.G ∧
      hidden J = ∅ ∧ restrictForest (deletionForest J Q.taxa) P.taxa = deletionForest H P.taxa := by
  exact mark_budget hp hc _ le_rfl

end MarkedSplits
