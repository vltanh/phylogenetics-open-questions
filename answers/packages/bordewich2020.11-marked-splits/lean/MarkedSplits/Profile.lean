module

public import MarkedSplits.Branch

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d u v w : V} {e : Arc}
variable {i : Fin 4}

private theorem nonleaf (hc : compact P H)
    (hd : 2 ≤ (desc (H.paths i) P.taxa v).card) :
    v ∉ tips P.taxa ∧ (post (H.paths i) v).Nonempty := by
  have ho : (post (H.paths i) v).Nonempty := by
    by_contra hn
    have hsmall : (desc (H.paths i) P.taxa v).card ≤ 1 := by
      have hstop (w : V) (hp : reaches (H.paths i) v w) : w = v := by
        rcases Relation.ReflTransGen.cases_head hp with he|⟨z,hz,_⟩
        · exact he.symm
        · exact (hn ⟨z,mem_post.mpr hz⟩).elim
      refine card_le_one_iff.mpr ?_
      intro x y hx hy
      exact Sum.inl.inj ((hstop _ (mem_filter.mp hx).2).trans (hstop _ (mem_filter.mp hy).2).symm)
    omega
  refine ⟨?_,ho⟩
  intro ht
  have hn : v ≠ H.G.root := ne_of_mem_of_not_mem ht hc.not_tip
  have hle := card_le_card (post_mono (hc.sub i) v)
  rw [(hc.degree (hc.tip_mem ht)).2,ite_eq_right hn,ite_eq_left ht] at hle
  exact (card_pos.mpr ho).not_ge hle

private theorem unary_desc (hc : compact P H) (he : (v,u) ∈ H.paths i)
    (hone : (post (H.paths i) v).card ≤ 1)
    (hd : 2 ≤ (desc (H.paths i) P.taxa v).card) :
    desc (H.paths i) P.taxa v = desc (H.paths i) P.taxa u := by
  refine Subset.antisymm ?_ (desc_anti (reaches.one he))
  intro x hx
  obtain ⟨hx,hv⟩ := mem_filter.mp hx
  rcases Relation.ReflTransGen.cases_head hv with he'|⟨z,hz,hz'⟩
  · exact ((nonleaf hc hd).1 (he'.symm ▸ tip_iff.mpr hx)).elim
  obtain rfl := card_le_one_iff.mp hone (mem_post.mpr he) (mem_post.mpr hz)
  exact mem_filter.mpr ⟨hx,hz'⟩

theorem compact.represented (hc : compact P H) (hv : v ∈ H.G.vertices)
    (hd : 2 ≤ (desc (H.paths i) P.taxa v).card) :
    desc (H.paths i) P.taxa v ∈ (forks H.G (H.paths i)).image (desc (H.paths i) P.taxa) := by
  let S := H.G.vertices.filter fun u => desc (H.paths i) P.taxa u = desc (H.paths i) P.taxa v
  obtain ⟨t,ht⟩ := hc.acyclic
  obtain ⟨u,hu,hmax⟩ := S.exists_max_image t ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨hu,hd'⟩ := mem_filter.mp hu
  refine mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,?_⟩,hd'⟩
  by_contra hl
  have hsize := hd
  rw [← hd'] at hsize
  obtain ⟨w,hw⟩ := (nonleaf hc hsize).2
  have he := mem_post.mp hw
  have he' := hc.sub i he
  have hdw := unary_desc hc he (Nat.le_of_not_gt hl) hsize
  exact (ht _ he').not_ge (hmax w (mem_filter.mpr ⟨(hc.ends _ he').2,hdw.symm.trans hd'⟩))

theorem compact.all_desc (hc : compact P H) (i : Fin 4) :
    desc (H.paths i) P.taxa H.G.root = P.taxa :=
  filter_true_of_mem fun _ hx => hc.root_tip i hx

theorem compact.good {P : Profile} {H : Coloured} (hc : compact P H) (hn : 2 ≤ P.taxa.card) :
    good P := by
  refine ⟨hn,fun i => ?_⟩
  rw [← hc.row i]
  let D := desc (H.paths i) P.taxa
  let B := forks H.G (H.paths i)
  have hclade : clades H.G (H.paths i) P.taxa = (B.image D).erase P.taxa := by
    ext C
    rw [clades,mem_filter,mem_erase]
    constructor
    · rintro ⟨hC,hsize,hne⟩
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hC
      exact ⟨hne, hc.represented hv hsize⟩
    rintro ⟨hne,hC⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hC
    exact ⟨mem_image.mpr ⟨v,(mem_filter.mp hv).1,rfl⟩,hc.fork_large hv,hne⟩
  refine ⟨?_,?_,?_⟩
  · rw [hclade]
    have hroot : P.taxa ∈ B.image D := by
      have hd : 2 ≤ (desc (H.paths i) P.taxa H.G.root).card := by rwa [hc.all_desc i]
      have hm := hc.represented hc.root_mem hd
      rwa [hc.all_desc i] at hm
    have hcount : (B.image D).card = B.card := card_image_of_injOn (fork_injective hc i)
    have hsize : B.card + 1 = P.taxa.card := fork_count hc (card_pos.mp (by omega)) i
    have := card_erase_add_one hroot
    omega
  · intro C hC
    obtain ⟨hm,hs,hne⟩ := mem_filter.mp hC
    obtain ⟨v,_,rfl⟩ := mem_image.mp hm
    exact ⟨filter_subset _ _,hne,hs⟩
  intro C hC E hE
  obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_filter.mp hC).1
  obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_filter.mp hE).1
  by_cases hd : Disjoint (desc (H.paths i) P.taxa v) (desc (H.paths i) P.taxa u)
  · exact .inl hd
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hd
  have ht : thin (H.paths i) := hc.single i
  rcases ht.comparable (mem_filter.mp hx).2 (mem_filter.mp hx').2 with hp|hp
  · exact .inr (.inr (desc_anti hp))
  · exact .inr (.inl (desc_anti hp))

end MarkedSplits
