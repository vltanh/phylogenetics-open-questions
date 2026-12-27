module

public import MarkedSplits.Cuts

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d u v w : V} {e : Arc}
variable {i : Fin 4}

theorem compact.cap (hc : compact P H) (i : Fin 4) (hv : v ∈ H.G.vertices) :
    (post (H.paths i) v).card ≤ 2 := by
  refine (card_le_card (post_mono (hc.sub i) v)).trans ?_
  rw [(hc.degree hv).2]
  split_ifs <;> decide

theorem compact.no_tip_fork (hc : compact P H) (hf : v ∈ forks H.G (H.paths i)) :
    v ∉ tips P.taxa := by
  obtain ⟨hv,hdeg⟩ := mem_filter.mp hf
  intro ht
  have h := hdeg.trans (card_le_card (post_mono (hc.sub i) v))
  rw [(hc.degree hv).2, ite_eq_left ht] at h
  split at h <;> omega

private theorem interior (hc : compact P H) (i : Fin 4) (ht : v ∉ tips P.taxa)
    (hr : v ≠ H.G.root) :
    ((post (H.paths i) v).card = 0 ∧ (pre (H.paths i) v).card = 0) ∨
    (0 < (post (H.paths i) v).card ∧ (pre (H.paths i) v).card = 1) := by
  by_cases hp : 0 < (post (H.paths i) v).card
  · obtain ⟨w,hw⟩ := card_pos.mp hp
    exact .inr ⟨hp, hc.in_image i (hc.image i (mem_post.mp hw)).2.1 hr⟩
  refine .inl ⟨by omega,?_⟩
  by_contra hn
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨x,hx,ha⟩ := (hc.image i (mem_pre.mp hw)).2.2
  rcases Relation.ReflTransGen.cases_head ha with he|⟨z,hz,_⟩
  · change v = .inl x at he
    exact ht (he.symm ▸ tip_iff.mpr hx)
  · exact hp (card_pos.mpr ⟨z,mem_post.mpr hz⟩)

private theorem balance (hc : compact P H) (hn : P.taxa.Nonempty) (i : Fin 4)
    (v : V) (hv : v ∈ H.G.vertices) :
    (post (H.paths i) v).card + (if v ∈ tips P.taxa then 1 else 0) =
    (pre (H.paths i) v).card + (if v ∈ ({H.G.root} : Finset V) then 1 else 0) +
      (if v ∈ forks H.G (H.paths i) then 1 else 0) := by
  have hdeg := card_le_card (post_mono (hc.sub i) v)
  rw [(hc.degree hv).2] at hdeg
  simp only [forks,mem_filter,hv,true_and,mem_singleton]
  by_cases hr : v = H.G.root
  · subst v
    have hpre := card_le_card (pre_mono (hc.sub i) H.G.root)
    rw [hc.root_empty] at hpre
    simp only [ite_true,hc.not_tip,ite_false] at hdeg ⊢
    obtain ⟨x,hx⟩ := hn
    rcases Relation.ReflTransGen.cases_head (hc.root_tip i hx) with he|⟨w,he,_⟩
    · exact (hc.not_tip (he.symm ▸ tip_iff.mpr hx)).elim
    have := card_pos.mpr ⟨w,mem_post.mpr he⟩
    split <;> omega
  rw [ite_eq_right hr] at hdeg ⊢
  by_cases ht : v ∈ tips P.taxa
  · rw [ite_eq_left ht] at hdeg ⊢
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have := hc.in_image i (hc.root_tip i hx) hr
    split <;> omega
  rw [ite_eq_right ht] at hdeg ⊢
  have := interior hc i ht hr
  split <;> omega

theorem fork_count {P : Profile} {H : Coloured} (hc : compact P H)
    (hn : P.taxa.Nonempty) (i : Fin 4) :
    (forks H.G (H.paths i)).card + 1 = P.taxa.card := by
  have hsum := sum_congr (s₁ := H.G.vertices) rfl (balance hc hn i)
  have h₁ := sum_post (A := H.paths i) (S := H.G.vertices)
    fun e he => (hc.ends _ (hc.sub i he)).1
  have h₂ := sum_pre (A := H.paths i) (S := H.G.vertices)
    fun e he => (hc.ends _ (hc.sub i he)).2
  have hsub : forks H.G (H.paths i) ⊆ H.G.vertices := filter_subset _ _
  have hr : ({H.G.root} : Finset V) ⊆ H.G.vertices := singleton_subset_iff.mpr hc.root_mem
  have hcard : (tips P.taxa).card = P.taxa.card :=
    card_image_of_injective _ Sum.inl_injective
  simp only [sum_add_distrib,count_indicator hc.tip_mem,count_indicator hr,count_indicator hsub,
    h₁,h₂,card_singleton,hcard] at hsum
  omega

theorem desc_anti (h : reaches A u v) : desc A X v ⊆ desc A X u := by
  intro x hx
  obtain ⟨hx,hv⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,h.trans hv⟩

theorem compact.no_sibling (hc : compact P H) (h₁ : (v,a) ∈ H.paths i)
    (h₂ : (v,b) ∈ H.paths i) (hp : reaches (H.paths i) a b) : a = b := by
  rcases Relation.ReflTransGen.cases_tail hp with he|⟨c,hc',he⟩
  · exact he.symm
  have ht : thin (H.paths i) := hc.single i
  obtain rfl := ht.parent h₂ he
  obtain ⟨t,ht⟩ := hc.acyclic
  exact ((ht _ (hc.sub i h₁)).not_ge ((reaches.mono hc' (hc.sub i)).le ht)).elim

theorem compact.desc_disjoint (hc : compact P H) (h₁ : (v,a) ∈ H.paths i)
    (h₂ : (v,b) ∈ H.paths i) (hne : a ≠ b) :
    Disjoint (desc (H.paths i) P.taxa a) (desc (H.paths i) P.taxa b) := by
  refine disjoint_left.mpr ?_
  intro x ha hb
  have ht : thin (H.paths i) := hc.single i
  rcases ht.comparable (mem_filter.mp ha).2 (mem_filter.mp hb).2 with hp|hp
  · exact hne (hc.no_sibling h₁ h₂ hp)
  · exact hne (hc.no_sibling h₂ h₁ hp).symm

theorem compact.desc_witness (hc : compact P H) (he : (v,a) ∈ H.paths i) :
    (desc (H.paths i) P.taxa a).Nonempty := by
  obtain ⟨x,hx,hp⟩ := (hc.image i he).2.2
  exact ⟨x,mem_filter.mpr ⟨hx,hp⟩⟩

theorem compact.fork_large (hc : compact P H) (hf : v ∈ forks H.G (H.paths i)) :
    2 ≤ (desc (H.paths i) P.taxa v).card := by
  have hd := (mem_filter.mp hf).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (post (H.paths i) v).card by omega)
  obtain ⟨b,hb,hne⟩ := exists_mem_ne hd a
  obtain ⟨x,hx⟩ := hc.desc_witness (mem_post.mp ha)
  obtain ⟨y,hy⟩ := hc.desc_witness (mem_post.mp hb)
  have hxy : x ≠ y := by
    rintro rfl
    exact disjoint_left.mp (hc.desc_disjoint (mem_post.mp hb) (mem_post.mp ha) hne) hy hx
  by_contra hn
  exact hxy (card_le_one_iff.mp (Nat.le_of_not_gt hn)
    (desc_anti (reaches.one (mem_post.mp ha)) hx) (desc_anti (reaches.one (mem_post.mp hb)) hy))

private theorem fork_strict (hc : compact P H) (hf : v ∈ forks H.G (H.paths i))
    (hp : reaches (H.paths i) v u)
    (hd : desc (H.paths i) P.taxa v = desc (H.paths i) P.taxa u) : v = u := by
  rcases Relation.ReflTransGen.cases_head hp with he|⟨a,ha,hp⟩
  · exact he
  obtain ⟨b,hb,hne⟩ := exists_mem_ne (mem_filter.mp hf).2 a
  obtain ⟨y,hy⟩ := hc.desc_witness (mem_post.mp hb)
  have hv := desc_anti (reaches.one (mem_post.mp hb)) hy
  rw [hd] at hv
  exact (disjoint_left.mp (hc.desc_disjoint (mem_post.mp hb) ha hne) hy (desc_anti hp hv)).elim

theorem fork_injective {P : Profile} {H : Coloured} (hc : compact P H) (i : Fin 4) :
    Set.InjOn (desc (H.paths i) P.taxa) (forks H.G (H.paths i)) := by
  intro v hv u hu hd
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (desc (H.paths i) P.taxa v).card from
    lt_of_lt_of_le Nat.zero_lt_two (hc.fork_large hv))
  have hy := hx
  rw [hd] at hy
  have ht : thin (H.paths i) := hc.single i
  rcases ht.comparable (mem_filter.mp hx).2 (mem_filter.mp hy).2 with hp|hp
  · exact fork_strict hc hv hp hd
  · exact (fork_strict hc hu hp hd.symm).symm

end MarkedSplits
