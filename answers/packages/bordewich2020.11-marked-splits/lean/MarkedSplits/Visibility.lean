module

public import MarkedSplits.Encode

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d p q u v w z : V} {e : Arc}
variable {s : Paint} {π : V → V} {i j : Fin 4}
variable {D : Instructions} {L : Position}

private theorem active_out (hc : compact P H) (hr : v ≠ H.G.root)
    (ht : v ∉ tips P.taxa) (hi : reaches (H.paths i) H.G.root v) :
    ∃ u, (v,u) ∈ H.paths i := by
  obtain ⟨z,_,hz⟩ := hi.incoming hr
  obtain ⟨x,hx,hp⟩ := (hc.image i hz).2.2
  rcases Relation.ReflTransGen.cases_head hp with he|⟨u,hu,_⟩
  · change v = .inl x at he
    exact (ht (he.symm ▸ tip_iff.mpr hx)).elim
  exact ⟨u,hu⟩

private theorem fork_link (hc : compact P H) (hb : bridged H D L) (hv : v ∈ H.G.vertices)
    (hr : v ≠ H.G.root) (ht : v ∉ tips P.taxa) :
    ∃ a b i j, a ≠ b ∧ (v,a) ∈ H.paths i ∧ (v,b) ∈ H.paths j ∧
      Joined D (slot L i v) (slot L j v) := by
  by_cases hh : v ∈ hidden H
  · exact hb v hh
  have hdeg := (hc.degree hv).2
  rw [ite_eq_right hr,ite_eq_right ht] at hdeg
  have hf : ¬ ∀ i, (post (H.paths i) v).card < 2 :=
    fun he => hh (mem_filter.mpr ⟨hv,hdeg,he⟩)
  push Not at hf
  obtain ⟨i,hi⟩ := hf
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (post (H.paths i) v).card by omega)
  obtain ⟨b,hb,hne⟩ := exists_mem_ne hi a
  exact ⟨a,b,i,i,hne.symm,mem_post.mp ha,mem_post.mp hb,.refl _⟩

private theorem binary_side {F : Finset V} (hf : F.card = 2) (ha : a ∈ F)
    (hb : b ∈ F) (hne : a ≠ b) (hc : c ∈ F) : c = a ∨ c = b := by
  by_cases h : c = a
  · exact .inl h
  have := card_erase_add_one ha
  exact .inr (card_le_one_iff.mp (show (F.erase a).card ≤ 1 by omega)
    (mem_erase.mpr ⟨h,hc⟩) (mem_erase.mpr ⟨hne.symm,hb⟩))

private theorem identify_step (hc : compact P H) (h : Accurate P H D L) (hb : bridged H D L)
    (hv : v ∈ H.G.vertices) (child : ∀ u, (v,u) ∈ H.G.arcs → identified H D L u) :
    identified H D L v := by
  by_cases hfix : v ∈ insert H.G.root (tips P.taxa)
  · exact fun i j _ _ => .seed (h.labels _ hfix i j)
  have hr : v ≠ H.G.root := fun he => hfix (mem_insert.mpr (.inl he))
  have ht : v ∉ tips P.taxa := fun hm => hfix (mem_insert_of_mem hm)
  have hd := (hc.degree hv).2
  rw [ite_eq_right hr,ite_eq_right ht] at hd
  obtain ⟨a,b,i,j,hne,ha,hb',hm⟩ := fork_link hc hb hv hr ht
  have pair (x : V) (k l : Fin 4) (hx : (v,x) ∈ H.paths k) (hy : (v,x) ∈ H.paths l) :
      Joined D (slot L k v) (slot L l v) := by
    refine (h.along (mem_inter.mpr ⟨hx,hy⟩)).mpr ?_
    exact child x (hc.sub k hx) k l ((hc.image k hx).2.1.tail hx) ((hc.image l hy).2.1.tail hy)
  have aligned (k : Fin 4) (hk : reaches (H.paths k) H.G.root v) :
      Joined D (slot L k v) (slot L i v) := by
    obtain ⟨u,hu⟩ := active_out hc hr ht hk
    rcases binary_side hd (mem_post.mpr (hc.sub i ha)) (mem_post.mpr (hc.sub j hb')) hne
      (mem_post.mpr (hc.sub k hu)) with rfl|rfl
    · exact pair _ k i hu ha
    exact (pair _ k j hu hb').trans hm.symm
  exact fun k l hk hl => (aligned k hk).trans (aligned l hl).symm

theorem reverse_identification {P : Profile} {H : Coloured} {D : Instructions} {L : Position}
    (hc : compact P H) (h : Accurate P H D L) (hb : bridged H D L) :
    ∀ v ∈ H.G.vertices, identified H D L v := by
  obtain ⟨t,ht⟩ := hc.acyclic
  intro v hv
  by_contra hn
  let S := H.G.vertices.filter fun u => ¬ identified H D L u
  obtain ⟨x,hx,hmax⟩ := S.exists_max_image t ⟨v,mem_filter.mpr ⟨hv,hn⟩⟩
  obtain ⟨hm,hno⟩ := mem_filter.mp hx
  apply hno
  apply identify_step hc h hb hm
  intro y hy
  by_contra hbad
  exact (ht _ hy).not_ge (hmax y (mem_filter.mpr ⟨(hc.ends _ hy).2,hbad⟩))

theorem bridge_reconstruction {P : Profile} {H : Coloured} {D : Instructions} {L : Position}
    (hc : compact P H) (h : Accurate P H D L) (hb : bridged H D L) :
    ∃ s, realization D L s ∧ shape P (splitGraph H s) ∧
      rank (splitGraph H s).G ≤ rank H.G ∧ ∀ v ∈ H.G.vertices, (copies H s v).card = 1 := by
  have hall := reverse_identification hc h hb
  have hF : Faithful P H D L := by
    refine ⟨h,?_⟩
    intro v hv
    obtain ⟨hv,hd,hp⟩ := mem_filter.mp hv
    obtain ⟨p,hm⟩ := card_pos.mp (show 0 < (pre H.G.arcs v).card by omega)
    obtain ⟨i,j,hne,he⟩ := hp p hm
    obtain ⟨hi,hj⟩ := mem_inter.mp he
    exact ⟨p,i,j,v,hne,he,hall v hv i j ((hc.image _ hi).2.1.tail hi)
      ((hc.image _ hj).2.1.tail hj),.refl⟩
  obtain ⟨s,hs,hshape,hr⟩ := port_reconstruction hc hF
  refine ⟨s,hs,hshape,hr,?_⟩
  intro v hv
  refine Nat.le_antisymm (card_le_one_iff.mpr ?_) (hc.positive_copies hv s)
  intro a b ha hb
  obtain ⟨i,hi,rfl⟩ := mem_copies.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_copies.mp hb
  exact (hs _ _ _ _).mpr (hall v hv i j hi hj)

theorem bridge_budget {P : Profile} {H : Coloured} (hc : compact P H) (L : Position) :
    ∃ D, Accurate P H D L ∧ bridged H D L ∧ (clues P H.G D L).card ≤ (hidden H).card := by
  have hchoice (v : hidden H) : ∃ a b i j, i ≠ j ∧ a ≠ b ∧
      (v.val,a) ∈ H.paths i ∧ (v.val,b) ∈ H.paths j := by
    obtain ⟨_,hd,hf⟩ := mem_filter.mp v.property
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (post H.G.arcs v.val).card by omega)
    obtain ⟨b,hb,hne⟩ := exists_mem_ne (show 1 < (post H.G.arcs v.val).card by omega) a
    obtain ⟨i,hi⟩ := hc.used (mem_post.mp ha)
    obtain ⟨j,hj⟩ := hc.used (mem_post.mp hb)
    refine ⟨a,b,i,j,?_,hne.symm,hi,hj⟩
    rintro rfl
    exact hne (card_le_one_iff.mp (Nat.le_of_lt_succ (hf i))
      (mem_post.mpr hj) (mem_post.mpr hi))
  choose a b i j hab using hchoice
  let seed (v : hidden H) := (slot L (i v) v.val,slot L (j v) v.val)
  let S := (hidden H).attach.image seed
  have honest (x y : Slot) (h : (x,y) ∈ S) : actual L x = actual L y := by
    obtain ⟨v,_,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simp
  obtain ⟨D,hD,hseed⟩ := accurate_code hc L S honest
  have sub : clues P H.G D L ⊆ S := by
    rw [clues,hseed]
    exact fun _ he => (mem_union.mp (mem_sdiff.mp he).1).resolve_right (mem_sdiff.mp he).2
  refine ⟨D,hD,?_,(card_le_card sub).trans (card_image_le.trans ?_)⟩
  · intro v hv
    let x : hidden H := ⟨v,hv⟩
    refine ⟨a x,b x,i x,j x,(hab x).2.1,(hab x).2.2.1,(hab x).2.2.2,.seed ?_⟩
    rw [hseed]
    exact mem_union_left _ (mem_image.mpr ⟨x,mem_attach _ _,rfl⟩)
  rw [card_attach]

theorem tight_empty_code {P : Profile} {H : Coloured} (hc : compact P H) (L : Position)
    (hh : hidden H = ∅) :
    ∃ D s, D.seeds = compulsory P H.G L ∧ Accurate P H D L ∧ realization D L s ∧
      shape P (splitGraph H s) ∧ rank (splitGraph H s).G ≤ rank H.G ∧
      ∀ v ∈ H.G.vertices, (copies H s v).card = 1 := by
  obtain ⟨D,hD,hs⟩ := accurate_code hc L ∅ (fun _ _ h => (notMem_empty _ h).elim)
  have hb : bridged H D L := by simp [bridged,hh]
  obtain ⟨s,hs',hr⟩ := bridge_reconstruction hc hD hb
  exact ⟨D,s,by simpa only [empty_union] using hs,hD,hs',hr⟩

theorem exact_bridge_rank {P : Profile} {H : Coloured} {D : Instructions} {L : Position}
    (hc : compact P H) (h : Accurate P H D L) (hb : bridged H D L) :
    ∃ s, realization D L s ∧ shape P (splitGraph H s) ∧
      rank (splitGraph H s).G = rank H.G ∧ ∀ v ∈ H.G.vertices, (copies H s v).card = 1 := by
  obtain ⟨s,hr,hshape,hle,hcopies⟩ := bridge_reconstruction hc h hb
  have hinj : ∀ i j v w, s i v = s j w → v = w := by
    intro i j v w he
    simpa only [actual_slot] using closure_sound h ((hr i j v w).mp he)
  have hcard : (splitGraph H s).G.vertices.card = H.G.vertices.card := by
    have hd : Set.PairwiseDisjoint (H.G.vertices : Set V) (copies H s) := by
      intro v _ w _ hne
      apply disjoint_left.mpr
      intro z hv hw
      obtain ⟨i,_,rfl⟩ := mem_copies.mp hv
      obtain ⟨j,_,he⟩ := mem_copies.mp hw
      exact hne (hinj i j v w he.symm)
    change (H.G.vertices.biUnion (copies H s)).card = _
    rw [card_biUnion hd,sum_congr rfl hcopies]
    simp
  let f (e : Arc) := if he : e ∈ H.G.arcs then
    let i := (hc.used he).choose
    (s i e.1,s i e.2) else e
  have defn (e : Arc) (he : e ∈ H.G.arcs) :
      ∃ i, e ∈ H.paths i ∧ f e = (s i e.1,s i e.2) := by
    exact ⟨_,(hc.used he).choose_spec,by simp [f,he]⟩
  have hbound : H.G.arcs.card ≤ (splitGraph H s).G.arcs.card := by
    apply card_le_card_of_injOn f
    · intro e he
      obtain ⟨i,hi,he'⟩ := defn e he
      rw [he']
      exact mem_arcs.mpr ⟨i,mem_wires.mpr ⟨e.1,e.2,hi,rfl⟩⟩
    intro e he a ha hfa
    obtain ⟨i,_,hi⟩ := defn e he
    obtain ⟨j,_,hj⟩ := defn a ha
    rw [hi,hj] at hfa
    exact Prod.ext (hinj _ _ _ _ (Prod.mk.inj hfa).1) (hinj _ _ _ _ (Prod.mk.inj hfa).2)
  refine ⟨s,hr,hshape,Nat.le_antisymm hle ?_,hcopies⟩
  unfold rank
  omega

end MarkedSplits
