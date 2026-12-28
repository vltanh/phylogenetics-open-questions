module

public import MarkedSplits.Closure
public import Mathlib.Data.Fintype.EquivFin

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d p q u v w z : V} {e : Arc}
variable {s : Paint} {π : V → V} {i j : Fin 4}
variable {D : Instructions} {L : Position}

private theorem local_tag {d : ℕ} (hd : 0 < d) (S : Finset V) (hs : S.card ≤ d) :
    ∃ f : V → Fin d, ∀ u ∈ S, ∀ v ∈ S, (f u = f v ↔ u = v) := by
  let f (v : V) := if h : v ∈ S then Fin.castLE hs (S.equivFin ⟨v,h⟩) else ⟨0,hd⟩
  refine ⟨f,?_⟩
  intro u hu v hv
  refine ⟨fun h => ?_,fun h => congrArg f h⟩
  simp only [f,dite_eq_left hu,dite_eq_left hv] at h
  exact congrArg Subtype.val (S.equivFin.injective (Fin.castLE_injective hs h))

private theorem ports_exist (hc : compact P H) :
    ∃ (α : V → V → Fin 4) (β : V → V → Fin 2),
      (∀ v a b, (a,v) ∈ H.G.arcs → (b,v) ∈ H.G.arcs → (α v a = α v b ↔ a = b)) ∧
      (∀ v a b, (v,a) ∈ H.G.arcs → (v,b) ∈ H.G.arcs → (β v a = β v b ↔ a = b)) := by
  have hp (v : V) : (pre H.G.arcs v).card ≤ 4 := by
    let f (a : V) := if h : (a,v) ∈ H.G.arcs then (hc.used h).choose else 0
    have hf (a : V) (ha : a ∈ pre H.G.arcs v) : (a,v) ∈ H.paths (f a) := by
      simp only [f,dite_eq_left (mem_pre.mp ha)]
      exact (hc.used (mem_pre.mp ha)).choose_spec
    rw [← card_fin 4]
    refine card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_
    intro a ha b hb he
    have hm := hf a ha
    rw [he] at hm
    have ht : thin (H.paths (f b)) := hc.single _
    exact ht.parent hm (hf b hb)
  have hq (v : V) : (post H.G.arcs v).card ≤ 2 := by
    by_cases hm : v ∈ H.G.vertices
    · rw [(hc.degree hm).2]
      split_ifs <;> decide
    have he : post H.G.arcs v = ∅ := eq_empty_of_forall_notMem fun _ hx =>
      hm (hc.ends _ (mem_post.mp hx)).1
    simp [he]
  choose α hα using fun v => local_tag (by decide : 0 < 4) _ (hp v)
  choose β hβ using fun v => local_tag (by decide : 0 < 2) _ (hq v)
  exact ⟨α,β,fun v a b ha hb => hα v a (mem_pre.mpr ha) b (mem_pre.mpr hb),
    fun v a b ha hb => hβ v a (mem_post.mpr ha) b (mem_post.mpr hb)⟩

@[simp] theorem forced_pair (P : Profile) (G : Graph) (L : Position) (i j : Fin 4)
    (hv : v ∈ insert G.root (tips P.taxa)) : (slot L i v,slot L j v) ∈ compulsory P G L := by
  exact mem_biUnion.mpr ⟨v,hv,mem_image.mpr ⟨(i,j),by simp,rfl⟩⟩

private theorem forced_honest {a b : Slot} (h : (a,b) ∈ compulsory P G L) :
    actual L a = actual L b := by
  obtain ⟨v,_,hm⟩ := mem_biUnion.mp h
  obtain ⟨⟨i,j⟩,_,he⟩ := mem_image.mp hm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  simp

theorem accurate_code {P : Profile} {H : Coloured} (hc : compact P H) (L : Position)
    (S : Finset (Slot × Slot))
    (h : ∀ a b, (a,b) ∈ S → actual L a = actual L b) :
    ∃ D, Accurate P H D L ∧ D.seeds = S ∪ compulsory P H.G L := by
  obtain ⟨α,β,hα,hβ⟩ := ports_exist hc
  let D : Instructions := {
    edges := fun i => (H.paths i).image (move L i)
    source := fun i e => β ((L i).symm e.1) ((L i).symm e.2)
    target := fun i e => α ((L i).symm e.2) ((L i).symm e.1)
    seeds := S ∪ compulsory P H.G L }
  refine ⟨D,⟨fun _ => rfl,?_,?_,?_,?_⟩,rfl⟩
  · rintro i j ⟨a,b⟩ he ⟨c,d⟩ hf hab
    change b = d at hab
    subst d
    simpa only [D,move,Equiv.symm_apply_apply] using hα b a c (hc.sub i he) (hc.sub j hf)
  · rintro i j ⟨a,b⟩ he ⟨c,d⟩ hf hab
    change a = c at hab
    subst c
    simpa only [D,move,Equiv.symm_apply_apply] using hβ a b d (hc.sub i he) (hc.sub j hf)
  · intro a b hab
    exact (mem_union.mp hab).elim (h a b) forced_honest
  · intro v hv i j
    exact mem_union_right _ (forced_pair _ _ _ _ _ hv)

theorem instructions_of_cover {P : Profile} {H : Coloured} (hc : compact P H) (L : Position)
    (S : Finset (Slot × Slot))
    (h : ∀ a b, (a,b) ∈ S → actual L a = actual L b)
    (cover : ∀ v ∈ conflicts H, ∃ p i j w, i ≠ j ∧ (p,v) ∈ H.paths i ∩ H.paths j ∧
      (slot L i w,slot L j w) ∈ S ∪ compulsory P H.G L ∧ undirected (H.paths i ∩ H.paths j) w v) :
    ∃ D, Faithful P H D L ∧ clues P H.G D L ⊆ S := by
  obtain ⟨D,hD,hseed⟩ := accurate_code hc L S h
  refine ⟨D,⟨hD,?_⟩,?_⟩
  · intro v hv
    obtain ⟨p,i,j,w,hij,huse,hm,hw⟩ := cover v hv
    exact ⟨p,i,j,w,hij,huse,.seed (hseed.symm ▸ hm),hw⟩
  rw [clues,hseed]
  intro e he
  exact (mem_union.mp (mem_sdiff.mp he).1).resolve_right (mem_sdiff.mp he).2

theorem seed_budget {P : Profile} {H : Coloured} (hc : compact P H) (L : Position) :
    ∃ D, Faithful P H D L ∧ (clues P H.G D L).card ≤ rank H.G := by
  have pair (v : conflicts H) : ∃ p i j, i ≠ j ∧ (p,v.val) ∈ H.paths i ∩ H.paths j := by
    obtain ⟨_,hp,h⟩ := mem_filter.mp v.property
    obtain ⟨p,hm⟩ := card_pos.mp (show 0 < (pre H.G.arcs v.val).card by omega)
    exact ⟨p,h p hm⟩
  choose p i j hp using pair
  let seed (v : conflicts H) := (slot L (i v) v.val,slot L (j v) v.val)
  let S := (conflicts H).attach.image seed
  have honest (a b : Slot) (h : (a,b) ∈ S) : actual L a = actual L b := by
    obtain ⟨v,_,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simp
  have cover : ∀ v ∈ conflicts H, ∃ p i j w, i ≠ j ∧ (p,v) ∈ H.paths i ∩ H.paths j ∧
      (slot L i w,slot L j w) ∈ S ∪ compulsory P H.G L ∧ undirected (H.paths i ∩ H.paths j) w v := by
    intro v hv
    let x : conflicts H := ⟨v,hv⟩
    exact ⟨p x,i x,j x,v,(hp x).1,(hp x).2,mem_union_left _
      (mem_image.mpr ⟨x,mem_attach _ _,rfl⟩),.refl⟩
  obtain ⟨D,hD,hs⟩ := instructions_of_cover hc L S honest cover
  refine ⟨D,hD,(card_le_card hs).trans (card_image_le.trans ?_)⟩
  rw [card_attach]
  exact conflict_cap hc

theorem coded_witness {P : Profile} {H : Coloured} (hc : compact P H) (L : Position) :
    ∃ D s, Faithful P H D L ∧ (clues P H.G D L).card ≤ rank H.G ∧ realization D L s ∧
      shape P (splitGraph H s) ∧ rank (splitGraph H s).G ≤ rank H.G := by
  obtain ⟨D,hD,hb⟩ := seed_budget hc L
  obtain ⟨s,hs,hsh,hr⟩ := port_reconstruction hc hD
  exact ⟨D,s,hD,hb,hs,hsh,hr⟩

theorem serial_bound {P : Profile} {H : Coloured} (hc : compact P H) (i : Fin 4) :
    (serial H i).card ≤ rank H.G := by
  apply missing_forks_bound hc _ i (filter_subset _ _)
  intro v hv
  obtain ⟨hv,hr,hd⟩ := mem_filter.mp hv
  have hle := card_le_card (post_mono (hc.sub i) v)
  rw [hd] at hle
  refine ⟨?_,by omega⟩
  have hdeg := (hc.degree hv).2
  rw [ite_eq_right hr] at hdeg
  split at hdeg <;> omega

theorem partial_code {P : Profile} {H : Coloured} (hc : compact P H) (L : Position)
    (R : Finset V) (hR : R ⊆ conflicts H) :
    ∃ D s, Accurate P H D L ∧ (clues P H.G D L).card ≤ R.card ∧ realization D L s ∧
      shape P (splitGraph H s) ∧
      rank (splitGraph H s).G ≤ rank H.G + ((conflicts H).card - R.card) := by
  have pair (v : R) : ∃ p i j, i ≠ j ∧ (p,v.val) ∈ H.paths i ∩ H.paths j := by
    obtain ⟨_,hp,h⟩ := mem_filter.mp (hR v.property)
    obtain ⟨p,hm⟩ := card_pos.mp (show 0 < (pre H.G.arcs v.val).card by omega)
    exact ⟨p,h p hm⟩
  choose p i j hp using pair
  let seed (v : R) := (slot L (i v) v.val,slot L (j v) v.val)
  let S := (R).attach.image seed
  have honest (a b : Slot) (h : (a,b) ∈ S) : actual L a = actual L b := by
    obtain ⟨v,_,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simp
  obtain ⟨D,hD,hseed⟩ := accurate_code hc L S honest
  obtain ⟨s,hs,hshape,hr⟩ := port_defect hc hD
  have sub : clues P H.G D L ⊆ S := by
    rw [clues,hseed]
    exact fun _ he => (mem_union.mp (mem_sdiff.mp he).1).resolve_right (mem_sdiff.mp he).2
  refine ⟨D,s,hD,(card_le_card sub).trans (card_image_le.trans ?_),hs,hshape,hr.trans ?_⟩
  · rw [card_attach]
  have rem : unresolved H D L ⊆ conflicts H \ R := by
    intro v hv
    obtain ⟨hm,hn⟩ := mem_filter.mp hv
    refine mem_sdiff.mpr ⟨hm,fun hv => hn ?_⟩
    let x : R := ⟨v,hv⟩
    refine ⟨p x,i x,j x,(hp x).1,(hp x).2,.seed ?_⟩
    rw [hseed]
    exact mem_union_left _ (mem_image.mpr ⟨x,mem_attach _ _,rfl⟩)
  have hcard := card_le_card rem
  have : (conflicts H \ R).card + R.card = (conflicts H).card :=
    card_sdiff_add_card_eq_card hR
  omega

end MarkedSplits
