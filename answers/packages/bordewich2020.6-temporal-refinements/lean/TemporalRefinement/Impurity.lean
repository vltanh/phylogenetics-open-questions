module

public import TemporalRefinement.Clashes

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}


theorem path.trace (p : path E a b) (q : ∀ e ∈ E, path E a e.1 → path E e.2 b → e ∈ F) :
    path F a b := by
  induction p with
  | refl => exact path.refl _
  | @tail x y hp he ih =>
    have hl := ih fun e he' hu hv => q e he' hu (hv.trans (path.step he))
    exact hl.trans (path.step (q (x,y) he hp (path.refl _)))

theorem Dirty.mono (h : Tracks P E) (hr : Reduced P) (hf : F ⊆ E)
    (p : Dirty P F a b) : Dirty P E a b := by
  obtain ⟨hp,t,ht,C,hc,D,hd,ha,hb,hb',z,hz,hz',hn⟩ := p
  refine ⟨hp.subset hf,t,ht,C,hc,D,hd,ha,hb,hb',z,hz,hz',?_⟩
  exact fun hh => hn (h.between hr hf hp hh.1 hh.2)

theorem Dirty.ends (h : Tracks P E) (p : Dirty P E a b) :
    a ∈ P.taxa ∧ b ∈ P.taxa ∧ a ≠ b := by
  obtain ⟨hp,t,ht,C,hc,D,hd,ha,hb,_⟩ := p
  have hn : a ≠ b := fun he => ha (he.symm ▸ hb)
  rcases Relation.ReflTransGen.cases_head hp with he | ⟨z,hz,hz'⟩
  · exact (hn he).elim
  obtain ⟨haa,hzz⟩ := h.ends _ hz
  exact ⟨haa,h.finish hz' hzz,hn⟩

theorem Dirty.detect (h : Tracks P T) (hr : Reduced P) (htc : Clean P T)
    (p : Dirty P E a b) : ∃ e ∈ E \ T, path E a e.1 ∧ path E e.2 b := by
  by_contra! hh
  have hp : path (E ∩ T) a b := by
    apply p.1.trace
    intro e he ha hb
    refine mem_inter.mpr ⟨he,?_⟩
    by_contra hn
    exact hh _ (mem_sdiff.mpr ⟨he,hn⟩) ha hb
  obtain ⟨_,t,ht,C,hc,D,hd,ha,hb,hb',z,hz,hz',hn⟩ := p
  apply htc a b
  refine ⟨hp.subset inter_subset_right,t,ht,C,hc,D,hd,ha,hb,hb',z,hz,hz',?_⟩
  intro hh
  obtain ⟨h1,h2⟩ := h.between hr inter_subset_right hp hh.1 hh.2
  exact hn ⟨h1.subset inter_subset_left,h2.subset inter_subset_left⟩

theorem ends_cut (h : Tracks P E) (p : Dirty P E a b) :
    (E.filter fun e => e.2 ≠ b).card + 1 = E.card := by
  rcases Relation.ReflTransGen.cases_tail p.1 with he | ⟨z,_,hz⟩
  · exact ((p.ends h).2.2 he.symm).elim
  have heq : (E.filter fun e => e.2 ≠ b) = E.erase (z,b) := by
    ext e
    rw [mem_filter,mem_erase]
    constructor
    · exact fun hh => ⟨fun he => hh.2 (congrArg Prod.snd he),hh.1⟩
    exact fun hh => ⟨hh.2,fun he => hh.1 (h.inc hh.2 hz he)⟩
  rw [heq,card_erase_add_one hz]

theorem cut_reduces (h : Tracks P E) (hr : Reduced P) (ht : Tracks P T) (hc : Clean P T)
    (p : Dirty P E a b) (early : ∀ i j, Dirty P E i j → level P b ≤ level P j) :
    (defects P (E.filter fun e => e.2 ≠ b) \ T).card < (defects P E \ T).card := by
  let F := E.filter fun e => e.2 ≠ b
  have hf : F ⊆ E := filter_subset _ _
  obtain ⟨e,he,ha,hb⟩ := p.detect ht hr hc
  obtain ⟨he',hn⟩ := mem_sdiff.mp he
  have hd : e ∈ defects P E \ T := mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨he',a,b,p,ha,hb⟩,hn⟩
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro g hg
    obtain ⟨hg',hn'⟩ := mem_sdiff.mp hg
    obtain ⟨hg'',i,j,hij,h1,h2⟩ := mem_filter.mp hg'
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hf hg'',i,j,hij.mono h hr hf,
      h1.subset hf,h2.subset hf⟩,hn'⟩
  intro hsub
  obtain ⟨hef,i,j,hij,_,h2⟩ := mem_filter.mp (mem_sdiff.mp (hsub hd)).1
  have hpos := early i j (hij.mono h hr hf)
  have hbj : path E b j := by
    rcases h.fork hb (h2.subset hf) with heq | heq
    · exact heq
    by_cases hjb : j = b
    · rw [hjb];exact path.refl _
    exact (not_le_of_gt ((h.along heq).level_lt hr
      (h.finish (h2.subset hf) (h.ends _ he').2) (h.finish hb (h.ends _ he').2) hjb) hpos).elim
  have path' := (h.between hr hf h2 hb hbj).1
  rcases Relation.ReflTransGen.cases_tail path' with hh | ⟨v,_,hv⟩
  · exact (mem_filter.mp hef).2 hh.symm
  exact (mem_filter.mp hv).2 rfl

end TemporalRefinement
