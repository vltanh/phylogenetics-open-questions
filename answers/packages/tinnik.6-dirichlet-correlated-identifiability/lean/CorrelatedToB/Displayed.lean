module

public import CorrelatedToB.Detection

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Allman2023 Finset Filter Topology
open scoped Classical

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
  {N : RootedNetwork V E X}


omit [Fintype E] in
/-- `lem:display` Every binary parent choice displays exactly one quartet on each set of four. -/
theorem switch_quartet (hN : N.IsPhylogenetic) (hb : N.IsBinary) (c : N.ParentChoice)
    (q : Finset X) (hq : q.card = 4) :
    ∃! s, s ∈ treesOn q ∧ Displays (N.displayedSides c) s := by
  have hn : Nonempty X := by
    obtain ⟨x,_⟩ := card_pos.mp (by omega : 0 < q.card)
    exact ⟨x⟩
  have hdel := isDeletion_deletedArcs hN c
  have hroot : taxaBelowOff N (N.deletedArcs c) q N.root = q :=
    filter_true_of_mem fun x _ => hdel.root_reachesOff hN (N.leaf x)
  have hT : HasUniqueParentsBelow N (N.deletedArcs c) q N.root :=
    fun _ _ _ _ _ _ hf hg ha hb => eq_of_notMem_deletedArcs hN hf hg (ha.trans hb.symm)
  rcases isTreelikeOff_or_starOff hN hdel hq hT (by rw [hroot,hq]; decide)
    (fun h => by rw [hroot,hq] at h; contradiction) with ⟨s,hs,e,he⟩ | ⟨v,hv⟩
  · have hd := InPassing.displays_displayedSides_of_splitOffAt hN c (Set.Subset.rfl) he
    exact ⟨s,⟨hs,hd⟩,fun t h => (isUnrootedTree_displayedSides hN c).displays_unique
      h.2 hd ((mem_treesOn.mp h.1).trans (mem_treesOn.mp hs).symm)⟩
  have hl := hv.four_le_degree hN hq
  have hu := degree_le_three_of_isBinary hN hb v
  omega

/-- `lem:display` Deleted arcs of zero mass preserve any forced displayed split. -/
theorem displayed_split (hN : N.IsPhylogenetic) (θ : MetricData E) (hθ : N.IsNormalized θ)
    (D : Set E) (hz : ∀ f ∈ D, θ.inheritance f = 0) (e : E) (s : QuartetTree X)
    (hs : N.SplitOffAt D e s) :
    displaysCF N θ s = 1 ∧ ∀ r ∈ s.alternatives, displaysCF N θ r = 0 := by
  have hn : Nonempty X := by
    obtain ⟨x,_⟩ := card_pos.mp (by rw [s.card_taxa]; decide : 0 < s.taxa.card)
    exact ⟨x⟩
  have ha (c : N.ParentChoice) (hc : N.choiceWeight θ c ≠ 0) : Displays (N.displayedSides c) s := by
    refine InPassing.displays_displayedSides_of_splitOffAt hN c ?_ hs
    intro f hf h he
    apply hc
    exact prod_eq_zero (mem_univ ⟨_,h⟩) (by rw [he,hz f hf])
  unfold displaysCF displayCF
  constructor
  · rw [← sum_choiceWeight hN hθ]
    exact sum_congr rfl fun c _ => by
      by_cases hc : N.choiceWeight θ c = 0
      · simp [hc]
      simp [ha c hc]
  intro r hr
  refine sum_eq_zero fun c _ => ?_
  split
  next hd =>
    by_contra hc
    obtain ⟨he,hnr⟩ := QuartetTree.mem_alternatives.mp hr
    exact hnr ((isUnrootedTree_displayedSides hN c).displays_unique hd (ha c hc) he)
  next => rfl

/-- `lem:display` The displayed tree factors satisfy the sufficient properties. -/
theorem displayed_family (hN : N.IsPhylogenetic) :
    Family N (displaysCF N) := by
  refine ⟨?_,?_,?_⟩
  · intro d s
    unfold displaysCF displayCF
    refine Finset.analyticOnNhd_fun_sum _ fun c _ => ?_
    by_cases h : Displays (N.displayedSides c) s
    · simp only [h, ↓reduceIte, choiceWeight]
      exact Finset.analyticOnNhd_fun_prod _ fun v _ =>
        analyticOnNhd_coordMetric_inheritance N d _
    simp only [h, ↓reduceIte]
    exact analyticOnNhd_const
  · intro θ hθ s hs r hr t ht
    obtain ⟨e,he⟩ := (inducedCutSplit_iff_exists_splitOffAt hN s).mp hs
    have h := (displayed_split hN θ hθ.isNormalized ∅ (by simp) e s he).2
    exact (h r hr).trans (h t ht).symm
  intro θ _ c s hs r hr
  have hn : Nonempty X := by
    obtain ⟨x,_⟩ := card_pos.mp (by rw [s.card_taxa]; decide : 0 < s.taxa.card)
    exact ⟨x⟩
  have hw (u : N.ParentChoice) (hu : u ≠ c) : N.choiceWeight (N.choiceMetric θ c) u = 0 := by
    obtain ⟨v,hv⟩ : ∃ v, u v ≠ c v := by
      by_contra! he
      exact hu (funext he)
    unfold choiceWeight
    exact prod_eq_zero (mem_univ v) (choiceMetric_inheritance_of_mem θ
      (mem_deletedArcs_of_ne (u v).property (fun h => hv (Subtype.ext h))))
  have hne : ¬ Displays (N.displayedSides c) r := by
    obtain ⟨hrt,hnr⟩ := QuartetTree.mem_alternatives.mp hr
    exact fun h => hnr ((isUnrootedTree_displayedSides hN c).displays_unique h hs hrt)
  have hsum := sum_choiceWeight hN (isNormalized_choiceMetric hN θ c)
  rw [sum_eq_single c (fun u _ hu => hw u hu) (by simp)] at hsum
  unfold displaysCF displayCF
  rw [sum_eq_single c (fun u _ hu => by simp [hw u hu]) (by simp),
      sum_eq_single c (fun u _ hu => by simp [hw u hu]) (by simp)]
  simp [hs,hne,hsum]

end CorrelatedToB
