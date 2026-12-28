module

public import AnomalyScore.ObjectiveDefs
public import AnomalyScore.Signal

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

open scoped Classical

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

variable {V E : Type*} {N : RootedNetwork V E X} {R T : Finset (Finset X)}
  {w : QuartetTree X → ℝ} {δ : ℝ}

theorem displays_one (T : Finset (Finset X)) (s : QuartetTree X) :
    Displays T s ↔ geneContribution T s = 1 := by
  unfold geneContribution
  split_ifs <;> norm_num <;> assumption

/-- `lem:discount` Discounting displayed topologies preserves cut exchangeability. -/
theorem discount_invariant (hN : N.IsPhylogenetic) (he : CutExchangeable N w) (δ : ℝ) :
    CutExchangeable N (discount (treeOfBlobs N) w δ) := by
  intro s t a b ha hb ht hcut
  have heq := he s t a b ha hb ht hcut
  obtain ⟨A,hA,ha',hb',hd⟩ := hcut
  let : Nonempty X := ⟨a⟩
  have hc : Aᶜ.Nonempty := by
    have hp : (s.taxa.erase a).Nonempty := by
      rw [← card_pos,card_erase_of_mem ha,s.card_taxa]
      decide
    obtain ⟨i,hi⟩ := hp
    exact ⟨i,mem_compl.mpr (fun hm => disjoint_left.mp hd hm hi)⟩
  have hmem : A ∈ treeOfBlobs N := mem_filter.mpr ⟨mem_univ _,⟨_,ha'⟩,hc,hA⟩
  have hg := geneContribution_eq_of_replace (treeOfBlobs_isUnrootedTree hN) hmem ha' hb'
    ha hb (fun _ hx hn hin => disjoint_left.mp hd hin (mem_erase.mpr ⟨hn,hx⟩)) ht
  have hdisp : Displays (treeOfBlobs N) s ↔ Displays (treeOfBlobs N) t := by
    rw [displays_one,displays_one,hg]
  simp only [discount,heq,hdisp]

/-- `lem:discount` The discount charges each common displayed topology once. -/
theorem discount_score (R T : Finset (Finset X)) (w : QuartetTree X → ℝ) (δ : ℝ) :
    quartetSupport (discount R w δ) T =
      quartetSupport w T - (commonVotes R T).card * δ := by
  unfold quartetSupport commonVotes
  rw [← sum_boole, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  by_cases hs : Displays T s <;> by_cases hr : Displays R s <;> simp [discount,hs,hr]

theorem more_matches (hR : IsUnrootedTree R) (hT : IsUnrootedTree T)
    (hbad : ¬ R ⊆ T) {U : Finset (Finset X)} (hU : R ⊆ U) :
    (commonVotes R T).card + 1 ≤ (commonVotes R U).card := by
  have hu : ∀ s : QuartetTree X, Displays R s → Displays U s :=
    fun _ ⟨a,ha,he⟩ => ⟨_,hU ha,he⟩
  apply card_lt_card
  constructor
  · intro s hs
    obtain ⟨_,hr,_⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_univ _, hr, hu _ hr⟩
  · intro hc
    exact hbad (subset_of_forall_displays hT hR fun s hs =>
      (mem_filter.mp (hc (mem_filter.mpr ⟨mem_univ _,hs,hu s hs⟩))).2.2)

theorem support_mono (hw : ∀ s, 0 ≤ w s) (hs : T ⊆ R) :
    quartetSupport w T ≤ quartetSupport w R := by
  refine sum_le_sum ?_
  intro s _
  by_cases hd : Displays T s
  · have hr : Displays R s := by
      obtain ⟨A,ha,hq⟩ := hd
      exact ⟨A,hs ha,hq⟩
    simp [hd,hr]
  · rw [ite_eq_right hd]
    split
    · exact hw s
    · exact le_rfl

/-- `thm:penalty` Any tree within a tolerance below each true margin retains every true split. -/
theorem penalty (hN : N.IsPhylogenetic) (hw : ∀ s, 0 ≤ w s)
    (he : CutExchangeable N w) (hδ : 0 ≤ δ) (hsep : Separation (treeOfBlobs N) w δ)
    (ht : Near w δ T) : IsResolutionOf T (treeOfBlobs N) := by
  refine ⟨ht.1, ?_⟩
  by_contra hbad
  have hp : Nonempty X := by
    obtain ⟨A,hA,_⟩ := not_subset.mp hbad
    obtain ⟨x,_⟩ := (mem_filter.mp hA).2.1
    exact ⟨x⟩
  let R := treeOfBlobs N
  have hR := treeOfBlobs_isUnrootedTree hN
  let f := discount R w δ
  have hf (s : QuartetTree X) : 0 ≤ f s := by
    by_cases hs : Displays R s
    · obtain ⟨t,ht'⟩ : s.alternatives.Nonempty := by
        rw [← card_pos, s.card_alternatives]
        decide
      rw [show f s = w s - δ from ite_eq_left hs]
      linarith [hw t,hsep s hs t ht']
    · simpa only [f,discount,ite_eq_right hs] using hw s
  have hg : ∀ s, Displays R s → ∀ t ∈ s.alternatives, f t < f s := by
    intro s hs t hm
    have hn : ¬ Displays R t := fun h =>
      (QuartetTree.mem_alternatives.mp hm).2 (hR.displays_unique h hs
        (QuartetTree.mem_alternatives.mp hm).1)
    simp only [f,discount,ite_eq_left hs,ite_eq_right hn]
    linarith [hsep s hs t hm]
  let F := univ.filter (fun U : Finset (Finset X) => IsUnrootedTree U)
  have hmem (U : Finset (Finset X)) (h : IsUnrootedTree U) : U ∈ F :=
    mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨U,hU,hmax⟩ := exists_max_image F (quartetSupport f) ⟨_,hmem _ hR⟩
  have hu := (mem_filter.mp hU).2
  have hkeep := theorem3_1 hN f hf hg (discount_invariant hN he δ) hu
    (fun U' h => hmax _ (hmem U' h))
  have hl : quartetSupport f T < quartetSupport f U := by
    by_contra! h
    exact hbad (theorem3_1 hN f hf hg (discount_invariant hN he δ) ht.1
      (fun T' h' => (hmax _ (hmem T' h')).trans h))
  have hc : ((commonVotes R T).card : ℝ) + 1 ≤ (commonVotes R U).card := by
    exact_mod_cast more_matches hR ht.1 hbad hkeep
  dsimp only [f] at hl
  rw [discount_score,discount_score] at hl
  obtain ⟨B,hb,hs⟩ := binary_extension hu
  linarith [mul_le_mul_of_nonneg_right hc hδ,ht.2 _ hb,support_mono hw hs]

end AnomalyScore
