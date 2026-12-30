module

public import CorrelatedToB.Transfer

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Finset Filter Topology
open scoped Classical

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
  {N : RootedNetwork V E X}
  {θ : MetricData E} {ρ : V → ℝ} {v : V}

omit [Fintype V] in
theorem independent_support (hθ : N.IsMetric θ) {u : ℝ} {F : Finset (Finset X)}
    {bot : E → Finset (Finset X)} (h : allocationFactor N θ u F v bot ≠ 0) :
    0 < allocationFactor N θ 0 F v bot := by
  obtain ⟨a,ha,hm⟩ := exists_ne_zero_of_sum_ne_zero h
  unfold allocationFactor
  refine sum_pos' (fun i _ => ?_) ⟨a,ha,?_⟩
  · split
    · exact allocationWeight_nonneg le_rfl zero_le_one (fun e => (inheritance_pos hθ e.val).le) i
    exact le_rfl
  split
  · rw [allocationWeight_rho_zero]
    exact prod_pos fun i _ => inheritance_pos hθ _
  next hn => exact absurd (ite_eq_right hn) hm

theorem local_term_nonneg (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ)
    (hr : inRange ρ) (bot top : E → Finset (Finset X)) (G : Finset (Finset X)) :
    0 ≤ localHistory N θ ρ bot top * kingmanAbsorption (arrivingForest N top N.root) G := by
  by_cases h : localHistory N θ ρ bot top = 0
  · rw [h,zero_mul]
  have h0 : historyWeight N θ 0 bot top ≠ 0 := by
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun v hv => ?_) (right_ne_zero_of_mul h)
    exact (independent_support hθ (prod_ne_zero_iff.mp (left_ne_zero_of_mul h) v hv)).ne'
  refine mul_nonneg ?_ (kingmanAbsorption_nonneg (good_arrivingForest_root hN h0).1.1 G)
  exact mul_nonneg (prod_nonneg fun v _ => allocationFactor_nonneg hθ (hr v) _ v bot)
    (prod_nonneg fun e _ => kingmanTransition_nonneg (length_nonneg hθ e) _ _)

/-- `lem:law` The history sum defines a probability law. -/
theorem local_dist (hN : N.IsPhylogenetic) (hb : N.IsBinary) [Nonempty X]
    (hθ : N.IsMetric θ) (hr : inRange ρ) :
    IsDist (localDist N θ ρ) := by
  exact ⟨fun G => sum_nonneg fun _ _ => sum_nonneg fun _ _ => local_term_nonneg hN hθ hr _ _ G,
    local_total hN hb hθ hr⟩

/-- `lem:law` Every binary hierarchy has positive probability. -/
theorem local_strict [Nonempty X] (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ) (hr : inRange ρ)
    {G : Finset (Finset X)} (hG : IsBinaryHierarchy G) :
    0 < localDist N θ ρ G := by
  have : Nonempty E := nonempty_arcs hN
  have ha (v : V) : ∃ e, v ≠ N.root → N.graph.target e = v := by
    by_cases hv : v = N.root
    · exact ⟨Classical.arbitrary E,fun h => absurd hv h⟩
    obtain ⟨e,he⟩ := exists_arc_into hN hv
    exact ⟨e,fun _ => he⟩
  choose p hp using ha
  let D := chainForest N p
  refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => local_term_nonneg hN hθ hr _ _ G)
    ⟨D,mem_univ _,sum_pos' (fun _ _ => local_term_nonneg hN hθ hr _ _ G) ⟨D,mem_univ _,?_⟩⟩
  refine mul_pos (mul_pos (prod_pos fun v hv => ?_) (prod_pos fun e _ => ?_)) ?_
  · exact allocationFactor_chain_pos hN hθ (hr v) hp (mem_erase.mp hv).1
  · rw [kingmanTransition_apply_self (isGoodForest_chainForest p e).1]
    exact Real.exp_pos _
  obtain ⟨hf,hl,ho⟩ := isGoodForest_iff_binaryHierarchy.mp hG
  rw [arrivingForest_chain_root hN hp]
  exact kingmanAbsorption_singletons_pos hf hl ho

/-- `lem:law` All quartet factors are strictly positive. -/
theorem local_full (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ)
    (hr : inRange ρ) (s : QuartetTree X) :
    0 < localCF N ρ θ s := by
  have : Nonempty X := by
    obtain ⟨x,_⟩ := card_pos.mp (by rw [s.card_taxa]; decide : 0 < s.taxa.card)
    exact ⟨x⟩
  obtain ⟨G,hG,h⟩ := exists_ne_zero_of_sum_ne_zero (nmscCF_pos hN hθ ⟨le_rfl,zero_le_one⟩ s).ne'
  unfold localCF displayCF
  refine sum_pos' (fun H _ => ?_) ⟨G,hG,?_⟩
  · split
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => local_term_nonneg hN hθ hr _ _ H
    exact le_rfl
  by_cases hd : Displays (unroot G) s
  · rw [ite_eq_left hd]
    exact local_strict hN hθ hr (geneTreeDist_support hN
      (show geneTreeDist N θ 0 G ≠ 0 from by simpa [hd] using h))
  exact absurd (ite_eq_right hd) h

/-- `lem:law` Each positive mass outcome resolves every quartet. -/
theorem local_unique [Nonempty X] (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hθ : N.IsMetric θ) (hr : inRange ρ) :
    QuartetTests.DisplaysOne (localDist N θ ρ) unroot := by
  intro G hG q hq
  by_contra h
  have absent (μ : MetricData E) : geneTreeDist N μ 0 G = 0 := by
    by_contra hne
    exact h (Tinnik.displaysOne_nmsc hN G hne q hq)
  have hz := linear_transfer hN hb (fun H => if H = G then 1 else 0) 0
    (fun μ _ => by simp [absent μ]) hθ (fun v => (hr v).1)
  exact hG (by simpa using hz)

end CorrelatedToB
