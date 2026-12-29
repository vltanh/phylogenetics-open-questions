module

public import CorrelatedToB.Moments

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Finset Filter Topology
open scoped Classical

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
  {N : RootedNetwork V E X}
  {θ : MetricData E} {ρ : V → ℝ} {v : V}

omit [Fintype V] [Fintype X] [DecidableEq X] in
theorem parent_pair (hN : N.IsPhylogenetic) (hb : N.IsBinary) (hv : 2 ≤ N.graph.indegree v) :
    ∃ e f, e ≠ f ∧ arcsInto N v = {e,f} := by
  have hn : v ≠ N.root := fun h => absurd (h ▸ hv) (by rw [hN.root_indegree]; decide)
  have ho : N.graph.outdegree v ≠ 0 := by
    intro h
    obtain ⟨x,hx⟩ := (hN.leaves v).mp h
    have := hN.leaf_indegree x
    rw [hx] at this
    omega
  apply card_eq_two.mp
  rw [← indegree_eq_card]
  have := hb.2 v hn ho
  omega

omit [Fintype V] [Fintype X] [DecidableEq X] in
/-- `lem:variation` Varying one binary inheritance pair in the open simplex preserves admissibility. -/
theorem vary_metric (hθ : N.IsMetric θ) {e f : E} (hne : e ≠ f)
    (hp : arcsInto N v = {e,f}) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    N.IsMetric (vary N θ v e t) := by
  have hv : N.graph.indegree v = 2 := by rw [indegree_eq_card,hp,card_pair hne]
  refine ⟨hθ.1,hθ.2.1,?_,?_,?_⟩
  · intro i hi
    have h : N.graph.target i ≠ v := fun he => absurd (he ▸ (show N.graph.indegree _ = 1 from hi))
      (by rw [hv]; decide)
    exact (ite_eq_right h).trans (hθ.2.2.1 i hi)
  · intro i hi
    by_cases h : N.graph.target i = v
    · change 0 < if N.graph.target i = v then binaryBase e t i else θ.inheritance i
      rw [ite_eq_left h]
      unfold binaryBase
      split
      · exact ht.1
      exact sub_pos.mpr ht.2
    exact (hθ.2.2.2.1 i hi).trans_eq (ite_eq_right h).symm
  intro u hu
  by_cases h : u = v
  · subst u
    rw [← sum_filter]
    change ∑ i ∈ arcsInto N v, (vary N θ v e t).inheritance i = 1
    have he : N.graph.target e = v := mem_arcsInto.mp (by simp [hp])
    have hf : N.graph.target f = v := mem_arcsInto.mp (by simp [hp])
    rw [hp,sum_pair hne]
    simp [vary,he,hf,binaryBase,hne.symm]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (hθ.2.2.2.2 u hu)
  by_cases hi : N.graph.target i = u <;> simp [vary,hi,h]

omit [Fintype V] in
theorem unary_zero (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ)
    (hv : v ≠ N.root) (hh : ¬ 2 ≤ N.graph.indegree v) (hr : 0 ≤ ρ v)
    (F : Finset (Finset X)) (bot : E → Finset (Finset X)) :
    allocationFactor N θ 0 F v bot = allocationFactor N θ (ρ v) F v bot := by
  have hc : N.graph.indegree v = 1 := by have := hN.nonroot_indegree _ hv; omega
  obtain ⟨e,he⟩ := card_eq_one.mp ((indegree_eq_card v).symm.trans hc)
  have ht : N.graph.target e = v := mem_arcsInto.mp (by simp [he])
  have h1 := hθ.2.2.1 e (by rwa [IsTreeArc,ht])
  have h0 (u) (hu : N.graph.target u = v) (hne : u ≠ e) : θ.inheritance u = 0 :=
    absurd (he ▸ mem_arcsInto.mpr hu) (fun h => hne (mem_singleton.mp h))
  rw [allocationFactor_of_inheritance le_rfl ht h1 h0,allocationFactor_of_inheritance hr ht h1 h0]

omit [Fintype V] in
theorem transform_factor (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ)
    (hv : v ≠ N.root) (hr : 0 ≤ ρ v)
    (e : {i // N.graph.target i = v}) {f : E} (hp : arcsInto N v = {e.val,f})
    (F : Finset (Finset X)) (bot : E → Finset (Finset X)) :
    Transform (urnMoment (ρ v) (fun u => θ.inheritance u.val) e)
      (fun t => allocationFactor N (vary N θ v e.val t) 0 F v bot)
      (allocationFactor N θ (ρ v) F v bot) := by
  have forced (u : {i // N.graph.target i = v}) (hu : u ≠ e) : u.val = f := by
    have h := mem_arcsInto.mpr u.property
    rw [hp,mem_insert,mem_singleton] at h
    exact h.resolve_left (fun he => hu (Subtype.ext he))
  have pair (u w : {i // N.graph.target i = v}) (hu : u ≠ e) (hw : w ≠ e) : u = w :=
    Subtype.ext ((forced u hu).trans (forced w hw).symm)
  have he (t) : (fun u : {i // N.graph.target i = v} =>
      (vary N θ v e.val t).inheritance u.val) = binaryBase e t := by
    funext u
    simp [vary,u.property,binaryBase,Subtype.ext_iff]
  unfold allocationFactor
  refine transform_sum ?_
  intro a
  simp_rw [he]
  by_cases hc : ∀ i : {i // N.graph.target i = v}, bot i.val =
      forestBelow F ((univ.filter fun r => a r = i).image Subtype.val)
  · simp_rw [ite_eq_left hc]
    exact binary_moment pair hr (sum_inheritance hN hθ hv) a
  simp only [hc, ↓reduceIte]
  exact moment_const _ _ _ _

/-- `lem:variation` Applying the urn functional in one coordinate transfers a full history. -/
theorem transform_history (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ)
    (hv : v ≠ N.root) (hr : 0 ≤ ρ v)
    (e : {i // N.graph.target i = v}) {f : E} (hp : arcsInto N v = {e.val,f})
    (bot top : E → Finset (Finset X)) :
    Transform (urnMoment (ρ v) (fun u => θ.inheritance u.val) e)
      (fun t => localHistory N (vary N θ v e.val t) (Function.update ρ v 0) bot top)
      (localHistory N θ ρ bot top) := by
  have hm : v ∈ univ.erase N.root := mem_erase.mpr ⟨hv,mem_univ v⟩
  let A (u) := allocationFactor N θ (ρ u) (arrivingForest N top u) u bot
  let U := (univ.erase N.root).erase v
  have he (t) : ∏ u ∈ U, allocationFactor N (vary N θ v e.val t)
      (Function.update ρ v 0 u) (arrivingForest N top u) u bot = ∏ u ∈ U, A u := by
    refine prod_congr rfl fun u hu => ?_
    have hn := (mem_erase.mp hu).1
    rw [Function.update_of_ne hn]
    exact allocationFactor_congr_inheritance (fun i hi => by simp [vary,hi,hn]) _ _
  unfold U at he
  unfold localHistory
  simp_rw [← mul_prod_erase _ _ hm,Function.update_self,he]
  exact transform_mul (transform_mul (transform_factor hN hθ hv hr e hp (arrivingForest N top v) bot)
    (∏ u ∈ U, A u)) (∏ i, kingmanTransition (θ.length i) (bot i) (top i))

end CorrelatedToB
