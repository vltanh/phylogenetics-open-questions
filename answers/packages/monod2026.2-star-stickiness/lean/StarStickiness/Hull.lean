module

public import StarStickiness.Candidate

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

variable {I X E : Type*} [Fintype X] [DecidableEq X]

variable (z : LeafPair X → ℝ) (arcs : LeafPair X → LeafPair X → Prop)

theorem propagate_includes (w : Finset (LeafPair X)) : w ⊆ propagate z arcs w :=
  fun _ he => mem_filter.mpr ⟨mem_univ _,Or.inl he⟩

theorem propagate_le {v : Finset (LeafPair X)} (ha : active z v) (hc : closedUnder arcs v)
    {w : Finset (LeafPair X)} (h : w ⊆ v) : propagate z arcs w ⊆ v := by
  intro e he
  rcases (mem_filter.mp he).2 with hw|⟨f,hf,harc⟩|⟨a,b,c,p,q,r,rfl,hv⟩
  · exact h hw
  · exact hc f (h hf) e harc
  by_contra hnot
  apply hv
  intro heq _
  exact (ha a b c p q r heq hnot).imp
    (fun hv => ⟨hv.1, fun hw => hv.2 (h hw)⟩)
    (fun hv => ⟨hv.1, fun hw => hv.2 (h hw)⟩)

theorem fixed_closed {w : Finset (LeafPair X)} (h : propagate z arcs w ⊆ w) :
    active z w ∧ closedUnder arcs w := by
  constructor
  · intro a b c p q r
    by_contra hv
    have he := h (mem_filter.mpr ⟨mem_univ (pairOf a c q),Or.inr <| Or.inr
      ⟨a,b,c,p,q,r,rfl,hv⟩⟩)
    exact hv (fun _ hnot => False.elim (hnot he))
  exact fun e he f harc => h (mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inl ⟨e,he,harc⟩)⟩)

theorem iter_closed (n : ℕ) (w : Finset (LeafPair X))
    (hn : Fintype.card (LeafPair X) - w.card ≤ n) :
    w ⊆ (propagate z arcs)^[n] w ∧ active z ((propagate z arcs)^[n] w) ∧
      closedUnder arcs ((propagate z arcs)^[n] w) := by
  induction n generalizing w with
  | zero =>
    have he : w = univ := eq_univ_of_card w (by have := card_le_univ w; omega)
    rw [he,Function.iterate_zero_apply]
    exact ⟨Subset.rfl,fixed_closed z arcs (subset_univ _)⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have h := propagate_includes z arcs w
    by_cases hs : propagate z arcs w ⊆ w
    · have he := Subset.antisymm hs h
      rw [he,Function.iterate_fixed he]
      exact ⟨Subset.rfl,fixed_closed z arcs hs⟩
    have hlt := card_lt_card (ssubset_def.mpr ⟨h,hs⟩)
    obtain ⟨hsub,hh⟩ := ih (propagate z arcs w) (by omega)
    exact ⟨h.trans hsub,hh⟩

theorem hull_spec (w : Finset (LeafPair X)) :
    w ⊆ hull z arcs w ∧ active z (hull z arcs w) ∧ closedUnder arcs (hull z arcs w) :=
  iter_closed z arcs _ w (Nat.sub_le _ _)

theorem hull_minimal {v : Finset (LeafPair X)} (ha : active z v) (hc : closedUnder arcs v)
    {w : Finset (LeafPair X)} (h : w ⊆ v) : hull z arcs w ⊆ v := by
  suffices ∀ n, (propagate z arcs)^[n] w ⊆ v from this _
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact propagate_le z arcs ha hc ih

theorem seed_test :
    (∃ w, active z w ∧ w.Nonempty ∧ w ≠ univ ∧ closedUnder arcs w) ↔
      ∃ e, hull z arcs {e} ≠ univ := by
  constructor
  · rintro ⟨w,ha,⟨e,he⟩,hf,hc⟩
    refine ⟨e,fun h => hf ?_⟩
    have hs := hull_minimal z arcs ha hc (singleton_subset_iff.mpr he)
    rw [h] at hs
    exact Subset.antisymm (subset_univ _) hs
  rintro ⟨e,he⟩
  obtain ⟨hs,ha,hc⟩ := hull_spec z arcs {e}
  exact ⟨_,ha,⟨e,hs (mem_singleton_self _)⟩,he,hc⟩

theorem sample_closed (weight : I → ℝ) (data : I → LeafPair X → ℝ) (w : Finset (LeafPair X)) :
    ImplicationsClosed weight data w ↔ closedUnder (sampleArcs weight data) w := by
  constructor
  · rintro h e he f ⟨i,hi',hr,hmax,hmin⟩
    exact h i hi' hr ⟨e,mem_inter.mpr ⟨hmax,he⟩⟩ hmin
  rintro h i hi' hr ⟨e,he⟩ f hf
  exact h e (mem_inter.mp he).2 f ⟨i,hi',hr,(mem_inter.mp he).1,hf⟩

theorem Proofs.competitor_test [Fintype I] (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    (hz : Ultra z) (h : optimal weight data z)
    (hnon : ∀ i, 0 < weight i → 0 < Radius (centered data z i)) :
    (∃ u, Ultra u ∧ 0 < Radius (u-z) ∧ SampleLoss weight data u = SampleLoss weight data z) ↔
      ∃ e, hull z (sampleArcs weight (centered data z)) {e} ≠ univ := by
  rw [Proofs.nonunique_candidate hn weight data hw hu hz h hnon,← seed_test]
  simp only [sample_closed]

end StarStickinessDraft
