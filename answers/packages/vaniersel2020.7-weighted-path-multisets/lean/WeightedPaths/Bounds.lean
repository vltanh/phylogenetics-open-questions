module

public import WeightedPaths.Defs

@[expose] public noncomputable section

namespace WeightedPaths

open scoped Classical BigOperators

theorem two_order_cost (u v t : ℝ) (xz yz : List ℝ) :
    totalWeight (twiceInverse ([u,v,t],xz,yz)) =
      totalWeight (twiceInverse ([v,u,t],xz,yz)) := by
  simp [totalWeight, coordinates, twiceInverse]
  ring

theorem diamond_shrink (w : DiamondWeights) (hw : diamondPositive w)
    (e : ℝ) (he : 0 < e) (ha : e < w.a) (hb : e < w.b) (hc : e < w.c) (hd : e < w.d) :
    ∃ z, diamondPositive z ∧ diamondReadings z = diamondReadings w ∧
      diamondCost z = diamondCost w - 2*e := by
  refine ⟨⟨w.p+2*e,w.q,w.a-e,w.b-e,w.c-e,w.d-e,w.middle⟩, ?_, ?_, ?_⟩
  · rcases hw with ⟨hp,hq,_,_,_,_,hm⟩
    exact ⟨by linarith,hq,sub_pos.mpr ha,sub_pos.mpr hb,sub_pos.mpr hc,sub_pos.mpr hd,hm⟩
  · simp [diamondReadings]
    repeat' apply And.intro
    all_goals ring
  · simp [diamondCost]
    ring

theorem diamond_strict_lower (w : DiamondWeights) (hw : diamondPositive w)
    {x : ℝ} (hx : x ∈ diamondReadings w) : x < diamondCost w := by
  rcases hw with ⟨_,_,ha,hb,hc,hd,hm⟩
  simp [diamondReadings] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    unfold diamondCost <;> linarith

theorem diamond_approaches (L delta e : ℝ) (hL : 0 < L) (hd : 0 < delta) (he : 0 < e) :
    ∃ z, diamondPositive z ∧ diamondReadings z = [L,L,L+delta,L+delta] ∧
      diamondCost z < L+delta+e := by
  let b := min (L/8) (e/4)
  have hb : 0 < b := lt_min (by linarith) (by linarith)
  have h1 : b ≤ L/8 := min_le_left _ _
  have h2 : b ≤ e/4 := min_le_right _ _
  let s := L/2 - b
  have hs : 0 < s := by dsimp [s]; linarith
  refine ⟨⟨s,s,b,b,b,b,delta⟩, ⟨hs,hs,hb,hb,hb,hb,hd⟩, ?_, ?_⟩
  · simp [diamondReadings, s]
    ring
  · simp [diamondCost, s]
    linarith

end WeightedPaths
