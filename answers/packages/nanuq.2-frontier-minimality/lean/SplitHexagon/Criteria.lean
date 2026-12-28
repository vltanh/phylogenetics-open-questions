module

public import Nanuq.SplitsGraphs.Proposition30

@[expose] public section
namespace SplitHexagon

open Nanuq
open External.DressHuson2004.CNA

theorem frontier_test {X W : Type} [Fintype X] [DecidableEq X] [Fintype W]
    {S : Set (Nanuq.Split X)} {G : SimpleGraph W}
    {σ : Sym2 W → Nanuq.Split X} {lab : X → W} {D : G.PlaneDrawing}
    (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) (hc : IsCircular S) :
    IsFrontierMinimal S G σ lab D ↔
      D.frontierEdges.ncard = (compatibleSplits S).ncard + 2 * (incompatibleSplits S).ncard := by
  refine ⟨ncard_frontierEdges_of_isFrontierMinimal hc,fun he => ⟨h,?_⟩⟩
  intro n G' σ' lab' D' h'
  exact he.trans_le (le_ncard_frontierEdges h')

theorem edge_test {X W : Type} [Fintype X] [DecidableEq X] [Fintype W]
    {S : Set (Nanuq.Split X)} {G : SimpleGraph W}
    {σ : Sym2 W → Nanuq.Split X} {lab : X → W} {D : G.PlaneDrawing}
    (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D)
    (hp : ParallelogramFaces G (splitToHRS ∘ σ) D) :
    (splitToHRS '' S).ncard + (incPairs (splitToHRS '' S)).ncard ≤ G.edgeSet.ncard := by
  exact ncard_add_ncard_incPairs_le h.splitNetwork hp

end SplitHexagon
