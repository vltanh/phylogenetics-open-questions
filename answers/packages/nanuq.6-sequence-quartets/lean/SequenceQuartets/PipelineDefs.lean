module

public import SequenceQuartets.GraphDefs
public import Nanuq.Algorithm.Theorem36Full

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

/-- Exact distances and weights, existence of drawings, and correctness of every frontier. -/
def Recovered (hN : N.IsPhylogenetic) (hX : 4 ≤ Fintype.card X) (cl : Finset X → QuartetClass X) : Prop :=
  (∀ q, q.card = 4 → cl q = networkClass N q) ∧
  nanuqDistance cl = networkDistance N ∧
  ∀ (c : External.BryantMoulton2004.ReductionCoeffs)
    (W : (X → X → ℝ) → X → X → ℝ), (∀ d x y, x ≠ y → 0 < W d x y) →
    step4 c W (nanuqDistance cl) = {fun s => omegaMinus N s / 2 ^ (bigCycles N).card} ∧
    ∀ w ∈ step4 c W (nanuqDistance cl),
      (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Nanuq.Split X) (lab : X → Fin n)
        (D : G.PlaneDrawing), IsStep5Output w G col lab D) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Nanuq.Split X) (lab : X → Fin n)
        (D : G.PlaneDrawing), IsStep5Output w G col lab D →
        IsFrontierMinimal (minusSplits N : Set (Nanuq.Split X)) G col lab D ∧
        ∃ φ : (D.boundary D.outerFace).coe ≃g dartGraph hN (by omega : 2 ≤ Fintype.card X),
          ∀ x (hx : lab x ∈ (D.boundary D.outerFace).verts), φ ⟨lab x, hx⟩ = dartLeaf hN _ x

end SequenceQuartets
