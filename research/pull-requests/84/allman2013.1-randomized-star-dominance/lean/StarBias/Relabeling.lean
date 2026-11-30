module
public import StarBias.Dominance

@[expose] public section
noncomputable section
namespace StarBias
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Completeness of the finite leaf-permutation catalogue. -/
theorem permutations_complete : ∀ f : Fin 4 → Fin 4, Function.Bijective f →
    ∃ p : Fin 24, permutation p = f := by
  decide

theorem relabel_topologies : ∀ p : Fin 24, Function.Bijective (relabelIndex p) ∧
    ∀ g : Fin 15, properClades (relabelTree p (quartet g)) =
      properClades (quartet (relabelIndex p g)) := by
  decide

/-- UPGMA tie counts and output events are covariant under all leaf permutations.
This finite certificate is evaluated from the actual tree and UPGMA definitions. -/
theorem relabel_kernel : ∀ p : Fin 24, ∀ c : Fin 7, ∀ g h : Fin 15, ∀ s : Fin 2,
    kernelQ (representative c) (relabelIndex p g) (relabelIndex p h)
      (relabelIndex p (shapeTarget s)) = kernelQ (representative c) g h (shapeTarget s) := by
  decide

/-- All risk and dominance results transport to every labeling of either shape. -/
theorem relabeled_inference (p : Fin 24) (c : Fin 7) (law : Fin 15 → ℝ) (s : Fin 2) :
    renamedSuccess p c law s = success c law (shapeTarget s) := by
  simp only [renamedSuccess,success,relabel_kernel]

end StarBias
