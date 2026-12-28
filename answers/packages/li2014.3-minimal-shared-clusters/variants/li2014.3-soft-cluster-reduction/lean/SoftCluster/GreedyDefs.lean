import SoftCluster.QuotientDefs

/-! Literal greedy contraction runs, with every minimal choice permitted. -/
noncomputable section
namespace SoftCluster
universe u

-- BEGIN GREEDY DEFINITIONS
/-- A complete sequence ends at one quotient taxon. Each step contracts an
arbitrary inclusion-minimal nontrivial stable cluster. The length includes
the final contraction of all remaining taxa. -/
inductive GreedyRun : {α : Type u} → [DecidableEq α] → [Fintype α] →
    Finset (Finset α) → ℕ → Prop
  | stop {α : Type u} [DecidableEq α] [Fintype α]
      (F : Finset (Finset α)) (single : Fintype.card α = 1) :
      GreedyRun F 0
  | step {α : Type u} [DecidableEq α] [Fintype α]
      (F : Finset (Finset α)) (A : Finset α) (minimal : MinimalNontrivial F A)
      {k : ℕ} (tail : GreedyRun (quotientFamily A F) k) :
      GreedyRun F (k + 1)
-- END GREEDY DEFINITIONS

end SoftCluster
