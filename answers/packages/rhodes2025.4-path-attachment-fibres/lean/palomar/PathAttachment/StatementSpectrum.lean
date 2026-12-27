module

public import PathAttachment.StatementNetworkLink

@[expose] public section

noncomputable section

namespace PathAttachment

def NetworkWitness.reprofile {n r : ℕ} {t f : ℕ → ℝ}
    (W : NetworkWitness n t f r) (g : ℕ → ℝ)
    (h : ∀ j ≤ n, f j = g j) : NetworkWitness n t g r where
  size := W.size
  program := W.program
  role := W.role
  sink := W.sink
  sourceEdge := W.sourceEdge
  sourcePoint := W.sourcePoint
  valid := W.valid
  binary := W.binary
  source_role := W.source_role
  sink_role := W.sink_role
  unique_sink := W.unique_sink
  reticulations := W.reticulations
  source_bound := W.source_bound
  source_left := W.source_left
  source_right := W.source_right
  source_injective := W.source_injective
  observation := fun j hj => (W.observation j hj).trans (h j hj)

end PathAttachment
