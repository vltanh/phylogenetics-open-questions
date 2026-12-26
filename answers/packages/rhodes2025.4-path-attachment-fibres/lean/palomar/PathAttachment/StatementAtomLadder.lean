import PathAttachment.StatementLadderRouting

noncomputable section

namespace PathAttachment

structure NetworkWitness (n : ℕ) (t f : ℕ → ℝ) (r : ℕ) where
  size : ℕ
  program : ∀ v : Fin size, RankedStep v
  role : Fin size → VertexRole
  sink : Fin size
  sourceEdge : Fin size → ℕ
  sourcePoint : Fin size → ℝ
  valid : ∀ v, (program v).Valid
  binary : BinaryDegrees (dagArc program) role
  source_role : ∀ v, role v = .source ↔ dagSource program v
  sink_role : role sink = .sink
  unique_sink : roleCount role .sink = 1
  reticulations : roleCount role .hybrid = r
  source_bound : ∀ v, dagSource program v → sourceEdge v < n
  source_left : ∀ v, dagSource program v → t (sourceEdge v) < sourcePoint v
  source_right : ∀ v, dagSource program v → sourcePoint v < t (sourceEdge v + 1)
  source_injective : ∀ u v, dagSource program u → dagSource program v →
    sourcePoint u = sourcePoint v → u = v
  observation : ∀ j ≤ n, (dagRoute program sink).distance sourcePoint (t j) = f j

def NetworkRealizes (n : ℕ) (t f : ℕ → ℝ) (r : ℕ) : Prop :=
  Nonempty (NetworkWitness n t f r)

end PathAttachment
