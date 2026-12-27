module

public import PathAttachment.StatementLadderRouting

@[expose] public section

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

def quartet {ι : Type*} [Fintype ι] (A : ι → Atom) (j : ℕ) : ℝ :=
  ∑ i, if (A i).edge < j then (A i).weight else 0

def NetworkWitness.leftOf {n r : ℕ} {t f : ℕ → ℝ}
    (W : NetworkWitness n t f r) (j : ℕ) : ℝ :=
  ∑ s, if W.sourceEdge s < j then (dagRoute W.program W.sink).mass s else 0

def JointRealizes (n : ℕ) (t f q : ℕ → ℝ) (r : ℕ) : Prop :=
  ∃ W : NetworkWitness n t f r, ∀ j ≤ n, W.leftOf j = q j

end PathAttachment
