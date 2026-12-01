import ShrinkingEdge.ModelDefs

namespace ShrinkingEdge
open scoped BigOperators
noncomputable section

-- BEGIN SHARED PHYLOGENETIC DEFINITIONS
def wrongQuartet (r : ℕ) (q : Pattern r → ℝ) : Prop :=
  ∃ τ : Fin 3, τ ≠ 0 ∧ ∃ a b y c d : ℝ,
    ValidEdges a b y c d ∧ q = topologyLaw r τ a b y c d

structure QuartetFit where
  topology : Fin 3
  a : ℝ
  b : ℝ
  y : ℝ
  c : ℝ
  d : ℝ

def fittedLaw (r : ℕ) (f : QuartetFit) : Pattern r → ℝ :=
  topologyLaw r f.topology f.a f.b f.y f.c f.d

/-- Global ML over all topologies and all five continuous edge parameters. -/
def IsMLQuartet (r : ℕ) (counts : Pattern r → ℕ) (f : QuartetFit) : Prop :=
  ValidEdges f.a f.b f.y f.c f.d ∧
  ∀ (τ : Fin 3) (a b y c d : ℝ), ValidEdges a b y c d →
    likelihood counts (topologyLaw r τ a b y c d) ≤ likelihood counts (fittedLaw r f)

def quartetRisk (r : ℕ) (a b y c d : ℝ) (n : ℕ) : ℝ :=
  probability (quartetLaw r a b y c d) n
    (badFit (quartetLaw r a b y c d) (wrongQuartet r))
-- END SHARED PHYLOGENETIC DEFINITIONS

end
end ShrinkingEdge
