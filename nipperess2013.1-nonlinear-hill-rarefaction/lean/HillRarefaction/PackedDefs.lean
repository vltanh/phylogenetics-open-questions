module

public import HillRarefaction.Defs

@[expose] public section

-- BEGIN SHARED PACKED DEFINITIONS
namespace HillRarefaction

/-- Sum of all integer-scaled edge lengths. -/
def totalLength : Tree ℕ → ℕ
  | .leaf _ l => l
  | .node l a b => l + totalLength a + totalLength b

/-- Every observation has positive distance from the base. Empty leaves do not
impose a condition. This allows unequal depths and zero-length internal edges. -/
def PositivePaths : Tree ℕ → Prop
  | .leaf n l => n = 0 ∨ 0 < l
  | .node l a b => 0 < l ∨ (PositivePaths a ∧ PositivePaths b)

/-- One digit stores the collision score and the other the total sampled depth. -/
noncomputable def packedScore (B : ℕ) (t : Tree ℕ) (s : Finset (Obs t)) : ℕ :=
  B * mass t s + score t s

/-- A sample-independent base strictly larger than every size-m collision score. -/
def packedBase (t : Tree ℕ) (m : ℕ) : ℕ := totalLength t * m ^ 2 + 1

/-- The same pruning algorithm with the additive packed edge score. -/
noncomputable def packedTable (B : ℕ) (t : Tree ℕ) (m : ℕ) : Polynomial ℕ :=
  natTable (fun l k => l * (B * k + k ^ 2)) t m

/-- Chao--Chiu--Jost mean phylogenetic diversity of order two on a nonclock
tree: the sample mean depth (mass/m) divided by its collision sum (score/m²). -/
noncomputable def hillTwoGeneral (t : Tree ℕ) (m : ℕ)
    (s : Finset (Obs t)) : ℝ := (m : ℝ) * mass t s / score t s

/-- Exact moments of the sample-normalized statistic, extracted from a single
packed histogram. The division and remainder here are natural-number operations. -/
noncomputable def hillTwoGeneralMoment (t : Tree ℕ) (m r : ℕ) : ℝ :=
  let B := packedBase t m
  histogramMap (fun z => ((m : ℝ) * (z / B : ℕ) / (z % B : ℕ)) ^ r)
    (packedTable B t m) / (population t).choose m

end HillRarefaction
-- END SHARED PACKED DEFINITIONS
