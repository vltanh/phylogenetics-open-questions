module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators

namespace PathBundles

variable {V J Ω I T : Type*}

noncomputable def templateAt [DecidableEq J] (cols : V → J) (symbol : V → Ω)
    (gap : Ω) (path : Finset V) (j : J) : Ω := by
  classical
  exact if h : ∃ v ∈ path, cols v = j then symbol (Classical.choose h) else gap

noncomputable def observationFactor [DecidableEq J] (cols : V → J) (symbol : V → Ω)
    (gap : Ω) (mask : Finset J) (k : J → Ω → ℝ) (v : V) : ℝ :=
  if cols v ∈ mask then k (cols v) (symbol v) / k (cols v) gap else 1

noncomputable def suffix [DecidableEq V] [Fintype V] (finish : V)
    (edge : V → V → ℝ) (weight : V → ℝ) : ℕ → V → ℝ
  | 0, v => if v = finish then 1 else 0
  | n + 1, v =>
    if v = finish then 1 else weight v * ∑ u, edge v u * suffix finish edge weight n u

noncomputable def fixedWalk [DecidableEq V] (finish : V)
    (edge : V → V → ℝ) (weight : V → ℝ) : V → List V → ℝ
  | v, [] => if v = finish then 1 else 0
  | v, u :: rest =>
    if v = finish then 0 else weight v * edge v u * fixedWalk finish edge weight u rest

noncomputable def walkSum [DecidableEq V] [Fintype V] (finish : V)
    (edge : V → V → ℝ) (weight : V → ℝ) (n : ℕ) (v : V) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ∑ route : Fin k → V,
      fixedWalk finish edge weight v (List.ofFn route)

def IsPartition [DecidableEq I] (S : Finset I) (P : Finset (Finset I)) : Prop :=
  (∀ B ∈ P, B.Nonempty ∧ B ⊆ S) ∧
    (∀ B ∈ P, ∀ B' ∈ P, B ≠ B' → Disjoint B B') ∧ P.biUnion id = S

noncomputable def partitions [DecidableEq I] (S : Finset I) : Finset (Finset (Finset I)) := by
  classical
  exact S.powerset.powerset.filter (IsPartition S)

noncomputable def normalizer [DecidableEq I] (w : Finset I → ℝ) (S : Finset I) : ℝ :=
  ∑ P ∈ partitions S, ∏ B ∈ P, w B

noncomputable def pairedMass [DecidableEq I] (w : Finset I → ℝ)
    (S : Finset I) (i j : I) : ℝ := by
  classical
  exact ∑ P ∈ (partitions S).filter (fun P => ∃ B ∈ P, i ∈ B ∧ j ∈ B), ∏ B ∈ P, w B

noncomputable def featureFreeMass [DecidableEq I] [Fintype T]
    (w : Finset I → T → ℝ) (avoid : T → Prop) (S : Finset I) : ℝ := by
  classical
  exact ∑ P ∈ partitions S, ∑ f : (↥P) → T,
    if ∀ B : ↥P, avoid (f B) then ∏ B : ↥P, w B.val (f B) else 0

end PathBundles
-- END SHARED DEFINITIONS
