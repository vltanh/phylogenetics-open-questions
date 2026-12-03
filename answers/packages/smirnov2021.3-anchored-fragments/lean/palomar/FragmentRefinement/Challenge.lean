import FragmentRefinement.Defs

open FragmentRefinement

namespace FragmentRefinementChallenge

variable {X : Type*} [DecidableEq X]

theorem anchor_geometry (x b length dL dR : ℝ)
    (hL : dL = x + b) (hR : dR = length - x + b) :
    x = (dL - dR + length) / 2 ∧ b = (dL + dR - length) / 2 := by
  sorry

theorem characterize_root_split (C A : Finset X) (lower : ℝ) (tip : X → ℝ)
    (obs : Observations X) (hSym : SymmetricData obs)
    (hReal : ∃ tree, Realizes C lower tip obs tree) :
    RootSplit C A lower tip obs ↔
      IsPartitionSide C A ∧ (EarlySplit C A obs ∨ ∃ w, BoundColoring C A tip obs w) := by
  sorry

theorem unique_root_split (C : Finset X) (lower : ℝ) (tip : X → ℝ)
    (obs : Observations X) (hTwo : 2 ≤ C.card) (hSym : SymmetricData obs)
    (hReal : ∃ tree, Realizes C lower tip obs tree) :
    UniqueSplit C lower tip obs ↔
      componentCount C obs = 1 ∨
        (componentCount C obs = 2 ∧
          ¬ ∃ w, KnownMin C obs w ∧ ∀ i ∈ C, w < tip i) := by
  sorry

theorem shallow_anchor_recovers :
    RootSplit (Finset.univ : Finset (Fin 3)) {0, 1} 0 shallowDepth onlyPair ∧
      UniqueSplit (Finset.univ : Finset (Fin 3)) 0 shallowDepth onlyPair := by
  sorry

theorem deeper_anchor_ambiguous :
    ∃ A B : Finset (Fin 3),
      RootSplit Finset.univ A 0 deepDepth onlyPair ∧
      RootSplit Finset.univ B 0 deepDepth onlyPair ∧
      A ≠ B ∧ A ≠ Finset.univ \ B := by
  sorry

end FragmentRefinementChallenge
