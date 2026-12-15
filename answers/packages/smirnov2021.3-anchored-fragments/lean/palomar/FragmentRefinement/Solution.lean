module
public import FragmentRefinement.Examples
public import FragmentRefinement.Recursive
public import FragmentRefinement.Placement
public section

namespace FragmentRefinementChallenge
open MeasureTheory FragmentRefinement
open scoped BigOperators

section
open FragmentRefinement
theorem characterize_root_split {X : Type*} [DecidableEq X] (C A : Finset X) (lower : ℝ)
    (tip : X → ℝ) (obs : Observations X) (hSym : SymmetricData obs)
    (hReal : ∃ tree, Realizes C lower tip obs tree) :
    RootSplit C A lower tip obs ↔
      IsPartitionSide C A ∧ (EarlySplit C A obs ∨ ∃ w, BoundColoring C A tip obs w) :=
  FragmentRefinement.characterize_root_split C A lower tip obs hSym hReal
end

section
open FragmentRefinement
theorem threshold_coloring {X : Type*} [DecidableEq X] (C : Finset X)
    (lower : ℝ) (tip : X → ℝ) (obs : Observations X) (t : DepthTree X)
    (z : Realizes C lower tip obs t) (w : ℝ) :
    ∃ A ⊆ C, ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ v, obs i j = some v → w ≤ v →
      ((i ∈ A ↔ j ∈ A) ↔ w < v) :=
  FragmentRefinement.threshold_coloring C lower tip obs t z w
end

section
open FragmentRefinement
theorem unique_root_split {X : Type*} [DecidableEq X] (C : Finset X)
    (lower : ℝ) (tip : X → ℝ) (obs : Observations X) (hTwo : 2 ≤ C.card)
    (hSym : SymmetricData obs) (hReal : ∃ tree, Realizes C lower tip obs tree) :
    UniqueSplit C lower tip obs ↔
      componentCount C obs = 1 ∨
        (componentCount C obs = 2 ∧
          ¬ ∃ w, KnownMin C obs w ∧ ∀ i ∈ C, w < tip i) :=
  FragmentRefinement.unique_root_split C lower tip obs hTwo hSym hReal
end

section
open FragmentRefinement
theorem feasible_iff {X : Type*} [DecidableEq X] (C : Finset X) (lower : ℝ)
    (tip : X → ℝ) (obs : Observations X) :
    (∃ tree, Realizes C lower tip obs tree) ↔
      C.Nonempty ∧ Clear C lower tip obs ∧ BelowTips C tip obs ∧ ConsistentColors C obs :=
  FragmentRefinement.feasible_iff C lower tip obs
end

section
open FragmentRefinement
theorem anchor_geometry (x b length dL dR : ℝ)
    (hL : dL = x + b) (hR : dR = length - x + b) :
    x = (dL - dR + length) / 2 ∧ b = (dL + dR - length) / 2 :=
  FragmentRefinement.anchor_geometry x b length dL dR hL hR
end

section
open FragmentRefinement
theorem shallow_anchor_recovers :
    RootSplit (Finset.univ : Finset (Fin 3)) {0, 1} 0 shallowDepth onlyPair ∧
      UniqueSplit (Finset.univ : Finset (Fin 3)) 0 shallowDepth onlyPair :=
  FragmentRefinement.shallow_anchor_recovers
end

section
open FragmentRefinement
theorem deeper_anchor_ambiguous :
    ∃ A B : Finset (Fin 3),
      RootSplit Finset.univ A 0 deepDepth onlyPair ∧
      RootSplit Finset.univ B 0 deepDepth onlyPair ∧
      A ≠ B ∧ A ≠ Finset.univ \ B :=
  FragmentRefinement.deeper_anchor_ambiguous
end

section
open FragmentRefinement
theorem recursive_uniqueness {X : Type*} [DecidableEq X] (lower : ℝ) (tip : X → ℝ)
    (obs : Observations X) (t : DepthTree X) (z : Realizes t.leaves lower tip obs t) :
    Identified lower tip obs t ↔ Forced tip obs t lower :=
  FragmentRefinement.recursive_uniqueness lower tip obs t z
end

section
open FragmentRefinement
theorem jc_distance_error (D d p : ℝ) (hd : 0 ≤ d) (hD : d ≤ D) :
    |jcDistance D p - d| ≤ Real.exp (4*D/3) * |p - jcMismatch d| :=
  FragmentRefinement.jc_distance_error D d p hd hD
end

section
open FragmentRefinement
theorem level_comparison (x y x' y' ε Δ : ℝ) (he : 0 < ε) (hs : ε < Δ/16)
    (hx : |x' - x| ≤ 4*ε) (hy : |y' - y| ≤ 4*ε) (gap : x = y ∨ Δ ≤ |x-y|) :
    (|x' - y'| ≤ Δ/2 ↔ x = y) ∧
    (x' + Δ/2 < y' ↔ x < y) ∧ (y' + Δ/2 < x' ↔ y < x) :=
  FragmentRefinement.level_comparison x y x' y' ε Δ he hs hx hy gap
end

section
open FragmentRefinement
theorem jc_uniform_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M m : ℕ) (D ε : ℝ) (d : Fin M → ℝ) (p : Fin M → Ω → ℝ)
    (bounds : ∀ i, 0 ≤ d i ∧ d i ≤ D)
    (tails : ∀ i, (μ {ω | ε * Real.exp (-4*D/3) ≤ |p i ω - jcMismatch (d i)|}).toReal ≤
      2 * Real.exp (-2*(m:ℝ)*(ε * Real.exp (-4*D/3))^2)) :
    (μ {ω | ∃ i, ε ≤ |jcDistance D (p i ω) - d i|}).toReal ≤
      2 * (M:ℝ) * Real.exp (-2*(m:ℝ)*ε^2 * Real.exp (-8*D/3)) :=
  FragmentRefinement.jc_uniform_tail μ M m D ε d p bounds tails
end

section
open FragmentRefinement
theorem anchor_error (x b L dL dR L' dL' dR' ε : ℝ)
    (eqL : dL = x + b) (eqR : dR = L - x + b)
    (path : |L' - L| ≤ ε) (left : |dL' - dL| ≤ ε) (right : |dR' - dR| ≤ ε) :
    |(dL' - dR' + L')/2 - x| ≤ 3*ε/2 ∧ |(dL' + dR' - L')/2 - b| ≤ 3*ε/2 :=
  FragmentRefinement.anchor_error x b L dL dR L' dL' dR' ε eqL eqR path left right
end

section
open FragmentRefinement
theorem pair_error (x y d x' y' d' ε : ℝ)
    (left : |x' - x| ≤ 3*ε/2) (right : |y' - y| ≤ 3*ε/2) (dist : |d' - d| ≤ ε) :
    |(x' + y' - d')/2 - (x + y - d)/2| ≤ 2*ε :=
  FragmentRefinement.pair_error x y d x' y' d' ε left right dist
end

section
open FragmentRefinement
theorem probe_error (a b c d a' b' c' d' ε : ℝ)
    (ha : |a' - a| ≤ ε) (hb : |b' - b| ≤ ε) (hc : |c' - c| ≤ ε)
    (hd : |d' - d| ≤ ε) :
    |(d' - (a' + b' - c')/2) - (d - (a + b - c)/2)| ≤ 5*ε/2 :=
  FragmentRefinement.probe_error a b c d a' b' c' d' ε ha hb hc hd
end

section
open FragmentRefinement
theorem centroid_choice {I : Type*} (trueDir : I) (residual : I → ℝ)
    (d shared Δ ε : ℝ) (gap : Δ ≤ shared) (small : 5*ε < 2*Δ)
    (onBranch : |residual trueDir - (d - 2*shared)| ≤ 5*ε/2)
    (others : ∀ i, i ≠ trueDir → |residual i - d| ≤ 5*ε/2) :
    ∀ i, i ≠ trueDir → residual trueDir < residual i :=
  FragmentRefinement.centroid_choice trueDir residual d shared Δ ε gap small onBranch others
end

end FragmentRefinementChallenge
