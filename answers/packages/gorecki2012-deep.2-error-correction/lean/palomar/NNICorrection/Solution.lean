module
public import NNICorrection.Main

@[expose] public section

namespace NNICorrectionChallenge
open NNICorrection NNICorrection.Tree
variable {α : Type*} [DecidableEq α]

theorem arm_minimum (φ : LocalCost α) (x y : NNICorrection.Tree α) :
    ∃ r ∈ armRoots x y, cost φ r = armMin φ x y ∧
      ∀ t ∈ armRoots x y, armMin φ x y ≤ cost φ t := by
  exact NNICorrection.Tree.arm_minimum φ x y

theorem armRoots_length (x y : NNICorrection.Tree α) :
    (armRoots x y).length + 1 = 2 * leafCount x := by
  exact NNICorrection.Tree.armRoots_length x y

theorem edgeRoots_length (a b : NNICorrection.Tree α) :
    (edgeRoots a b).length + 3 = 2 * (leafCount a + leafCount b) := by
  exact NNICorrection.Tree.edgeRoots_length a b

theorem armMin_exterior (φ : LocalCost α) (x y z : NNICorrection.Tree α)
    (h : leaves z = leaves y) :
    armMin φ x z = armMin φ x y + (cost φ z - cost φ y) := by
  exact NNICorrection.Tree.armMin_exterior φ x y z h

theorem mem_four_roots (a b c d r : NNICorrection.Tree α) :
    r ∈ edgeRoots (.node a b) (.node c d) ↔
      r = .node (.node a b) (.node c d) ∨
      r ∈ armRoots a (.node b (.node c d)) ∨
      r ∈ armRoots b (.node a (.node c d)) ∨
      r ∈ armRoots c (.node d (.node a b)) ∨
      r ∈ armRoots d (.node c (.node a b)) := by
  exact NNICorrection.Tree.mem_four_roots a b c d r

theorem four_minimum (φ : LocalCost α) (a b c d : NNICorrection.Tree α) :
    ∃ r ∈ edgeRoots (.node a b) (.node c d),
      cost φ r = fourMin φ a b c d ∧
      ∀ t ∈ edgeRoots (.node a b) (.node c d), fourMin φ a b c d ≤ cost φ t := by
  exact NNICorrection.Tree.four_minimum φ a b c d

theorem nniOracle_eq_fourMin (φ : LocalCost α) (a b c d : NNICorrection.Tree α) :
    nniOracle φ a b c d = fourMin φ a c b d := by
  exact NNICorrection.Tree.nniOracle_eq_fourMin φ a b c d

theorem nni_optimal (φ : LocalCost α) (a b c d : NNICorrection.Tree α) :
    ∃ r ∈ edgeRoots (.node a c) (.node b d),
      cost φ r = nniOracle φ a b c d ∧
      ∀ t ∈ edgeRoots (.node a c) (.node b d), nniOracle φ a b c d ≤ cost φ t := by
  exact NNICorrection.Tree.nni_optimal φ a b c d

theorem species_nni_optimal (s : NNICorrection.Tree α) (w : List Bool → ℤ)
    (a b c d : NNICorrection.Tree α) :
    let φ := speciesPairCost s w
    ∃ r ∈ edgeRoots (.node a c) (.node b d),
      cost φ r = nniOracle φ a b c d ∧
      ∀ t ∈ edgeRoots (.node a c) (.node b d), nniOracle φ a b c d ≤ cost φ t := by
  exact NNICorrection.Tree.species_nni_optimal s w a b c d

theorem normalized_nni_optimal (φ : LocalCost α) (offset : Finset α → ℤ)
    (a b c d : NNICorrection.Tree α) :
    let v := nniOracle φ a b c d - offset (leaves (.node (.node a c) (.node b d)))
    ∃ r ∈ edgeRoots (.node a c) (.node b d),
      normalizedCost φ offset r = v ∧
      ∀ t ∈ edgeRoots (.node a c) (.node b d), v ≤ normalizedCost φ offset t := by
  exact NNICorrection.Tree.normalized_nni_optimal φ offset a b c d

theorem penalized_selection {ι : Type*} [DecidableEq ι]
    (allowed : Finset ι) (roots : ι → List (NNICorrection.Tree α)) (φ : LocalCost α)
    (value penalty : ι → ℤ) (i : ι)
    (hwin : PenalizedWinner allowed value penalty i)
    (hvalues : ∀ j ∈ allowed, ∃ r ∈ roots j,
      cost φ r = value j ∧ ∀ t ∈ roots j, value j ≤ cost φ t) :
    ∃ r ∈ roots i, cost φ r = value i ∧
      ∀ j ∈ allowed, ∀ t ∈ roots j, cost φ r + penalty i ≤ cost φ t + penalty j := by
  exact NNICorrection.Tree.penalized_selection allowed roots φ value penalty i hwin hvalues

end NNICorrectionChallenge
