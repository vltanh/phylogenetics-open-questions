module
public import GroupElimination.Main
public import GroupElimination.Threshold
public noncomputable section

namespace GroupEliminationChallenge
open GroupElimination

theorem normalized_representation (R : Rule) :
    ∃ W : Weights, ∀ i j, split W (i+1) (j+1) = R.p i j :=
  GroupElimination.normalized_representation R

theorem pascal_representation (W : Weights) :
    ∃ R : Rule, ∀ i j, R.p i j = split W (i+1) (j+1) :=
  GroupElimination.pascal_representation W

theorem elimination_iff_root (w : Weights) : Elimination w ↔ RootEquations w :=
  GroupElimination.elimination_iff_root w

theorem quartet_equation (W : Weights) (he : Elimination W) (c : ℕ) (hc : 0<c) :
    (2 - 6 * split W 2 2) * weight W (c+2) 2 * clade W c 2 =
    4 * split W 2 2 * (weight W (c+1) 3 * clade W c 1 + weight W (c+3) 1 * clade W c 3) :=
  GroupElimination.quartet_equation W he c hc

theorem determined_by_four (U V : Weights) (hu : Elimination U) (hv : Elimination V)
    (same : split U 2 2 = split V 2 2) : U = V :=
  GroupElimination.determined_by_four U V hu hv same

theorem four_tests_trichotomy (W : Weights) (h₆ : RootTest W 2 2 2)
    (h₇ : RootTest W 3 2 2) (h₈ : RootTest W 4 2 2) (g₈ : RootTest W 2 2 4) :
    W.q 1 1 = 0 ∨ W.q 1 1 = 1/5 ∨ W.q 1 1 = 1/8 :=
  GroupElimination.four_tests_trichotomy W h₆ h₇ h₈ g₈

theorem model_examples :
    (∃ W : Weights, W.q = combTable ∧ Elimination W ∧ split W 2 2 = 0) ∧
    (∃ W : Weights, W.q = pdaTable ∧ Elimination W ∧ split W 2 2 = 1/15) ∧
    (∃ W : Weights, W.q = yuleTable ∧ Elimination W ∧ split W 2 2 = 1/9) :=
  GroupElimination.model_examples

theorem classification (W : Weights) :
    Elimination W ↔ W.q = combTable ∨ W.q = pdaTable ∨ W.q = yuleTable :=
  GroupElimination.classification W

theorem mixture_classification (A B C : Weights)
    (ha : A.q = combTable) (hb : B.q = pdaTable) (hc : C.q = yuleTable)
    (a b d : ℝ) (an : 0 ≤ a) (bn : 0 ≤ b) (dn : 0 ≤ d) (one : a+b+d=1) :
    MixtureElimination A B C a b d ↔ a=1 ∨ b=1 ∨ d=1 :=
  GroupElimination.mixture_classification A B C ha hb hc a b d an bn dn one

theorem seven_leaf_obstruction : ∃ W : Weights,
    (∀ c t, 0<c → c+leaves t ≤ 7 → joint W c t = clade W c (leaves t)*mass W t) ∧
    (split W 2 2 ≠ 0 ∧ split W 2 2 ≠ 1/15 ∧ split W 2 2 ≠ 1/9) ∧
    ¬ (∀ c t, 0<c → c+leaves t ≤ 8 → joint W c t = clade W c (leaves t)*mass W t) :=
  GroupElimination.seven_leaf_obstruction

end GroupEliminationChallenge
