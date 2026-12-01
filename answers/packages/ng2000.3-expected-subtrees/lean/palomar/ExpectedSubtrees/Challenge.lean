import ExpectedSubtrees.ChallengeDefs.Promises

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ExpectedSubtrees
namespace ExpectedSubtreesChallenge
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem main_reduction {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ListFeasible (inputList E a) ↔ ThreeColorable E := by
  sorry

theorem literal_restriction {α : Type} [DecidableEq α] (T S : BTree α)
    (hT : T.Unique) (hS : S.Unique) : T.Displays S ↔ T.Restricts S := by
  sorry

theorem conjunction {m : Nat} (T : BTree (Label m)) (hsep : Separated T)
    (i j : Fin m) (hij : i ≠ j) :
    T.Displays (pairTree i j) ↔ truth T i ∧ truth T j := by
  sorry

theorem boolean_extraction {Ω V : Type} (xs : Atoms K Ω) (hp : Probability xs)
    (E : V → V → Prop) (a : K) (ha : a < 1) (G : Ω → Prop)
    (X : Ω → V → Fin 3 → Prop) (hm : GateMarginals xs E a G X) : ThreeColorable E := by
  sorry

theorem four_outcomes {V : Type} (E : V → V → Prop) (a : K)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (color : V → Fin 3)
    (hc : ∀ u v, E u v → color u ≠ color v) :
    Probability (fourAtoms a) ∧ GateMarginals (fourAtoms a) E a gateState (witnessState color) := by
  sorry

theorem confidence_values {n : Nat} (E : Fin n → Fin n → Prop) (a c : K)
    (hca : c ≤ a) (ha : a ≤ 1) (q : TargetTree n) (p : K) (hq : Query E a q p) :
    (c ≤ p ∧ p ≤ 1) ∧ (p = a ∨ p = beta a ∨ p = 1) := by
  sorry

theorem input_promises {n : Nat} (E : Fin n → Fin n → Prop) (hloop : ∀ v, ¬ E v v)
    (a : K) (q : TargetTree n) (p : K) (hq : Query E a q p) :
    q.Unique ∧ (q.leafCount = 3 ∨ q.leafCount = 6) ∧ (allTrueTree n).Displays q := by
  sorry

theorem active_taxa {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (x : Label (3*n+1)) : ∃ q p, Query E a q p ∧ q.Mem x := by
  sorry

theorem four_tree_certificate {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ExpectedFeasible E a ↔ ∃ color : Fin n → Fin 3,
      IsLift E a (witnessLaw a color) ∧ (witnessLaw a color).length = 4 := by
  sorry

theorem tree_size {n : Nat} (color : Fin n → Fin 3) (r : Fin 4) :
    (witnessTree color r).leafCount = 9*n+4 := by
  sorry

theorem input_size {n : Nat} (E : Fin n → Fin n → Prop) (a : K) :
    (inputList E a).length ≤ 27*(3*n+1)*(3*n+1) + 15*n + 3*n*n + 2 := by
  sorry

theorem unordered_probabilities {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (q s : TargetTree n) (p r : K) (hp : Query E a q p) (hr : Query E a s r)
    (he : BTree.Same q s) : p = r :=
  by
  sorry

end ExpectedSubtreesChallenge
