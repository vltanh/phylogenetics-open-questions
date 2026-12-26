import ExpectedSubtrees.Main

set_option autoImplicit false
set_option linter.unusedSectionVars false
open ExpectedSubtrees
namespace ExpectedSubtreesChallenge
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem main_reduction {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ListFeasible (inputList E a) ↔ ThreeColorable E :=
  ExpectedSubtrees.inputList_feasible_iff_colorable E hloop a ha0 ha1

theorem literal_restriction {α : Type} [DecidableEq α] (T S : BTree α)
    (hT : T.Unique) (hS : S.Unique) : T.Displays S ↔ T.Restricts S :=
  ExpectedSubtrees.BTree.displays_iff_restriction T S hT hS

theorem conjunction {m : Nat} (T : BTree (Label m)) (hsep : Separated T)
    (i j : Fin m) (hij : i ≠ j) :
    T.Displays (pairTree i j) ↔ truth T i ∧ truth T j :=
  ExpectedSubtrees.display_pair T hsep i j hij

theorem boolean_extraction {Ω V : Type} (xs : Atoms K Ω) (hp : Probability xs)
    (E : V → V → Prop) (a : K) (ha : a < 1) (G : Ω → Prop)
    (X : Ω → V → Fin 3 → Prop) (hm : GateMarginals xs E a G X) : ThreeColorable E :=
  ExpectedSubtrees.gate_marginals_colorable xs hp E a ha G X hm

theorem four_outcomes {V : Type} (E : V → V → Prop) (a : K)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (color : V → Fin 3)
    (hc : ∀ u v, E u v → color u ≠ color v) :
    Probability (fourAtoms a) ∧ GateMarginals (fourAtoms a) E a gateState (witnessState color) :=
  ⟨ExpectedSubtrees.fourAtoms_probability a ha0 ha1, ExpectedSubtrees.coloring_gate_marginals E a color hc⟩

theorem confidence_values {n : Nat} (E : Fin n → Fin n → Prop) (a c : K)
    (hca : c ≤ a) (ha : a ≤ 1) (q : TargetTree n) (p : K) (hq : Query E a q p) :
    (c ≤ p ∧ p ≤ 1) ∧ (p = a ∨ p = beta a ∨ p = 1) :=
  ⟨ExpectedSubtrees.query_confidence E a c hca ha q p hq, ExpectedSubtrees.query_three_probabilities E a q p hq⟩

theorem input_promises {n : Nat} (E : Fin n → Fin n → Prop) (hloop : ∀ v, ¬ E v v)
    (a : K) (q : TargetTree n) (p : K) (hq : Query E a q p) :
    q.Unique ∧ (q.leafCount = 3 ∨ q.leafCount = 6) ∧ (allTrueTree n).Displays q :=
  ⟨ExpectedSubtrees.query_unique E hloop a q p hq, ExpectedSubtrees.query_small E a q p hq, ExpectedSubtrees.queries_jointly_compatible E hloop a q p hq⟩

theorem active_taxa {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (x : Label (3*n+1)) : ∃ q p, Query E a q p ∧ q.Mem x :=
  ExpectedSubtrees.every_taxon_active E a x

theorem four_tree_certificate {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ExpectedFeasible E a ↔ ∃ color : Fin n → Fin 3,
      IsLift E a (witnessLaw a color) ∧ (witnessLaw a color).length = 4 :=
  by
  rw [ExpectedSubtrees.four_tree_lift E hloop a ha0 ha1]
  simp only [ExpectedSubtrees.witnessLaw_length,and_true]

theorem tree_size {n : Nat} (color : Fin n → Fin 3) (r : Fin 4) :
    (witnessTree color r).leafCount = 9*n+4 :=
  ExpectedSubtrees.witnessTree_size color r

theorem input_size {n : Nat} (E : Fin n → Fin n → Prop) (a : K) :
    (inputList E a).length ≤ 27*(3*n+1)*(3*n+1) + 15*n + 3*n*n + 2 :=
  ExpectedSubtrees.input_size_bound E a

theorem unordered_probabilities {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (q s : TargetTree n) (p r : K) (hp : Query E a q p) (hr : Query E a s r)
    (he : BTree.Same q s) : p = r :=
  ExpectedSubtrees.query_values_same E a q s p r hp hr he

end ExpectedSubtreesChallenge
