module

public import ExpectedSubtrees.Main

@[expose] public section

set_option autoImplicit false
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

theorem input_promises {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : Nat} (E : Fin n → Fin n → Prop) (hloop : ∀ v, ¬ E v v)
    (a : K) (q : TargetTree n) (p : K) (hq : Query E a q p) :
    q.Unique ∧ (q.leafCount = 3 ∨ q.leafCount = 6) ∧ (allTrueTree n).Displays q :=
  ⟨ExpectedSubtrees.query_unique E hloop a q p hq, ExpectedSubtrees.query_small E a q p hq, ExpectedSubtrees.queries_jointly_compatible E hloop a q p hq⟩

theorem active_taxa {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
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

theorem input_size {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : Nat} (E : Fin n → Fin n → Prop) (a : K) :
    (inputList E a).length ≤ 27*(3*n+1)*(3*n+1) + 15*n + 3*n*n + 2 :=
  ExpectedSubtrees.input_size_bound E a

theorem unordered_probabilities {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (q s : TargetTree n) (p r : K) (hp : Query E a q p) (hr : Query E a s r)
    (he : BTree.Same q s) : p = r :=
  ExpectedSubtrees.query_values_same E a q s p r hp hr he

theorem canonical_guard {m : Nat} (bits : Fin m → Bool) (i : Fin m) (x : Label m)
    (hx : ¬ (trueTree i).Mem x) :
    (canonical bits).Displays (guarded i x) ↔ (canonical bits).Displays (trueTree i) := by
  exact ExpectedSubtrees.canonical_guard bits i x hx

theorem interior_guard {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (xs : Atoms K (TargetTree n)) (hl : InteriorLift E a xs)
    (i : Fin (3*n+1)) (p : K) (h : Query E a (trueTree i) p) (hp : p ≠ 1)
    (x : Label (3*n+1)) (hx : ¬ (trueTree i).Mem x) :
    AlmostSure xs (fun T => T.Displays (trueTree i) → T.Displays (guarded i x)) := by
  exact ExpectedSubtrees.interior_guard E a xs hl i p h hp x hx

theorem interior_pair_mass {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (xs : Atoms K (TargetTree n)) (hl : InteriorLift E a xs)
    (i j : Fin (3*n+1)) (hij : i ≠ j)
    (p q : K) (hi : Query E a (trueTree i) p) (hj : Query E a (trueTree j) q)
    (hp : p ≠ 1) (hq : q ≠ 1) :
    mass xs (fun T => truth T i ∧ truth T j) =
      mass xs (fun T => T.Displays (pairTree i j)) := by
  exact ExpectedSubtrees.interior_pair_mass E a xs hl i j hij p q hi hj hp hq

theorem interior_reduction {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (∃ xs : Atoms K (TargetTree n), InteriorLift E a xs) ↔ ThreeColorable E := by
  exact ExpectedSubtrees.interior_reduction E hloop a ha0 ha1

theorem interior_promises {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (ha1 : a < 1)
    (q : TargetTree n) (p : K) (hq : InteriorQuery E a q p) :
    a ≤ p ∧ p < 1 ∧ (p = a ∨ p = beta a) ∧ q.Unique ∧
    (q.leafCount = 3 ∨ q.leafCount = 4 ∨ q.leafCount = 6) ∧ (allTrueTree n).Displays q := by
  exact ExpectedSubtrees.interior_promises E hloop a ha1 q p hq

theorem interior_active {n : Nat} (E : Fin n → Fin n → Prop) (a : K) (ha : a < 1)
    (x : Label (3*n+1)) : ∃ q p, InteriorQuery E a q p ∧ q.Mem x := by
  exact ExpectedSubtrees.interior_active E a ha x

theorem interior_unordered {K : Type} [Field K] [LinearOrder K] {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (q s : TargetTree n) (p r : K) (hp : InteriorQuery E a q p) (hr : InteriorQuery E a s r)
    (he : BTree.Same q s) : p = r := by
  exact ExpectedSubtrees.interior_unordered E a q s p r hp hr he

end ExpectedSubtreesChallenge
