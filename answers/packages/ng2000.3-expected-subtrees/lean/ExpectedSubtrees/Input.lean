import ExpectedSubtrees.Reduction

set_option linter.unusedSectionVars false
namespace ExpectedSubtrees
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Record (n : Nat) (K : Type) := TargetTree n × K

def sepRecords (n : Nat) : List (Record n K) :=
  (List.finRange (3*n+1)).flatMap fun i =>
    ((List.finRange (3*n+1)).filter fun j => decide (i ≠ j)).flatMap fun j =>
      (List.finRange 3).flatMap fun p =>
        ((List.finRange 3).filter fun q => decide (p ≠ q)).flatMap fun q =>
          (List.finRange 3).map fun r => (sepTree i j p q r, 1)

def singleRecords (n : Nat) (a : K) : List (Record n K) :=
  (List.finRange n).flatMap fun v =>
    (List.finRange 3).map fun c => (trueTree (variableIndex v c),beta a)

def gateRecords (n : Nat) (a : K) : List (Record n K) :=
  (List.finRange n).flatMap fun v =>
    (List.finRange 3).map fun c => (pairTree (gateIndex n) (variableIndex v c),a)

def vertexRecords (n : Nat) (a : K) : List (Record n K) :=
  (List.finRange n).flatMap fun v =>
    (List.finRange 3).flatMap fun c =>
      ((List.finRange 3).filter fun d => decide (c ≠ d)).map fun d =>
        (pairTree (variableIndex v c) (variableIndex v d),a)

def edgeRecords {n : Nat} (E : Fin n → Fin n → Prop) (a : K) : List (Record n K) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => decide (E u v)).flatMap fun v =>
      (List.finRange 3).map fun c => (pairTree (variableIndex u c) (variableIndex v c),a)

/-- A concrete finite list of subtree/probability records for the reduction. -/
def inputList {n : Nat} (E : Fin n → Fin n → Prop) (a : K) : List (Record n K) :=
  sepRecords n ++ [(anchorTree n,1),(trueTree (gateIndex n),a)] ++ singleRecords n a ++
    gateRecords n a ++ vertexRecords n a ++ edgeRecords E a

theorem forall_inputList_iff {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (P : Record n K → Prop) :
    (∀ z ∈ inputList E a, P z) ↔
    ((∀ i j, i ≠ j → ∀ p q, p ≠ q → ∀ r, P (sepTree i j p q r,1)) ∧
      P (anchorTree n,1) ∧ P (trueTree (gateIndex n),a) ∧
      (∀ v c, P (trueTree (variableIndex v c),beta a)) ∧
      (∀ v c, P (pairTree (gateIndex n) (variableIndex v c),a)) ∧
      (∀ v c d, c ≠ d → P (pairTree (variableIndex v c) (variableIndex v d),a)) ∧
      (∀ u v, E u v → ∀ c, P (pairTree (variableIndex u c) (variableIndex v c),a))) := by
  simp only [inputList,sepRecords,singleRecords,gateRecords,vertexRecords,edgeRecords,
    List.forall_mem_append,List.forall_mem_cons,
    List.forall_mem_flatMap,List.forall_mem_map,List.mem_finRange,List.mem_filter,
    decide_eq_true_eq,true_and,true_implies]
  tauto

theorem forall_records_iff_query {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (P : Record n K → Prop) :
    (∀ z ∈ inputList E a, P z) ↔ ∀ q p, Query E a q p → P (q,p) := by
  rw [forall_inputList_iff]
  constructor
  · rintro ⟨hsep,hanchor,hgate,hsingle,hgatepair,hvertex,hedge⟩ q p hq
    cases hq with
    | separation i j hij p q r hpq => exact hsep i j hij p q hpq r
    | anchor => exact hanchor
    | gate => exact hgate
    | single v c => exact hsingle v c
    | gatePair v c => exact hgatepair v c
    | vertexPair v c d hcd => exact hvertex v c d hcd
    | edgePair u v huv c => exact hedge u v huv c
  · intro h
    exact ⟨fun i j hij p q hpq r => h _ _ (Query.separation i j hij p q r hpq),
      h _ _ Query.anchor,h _ _ Query.gate,fun v c => h _ _ (Query.single v c),
      fun v c => h _ _ (Query.gatePair v c),
      fun v c d hcd => h _ _ (Query.vertexPair v c d hcd),
      fun u v huv c => h _ _ (Query.edgePair u v huv c)⟩

theorem mem_inputList_iff_query {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (q : TargetTree n) (p : K) : (q,p) ∈ inputList E a ↔ Query E a q p := by
  constructor
  · intro hm
    exact ((forall_records_iff_query E a (fun z => Query E a z.1 z.2)).mpr
      (fun _ _ h => h)) (q,p) hm
  · intro hq
    exact ((forall_records_iff_query E a (fun z => z ∈ inputList E a)).mp
      (fun _ h => h)) q p hq

/-- Feasibility of the concrete finite list, with exact prescribed marginals. -/
def ListFeasible {n : Nat} (qs : List (Record n K)) : Prop :=
  ∃ xs : Atoms K (TargetTree n), Probability xs ∧
    (∀ z ∈ xs, ValidTree z.2) ∧
    ∀ r ∈ qs, mass xs (fun T => T.Displays r.1) = r.2

theorem list_feasible_iff {n : Nat} (E : Fin n → Fin n → Prop) (a : K) :
    ListFeasible (inputList E a) ↔ ExpectedFeasible E a := by
  unfold ListFeasible ExpectedFeasible IsLift
  simp only [forall_records_iff_query]

/-- The explicit finite-list reduction, including arbitrary tree-distribution witnesses. -/
theorem inputList_feasible_iff_colorable {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ListFeasible (inputList E a) ↔ ThreeColorable E := by
  rw [list_feasible_iff,expected_subtrees_iff_colorable E hloop a ha0 ha1]

end
end ExpectedSubtrees
