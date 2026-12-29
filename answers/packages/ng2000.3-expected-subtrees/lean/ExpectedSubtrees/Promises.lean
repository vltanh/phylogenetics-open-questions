module

public import ExpectedSubtrees.Input
public import ExpectedSubtrees.Restriction

@[expose] public section

namespace ExpectedSubtrees
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
noncomputable section
attribute [local instance] Classical.propDecidable

theorem beta_bounds (a : K) (ha : a ≤ 1) : a ≤ beta a ∧ beta a ≤ 1 := by
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hd := div_mul_cancel₀ (1-a) h3
  have hn : 0 ≤ (1-a)/3 := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  dsimp [beta]
  constructor <;> linarith

theorem query_confidence {n : Nat} (E : Fin n → Fin n → Prop) (a c : K)
    (hca : c ≤ a) (ha : a ≤ 1) (q : TargetTree n) (p : K) (hq : Query E a q p) :
    c ≤ p ∧ p ≤ 1 := by
  have hb := beta_bounds a ha
  cases hq
  · exact ⟨hca.trans ha,le_refl _⟩
  · exact ⟨hca.trans ha,le_refl _⟩
  · exact ⟨hca,ha⟩
  · exact ⟨hca.trans hb.1,hb.2⟩
  · exact ⟨hca,ha⟩
  · exact ⟨hca,ha⟩
  · exact ⟨hca,ha⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem query_three_probabilities {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (q : TargetTree n) (p : K) (hq : Query E a q p) : p = a ∨ p = beta a ∨ p = 1 := by
  cases hq <;> simp

theorem unique_sepTree {m : Nat} (i j : Fin m) (hij : i ≠ j)
    (p q r : Fin 3) (hpq : p ≠ q) : (sepTree i j p q r).Unique := by
  simp [sepTree,BTree.Unique,BTree.Mem,lab,hij,hpq]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem query_unique {n : Nat} (E : Fin n → Fin n → Prop) (hloop : ∀ v, ¬ E v v)
    (a : K) (q : TargetTree n) (p : K) (hq : Query E a q p) : q.Unique := by
  cases hq with
  | separation i j hij p q r hpq => exact unique_sepTree i j hij p q r hpq
  | anchor => simp [anchorTree,BTree.Unique,BTree.Mem,lab]
  | gate => exact unique_trueTree _
  | single v c => exact unique_trueTree _
  | gatePair v c => exact unique_pairTree _ _ (Ne.symm (variable_ne_gate v c))
  | vertexPair v c d hcd =>
    apply unique_pairTree
    intro he
    exact hcd (variableIndex_injective v v c d he).2
  | edgePair u v huv c =>
    apply unique_pairTree
    intro he
    have huv' := (variableIndex_injective u v c c he).1
    subst v
    exact hloop u huv

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem query_small {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (q : TargetTree n) (p : K) (hq : Query E a q p) : q.leafCount = 3 ∨ q.leafCount = 6 := by
  cases hq <;> simp [sepTree,anchorTree,BTree.leafCount]

theorem allTrue_valid (n : Nat) : ValidTree (allTrueTree n) :=
  ⟨canonical_unique _,canonical_full _⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem queries_jointly_compatible {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (q : TargetTree n) (p : K) (hq : Query E a q p) :
    (allTrueTree n).Displays q := by
  cases hq with
  | separation i j hij p q r hpq =>
    exact (display_sep _ i j hij p q r hpq).mpr (canonical_separated _ i j hij p q r hpq)
  | anchor => exact (display_anchor _).mpr (canonical_anchor_trip _ _ 0 1 (by decide))
  | gate => simp [allTrueTree,display_single,canonical_truth]
  | single v c => simp [allTrueTree,display_single,canonical_truth]
  | gatePair v c =>
    exact (canonical_pair _ _ _ (Ne.symm (variable_ne_gate v c))).mpr ⟨rfl,rfl⟩
  | vertexPair v c d hcd =>
    apply (canonical_pair _ _ _ ?_).mpr ⟨rfl,rfl⟩
    intro he
    exact hcd (variableIndex_injective v v c d he).2
  | edgePair u v huv c =>
    apply (canonical_pair _ _ _ ?_).mpr ⟨rfl,rfl⟩
    intro he
    have huv' := (variableIndex_injective u v c c he).1
    subst v
    exact hloop u huv

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem witnessLaw_length {n : Nat} (a : K) (color : Fin n → Fin 3) :
    (witnessLaw a color).length = 4 := rfl

theorem witnessTree_size {n : Nat} (color : Fin n → Fin 3) (r : Fin 4) :
    (witnessTree color r).leafCount = 9*n+4 := by
  rw [witnessTree,canonical_leafCount]
  omega

theorem four_tree_lift {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ExpectedFeasible E a ↔ ∃ color : Fin n → Fin 3, IsLift E a (witnessLaw a color) := by
  constructor
  · intro h
    obtain ⟨color,hc⟩ := (expected_subtrees_iff_colorable E hloop a ha0 ha1).mp h
    exact ⟨color,coloring_lift E a ha0 ha1.le color hc⟩
  · rintro ⟨color,hc⟩
    exact ⟨witnessLaw a color,hc⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- For complete candidate trees and the valid generated queries, display is
literal leaf deletion plus suppression, up to swapping children. -/
theorem query_literal_restriction {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (q : TargetTree n) (p : K) (hq : Query E a q p)
    (T : TargetTree n) (hT : ValidTree T) :
    T.Displays q ↔ T.Restricts q :=
  BTree.displays_iff_restriction T q hT.1 (query_unique E hloop a q p hq)

theorem index_cases {n : Nat} (i : Fin (3*n+1)) :
    i = gateIndex n ∨ ∃ v : Fin n, ∃ c : Fin 3, i = variableIndex v c := by
  by_cases hi : i.val = 0
  · exact Or.inl (Fin.ext hi)
  · right
    let v : Fin n := ⟨(i.val-1)/3,by have hn := i.isLt; omega⟩
    let c : Fin 3 := ⟨(i.val-1)%3,Nat.mod_lt _ (by decide)⟩
    refine ⟨v,c,?_⟩
    apply Fin.ext
    dsimp [v,c,variableIndex]
    omega

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Every output taxon occurs in an input subtree, including the anchor. -/
theorem every_taxon_active {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (x : Label (3*n+1)) : ∃ q p, Query E a q p ∧ q.Mem x := by
  cases x with
  | none => exact ⟨anchorTree n,1,Query.anchor,Or.inr rfl⟩
  | some ip =>
    rcases ip with ⟨i,p⟩
    rcases index_cases i with hi | ⟨v,c,hi⟩
    · subst i
      exact ⟨trueTree (gateIndex n),a,Query.gate,(mem_trueTree _ _).mpr ⟨p,rfl⟩⟩
    · subst i
      exact ⟨trueTree (variableIndex v c),beta a,Query.single v c,
        (mem_trueTree _ _).mpr ⟨p,rfl⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem query_values_eq {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (q s : TargetTree n) (p r : K) (hp : Query E a q p) (hr : Query E a s r)
    (he : q = s) : p = r := by
  cases hp <;> cases hr <;>
    simp_all [sepTree,anchorTree,trueTree,pairTree,lab,gateIndex,variableIndex] <;> omega

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem input_probability_functional {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (q : TargetTree n) (p r : K)
    (hp : (q,p) ∈ inputList E a) (hr : (q,r) ∈ inputList E a) : p = r :=
  query_values_eq E a q q p r ((mem_inputList_iff_query E a q p).mp hp)
    ((mem_inputList_iff_query E a q r).mp hr) rfl

end
end ExpectedSubtrees
