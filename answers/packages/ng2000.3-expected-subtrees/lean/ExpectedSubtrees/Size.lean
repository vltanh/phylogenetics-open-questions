module

public import ExpectedSubtrees.Promises

@[expose] public section

namespace ExpectedSubtrees
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem flatMap_bound {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    omega

private theorem flatMap_bound' {α β : Type} (l : List α) (f : α → List β)
    (m k : Nat) (hl : l.length ≤ m) (h : ∀ a ∈ l, (f a).length ≤ k) :
    (l.flatMap f).length ≤ m*k :=
  (flatMap_bound l f k h).trans (Nat.mul_le_mul_right k hl)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sepRecords_size (n : Nat) :
    (sepRecords n : List (Record n K)).length ≤ 27*(3*n+1)*(3*n+1) := by
  unfold sepRecords
  have h : ((List.finRange (3*n+1)).flatMap fun i =>
    ((List.finRange (3*n+1)).filter fun j => decide (i ≠ j)).flatMap fun j =>
      (List.finRange 3).flatMap fun p =>
        ((List.finRange 3).filter fun q => decide (p ≠ q)).flatMap fun q =>
          (List.finRange 3).map fun r => (sepTree i j p q r, (1 : K))).length ≤
      (3*n+1)*((3*n+1)*27) := by
    apply flatMap_bound' _ _ (3*n+1) ((3*n+1)*27) (by simp)
    intro i hi
    apply flatMap_bound' _ _ (3*n+1) 27
      ((List.length_filter_le _ _).trans (by simp))
    intro j hj
    apply flatMap_bound' _ _ 3 9 (by simp)
    intro p hp
    apply flatMap_bound' _ _ 3 3
      ((List.length_filter_le _ _).trans (by simp))
    intro q hq
    simp
  calc
    _ ≤ (3*n+1)*((3*n+1)*27) := h
    _ = _ := by ring1

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem singleRecords_size (n : Nat) (a : K) : (singleRecords n a).length ≤ 3*n := by
  unfold singleRecords
  have h := flatMap_bound' (List.finRange n)
    (fun v => (List.finRange 3).map fun c => (trueTree (variableIndex v c),beta a))
    n 3 (by simp) (by intro v hv; simp)
  simpa [Nat.mul_comm] using h

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem gateRecords_size (n : Nat) (a : K) : (gateRecords n a).length ≤ 3*n := by
  unfold gateRecords
  have h := flatMap_bound' (List.finRange n)
    (fun v => (List.finRange 3).map fun c => (pairTree (gateIndex n) (variableIndex v c),a))
    n 3 (by simp) (by intro v hv; simp)
  simpa [Nat.mul_comm] using h

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem vertexRecords_size (n : Nat) (a : K) : (vertexRecords n a).length ≤ 9*n := by
  unfold vertexRecords
  have h : ((List.finRange n).flatMap fun v =>
      (List.finRange 3).flatMap fun c =>
        ((List.finRange 3).filter fun d => decide (c ≠ d)).map fun d =>
          (pairTree (variableIndex v c) (variableIndex v d),a)).length ≤ n*9 := by
    apply flatMap_bound' _ _ n 9 (by simp)
    intro v hv
    apply flatMap_bound' _ _ 3 3 (by simp)
    intro c hc
    simp only [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  simpa [Nat.mul_comm] using h

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem edgeRecords_size {n : Nat} (E : Fin n → Fin n → Prop) (a : K) :
    (edgeRecords E a).length ≤ 3*n*n := by
  unfold edgeRecords
  have h : ((List.finRange n).flatMap fun u =>
      ((List.finRange n).filter fun v => decide (E u v)).flatMap fun v =>
        (List.finRange 3).map fun c => (pairTree (variableIndex u c) (variableIndex v c),a)).length ≤
      n*(n*3) := by
    apply flatMap_bound' _ _ n (n*3) (by simp)
    intro u hu
    apply flatMap_bound' _ _ n 3
      ((List.length_filter_le _ _).trans (by simp))
    intro v hv
    simp
  calc
    _ ≤ n*(n*3) := h
    _ = _ := by ring1

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A verified quadratic upper bound for the concrete record list. -/
theorem input_size_bound {n : Nat} (E : Fin n → Fin n → Prop) (a : K) :
    (inputList E a).length ≤ 27*(3*n+1)*(3*n+1) + 15*n + 3*n*n + 2 := by
  simp only [inputList,List.length_append,List.length_cons,List.length_nil]
  have hs := sepRecords_size (K := K) n
  have h1 := singleRecords_size n a
  have h2 := gateRecords_size n a
  have hv := vertexRecords_size n a
  have he := edgeRecords_size E a
  omega

end
end ExpectedSubtrees
