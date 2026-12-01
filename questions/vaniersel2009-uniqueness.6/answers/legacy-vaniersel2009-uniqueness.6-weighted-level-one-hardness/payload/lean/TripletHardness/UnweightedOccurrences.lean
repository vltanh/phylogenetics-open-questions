import TripletHardness.UnweightedBridge

namespace TripletHardness.Unweighted

/-- Exhaustive nine-observation incidence count; the source vertex type is arbitrary. -/
lemma block_occurrences {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (e : Fin m) (x : Leaf n m) :
    (∑ i : Fin 9, if Contains (observation A (e,i)) x then 1 else 0) =
      match x with
      | .a => 5
      | .c => 2
      | .var v => if A.tail e = v ∨ A.head e = v then 3 else 0
      | .b f => if e = f then 7 else 0
      | .z f => if e = f then 7 else 0 := by
  cases x with
  | a => simp [Fin.sum_univ_succ,observation,Contains]
  | c => simp [Fin.sum_univ_succ,observation,Contains]
  | var v =>
      have hloop := hA e
      by_cases ht : A.tail e = v <;> by_cases hh : A.head e = v <;>
        simp_all [Fin.sum_univ_succ,observation,Contains,eq_comm]
  | b f =>
      by_cases h : e = f
      · subst f
        simp [Fin.sum_univ_succ,observation,Contains]
      · simp [Fin.sum_univ_succ,observation,Contains,h,Ne.symm h]
  | z f =>
      by_cases h : e = f
      · subst f
        simp [Fin.sum_univ_succ,observation,Contains]
      · simp [Fin.sum_univ_succ,observation,Contains,h,Ne.symm h]

lemma occurrences_eq_blocks {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (x : Leaf n m) : occurrences A x =
      ∑ e, ∑ i : Fin 9, if Contains (observation A (e,i)) x then 1 else 0 := by
  unfold occurrences inputTriplets
  rw [Finset.sum_image]
  · exact Fintype.sum_prod_type _
  · intro u _ v _ h
    exact observation_injective hA h

/-- Exact occurrence counts on the actual set, not on a triplet multiset. -/
theorem occurrence_formulas {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    occurrences A .a = 5 * m ∧ occurrences A .c = 2 * m ∧
    (∀ v, occurrences A (.var v) = 3 * degree A v) ∧
    (∀ e, occurrences A (.b e) = 7 ∧ occurrences A (.z e) = 7) := by
  have ha : occurrences A .a = 5 * m := by
    rw [occurrences_eq_blocks hA]
    simp_rw [block_occurrences hA]
    simp [Nat.mul_comm]
  have hc : occurrences A .c = 2 * m := by
    rw [occurrences_eq_blocks hA]
    simp_rw [block_occurrences hA]
    simp [Nat.mul_comm]
  refine ⟨ha,hc,?_,?_⟩
  · intro v
    rw [occurrences_eq_blocks hA]
    simp_rw [block_occurrences hA]
    unfold degree
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : A.tail e = v ∨ A.head e = v <;> simp [h]
  · intro e
    constructor
    all_goals rw [occurrences_eq_blocks hA]
    all_goals simp_rw [block_occurrences hA]
    all_goals simp

/-- Degree-three sources yield occurrence at most nine outside two global anchors. -/
theorem bounded_occurrences {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (hdeg : ∀ v, degree A v ≤ 3) (x : Leaf n m) (ha : x ≠ .a) (hc : x ≠ .c) :
    occurrences A x ≤ 9 := by
  rcases occurrence_formulas hA with ⟨_,_,hv,he⟩
  cases x with
  | a => exact False.elim (ha rfl)
  | c => exact False.elim (hc rfl)
  | var v => rw [hv]; have h := hdeg v; omega
  | b e => rw [(he e).1]; norm_num
  | z e => rw [(he e).2]; norm_num

end TripletHardness.Unweighted
