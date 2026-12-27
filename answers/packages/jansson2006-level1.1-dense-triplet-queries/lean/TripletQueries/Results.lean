module
public import TripletQueries.Defs
public section

namespace TripletQueries

private def aTree : Tree := .join (.leaf 0) (.leaf 1)
private def bTree : Tree := .join (.leaf 2) (.leaf 3)
private def zTree : Tree := .leaf 4
private def witness : Network :=
  .gall [.split (.leaf 0) (.leaf 1)] [.split (.leaf 2) (.leaf 3)] (.leaf 4)

private theorem witness_left : Switching witness (.join (.join aTree zTree) bTree) :=
  .left (.cons (.split (.leaf 0) (.leaf 1)) .nil)
    (.cons (.split (.leaf 2) (.leaf 3)) .nil) (.leaf 4)

private theorem witness_right : Switching witness (.join (.join bTree zTree) aTree) :=
  .right (.cons (.split (.leaf 0) (.leaf 1)) .nil)
    (.cons (.split (.leaf 2) (.leaf 3)) .nil) (.leaf 4)

private def positiveClade (i : Fin 4) : Tree :=
  ![aTree,bTree,.join aTree zTree,.join bTree zTree] i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem five_positive_check :
    ∀ q : Cell 5, five false q ∈ q.val ∧
      ∃ i : Fin 4, (five false q).val ∉ (positiveClade i).leaves ∧
        ∀ x : Fin 5, x ∈ q.val → x ≠ five false q → x.val ∈ (positiveClade i).leaves := by
  decide +kernel

theorem five_positive : Positive (five false) := by
  refine ⟨fun q => (five_positive_check q).1, witness, ⟨_,witness_left,?_⟩,?_⟩
  · decide +kernel
  · intro q
    obtain ⟨i,hout,hin⟩ := (five_positive_check q).2
    have certificate (t : Tree) (ht : Switching witness t)
        (hs : Subtree (positiveClade i) t) :
        ∃ t s, Switching witness t ∧ Subtree s t ∧ (five false q).val ∉ s.leaves ∧
          (∀ x ∈ q.val, x ≠ five false q → x.val ∈ s.leaves) :=
      ⟨t, positiveClade i, ht, hs, hout, hin⟩
    fin_cases i
    · exact certificate _ witness_left (.left (.left (.here aTree)))
    · exact certificate _ witness_left (.right (.here bTree))
    · exact certificate _ witness_left (.left (.here (.join aTree zTree)))
    · exact certificate _ witness_right (.left (.here (.join bTree zTree)))

theorem same_transcript {n : Nat} (P : Program n) (T : Table n)
    (q : Cell n) (v : Fin n) (h : q ∉ (run T P).2) :
    run (edit T q v) P = run T P := by
  induction P with
  | halt b => rfl
  | query u next ih =>
    have h' : q ∉ insert u (run T (next (T u))).2 := h
    have hu : u ≠ q := by
      rintro rfl
      exact h' (Finset.mem_insert_self _ _)
    have hn : q ∉ (run T (next (T u))).2 := fun hq => h' (Finset.mem_insert_of_mem hq)
    have hv : edit T q v u = T u := Function.update_of_ne hu _ _
    rw [run, run, hv, ih (T u) hn]

private theorem acceptance_change_le {n m : Nat} (A : Algorithm n m) (T : Table n)
    (q : Cell n) (v : Fin n) :
    accept A T - accept A (edit T q v) ≤
      ∑ i, if q ∈ (run T (A.program i)).2 then A.weight i else 0 := by
  unfold accept
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hq : q ∈ (run T (A.program i)).2
  · simp only [ite_eq_left hq]
    have hw := A.nonnegative i
    split <;> split <;> linarith
  · rw [same_transcript (A.program i) T q v hq]
    simp [hq]

theorem promised_query_bound {n m : Nat} (A : Algorithm n m) (T alt : Table n)
    (U : Finset (Cell n)) (_hs : Sensitive T U alt) (ε : ℝ)
    (_he : 0 ≤ ε ∧ ε < 1/2) (hp : 1-ε ≤ accept A T)
    (hm : ∀ q ∈ U, accept A (edit T q (alt q)) ≤ ε) :
    (1-2*ε) * (U.card : ℝ) ≤ cost A T := by
  rw [cost]
  calc
    _ = ∑ _ ∈ U, (1-2*ε) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ q ∈ U, ∑ i, if q ∈ (run T (A.program i)).2 then A.weight i else 0 := by
      apply Finset.sum_le_sum
      intro q hq
      linarith [acceptance_change_le A T q (alt q), hm q hq]
    _ = ∑ i, ∑ q ∈ U, if q ∈ (run T (A.program i)).2 then A.weight i else 0 :=
      Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm ((↑_ : ℝ)) (A.weight i)]
      apply mul_le_mul_of_nonneg_left _ (A.nonnegative i)
      exact_mod_cast Finset.card_le_card (by
        intro q hq
        exact (Finset.mem_filter.mp hq).2)

theorem cubic_decision_from_family (n : Nat)
    (family : ∃ (T : Table n) (U : Finset (Cell n)) (alt : Table n),
      Sensitive T U alt ∧ ((n - 2) / 3)^3 ≤ U.card) :
    ∃ T : Table n, Positive T ∧ ∀ (m : Nat) (A : Algorithm n m) (ε : ℝ),
      (0 ≤ ε ∧ ε < 1/2) →
      (∀ V : Table n, Valid V → ((Positive V → 1-ε ≤ accept A V) ∧ (¬Positive V → accept A V ≤ ε))) →
      (1-2*ε) * ((((n-2)/3)^3 : Nat) : ℝ) ≤ cost A T := by
  obtain ⟨T,U,alt,hS,hcard⟩ := family
  refine ⟨T,hS.1,?_⟩
  intro m A ε he hCorrect
  have hT := (hCorrect T hS.1.1).1 hS.1
  have hAlt : ∀ q ∈ U, accept A (edit T q (alt q)) ≤ ε := by
    intro q hq
    obtain ⟨hIn,hN⟩ := hS.2 q hq
    have hV : Valid (edit T q (alt q)) := by
      intro c
      by_cases h : c = q
      · subst c
        simpa [edit] using hIn
      · simpa only [edit, Function.update_of_ne h] using hS.1.1 c
    exact (hCorrect _ hV).2 hN
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by linarith [he.2])).trans
    (promised_query_bound A T alt U hS ε he hT hAlt)

end TripletQueries
