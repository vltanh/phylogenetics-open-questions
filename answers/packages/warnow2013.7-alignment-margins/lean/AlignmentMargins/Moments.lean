module
public import AlignmentMargins.Innovation

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

open scoped Classical

lemma model_root_all {n : ℕ} (M : Model n) (i : Fin n) : i ∈ splitSide M M.root := by
  simp only [splitSide,mem_filter,mem_univ,true_and,below]
  suffices ∀ v : Fin M.k, Relation.ReflTransGen (fun x y => M.parent y = some x) M.root v from
    this (M.tip i)
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    cases h : M.parent v with
    | none => rw [(M.uniqueRoot _).mp h]
    | some p => exact (ih p (M.ordered v p h)).tail h

lemma score_translate {q : ℕ} [NeZero q] (hq : 2 ≤ q) (x y : Fin q) :
    ∑ a, score (a+x) y = 0 := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have eq (a : Fin q) : score (a+x) y =
      (if a = y-x then (1 + 1/(q-1:ℝ)) else 0) - 1/(q-1:ℝ) := by
    simp [score,eq_sub_iff_add_eq]
    split <;> ring
  simp_rw [eq]
  rw [sum_sub_distrib,sum_ite_eq']
  simp
  field_simp
  ring

lemma model_update_score {n q : ℕ} [NeZero q] (hq : 2 ≤ q) (M : Model n)
    (v : Fin M.k) (x y : Fin q) :
    ∑ a, stepLaw M v a * score (a+x) y = edgeParameter M v * score x y := by
  simp only [stepLaw,equalInput,add_mul,sum_add_distrib,ite_mul,zero_mul,← mul_sum,
    score_translate hq,mul_zero,add_zero,sum_ite_eq,mem_univ,ite_true,zero_add]

lemma model_case_score {n q : ℕ} [NeZero q] (hq : 2 ≤ q) (M : Model n)
    (v : Fin M.k) (i j : Fin n) (x y : Fin q) :
    (∑ a, stepLaw M v a *
        score ((if i ∈ splitSide M v then a else 0) + x)
          ((if j ∈ splitSide M v then a else 0) + y)) =
    (if (i ∈ splitSide M v) ≠ (j ∈ splitSide M v) then M.theta v else 1) * score x y := by
  by_cases hi : i ∈ splitSide M v <;> by_cases hj : j ∈ splitSide M v
  · simp [hi,hj,score,← sum_mul,stepLaw_sum]
  · have hv : v ≠ M.root := fun h => hj (h.symm ▸ model_root_all M j)
    simp [hi,hj,model_update_score hq,edgeParameter,hv]
  · have hv : v ≠ M.root := fun h => hi (h.symm ▸ model_root_all M i)
    have symm (u w : Fin q) : score u w = score w u := by simp [score,eq_comm]
    simp [hi,hj]
    simp_rw [symm x]
    rw [model_update_score hq]
    simp [edgeParameter,hv]
  · simp [hi,hj,← sum_mul,stepLaw_sum]

noncomputable def partialPath {n q : ℕ} [NeZero q] (M : Model n) (i : Fin n)
    (s : Finset (Fin M.k)) (z : Fin M.k → Fin q) :=
  ∑ v ∈ s, if i ∈ splitSide M v then z v else 0

lemma model_partial_expectation {n q : ℕ} [NeZero q] (hq : 2 ≤ q) (M : Model n)
    (i j : Fin n) (s : Finset (Fin M.k)) :
    (∑ z : Fin M.k → Fin q, (∏ v, stepLaw M v (z v)) *
      score (partialPath M i s z) (partialPath M j s z)) =
    ∏ v ∈ s, if (i ∈ splitSide M v) ≠ (j ∈ splitSide M v) then M.theta v else 1 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [partialPath,sum_empty,score,ite_true,mul_one,prod_empty]
    exact prod_mass _ (stepLaw_sum M)
  | @insert v s hv ih =>
    rw [prod_insert hv,← ih,mul_sum,prod_resample (stepLaw M) v (stepLaw_sum M v)
      (fun z => score (partialPath M i (insert v s) z) (partialPath M j (insert v s) z))]
    apply sum_congr rfl
    intro z _
    have pass (p : Fin n) (a : Fin q) :
        partialPath M p (insert v s) (Function.update z v a) =
          (if p ∈ splitSide M v then a else 0) + partialPath M p s z := by
      unfold partialPath
      rw [sum_insert hv,Function.update_self]
      congr 1
      apply sum_congr rfl
      intro u hu
      rw [Function.update_of_ne (show u ≠ v from fun he => hv (he ▸ hu))]
    simp_rw [pass]
    rw [model_case_score hq]
    ring

lemma tip_ancestry {n q : ℕ} [NeZero q] (M : Model n) (i : Fin n)
    (z : Fin M.k → Fin q) : partialPath M i univ (innovation M z) = z (M.tip i) := by
  simp only [partialPath,splitSide,mem_filter,mem_univ,true_and,below]
  exact ancestry_sum M z (M.tip i)

/-- `thm:failure` The expected signed score equals the product of the separating edge correlations. -/
lemma pair_moment {n q : ℕ} (hq : 2 ≤ q) (M : Model n) (i j : Fin n) :
    ∑ x : Fin n → Fin q, siteMass M x * score (x i) (x j) = corr M i j := by
  have : NeZero q := ⟨by omega⟩
  rw [model_expectation M (fun x => score (x i) (x j)),corr,
    ← model_partial_expectation hq M i j]
  apply Fintype.sum_equiv (Equiv.ofBijective (innovation M) (innov_bij M))
  intro z
  simp only [Equiv.ofBijective_apply,tip_ancestry]

end AlignmentMarginsProof
