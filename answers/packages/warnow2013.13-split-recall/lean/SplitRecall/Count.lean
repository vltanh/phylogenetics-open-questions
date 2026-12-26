module

public import SplitRecall.Ball
public import SplitRecall.Laws

open scoped Classical

@[expose] public section

namespace SplitRecallResult

open SplitRecall Finset

theorem finite_report_bound {X O : Type*} [Fintype X] [Fintype O]
    (n b : ℕ) (hn : 4 ≤ n) (hb : b ≤ n-3) (a : Fin n)
    (law : Finset (Finset (Fin n)) → X → ℝ)
    (valid : ∀ S, binarySplitEncoding n a S → validLaw (law S))
    (kernel : X → O → ℝ) (random : ∀ x, validLaw (kernel x))
    (report : O → Finset (Finset (Fin n))) (budget : ∀ o, (report o).card ≤ n-3) :
    (∑ S ∈ Finset.univ.filter (binarySplitEncoding n a),
      ∑ x, law S x * ∑ o, if b ≤ (S ∩ report o).card then kernel x o else 0)
      ≤ (Fintype.card X : ℝ) * (((n-3).choose b * oddProduct (n-3-b) : ℕ) : ℝ) := by
  let T := univ.filter (binarySplitEncoding n a)
  let M := (((n-3).choose b * oddProduct (n-3-b) : ℕ) : ℝ)
  have each (x : X) (o : O) :
      (∑ S ∈ T, if b ≤ (S ∩ report o).card then kernel x o else 0) ≤ kernel x o * M := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ ((random x).1 o)
    unfold T M
    rw [filter_filter]
    exact_mod_cast split_ball_choose n b hn hb a (report o) (budget o)
  have all (x : X) (_ : x ∈ univ) :
      (∑ S ∈ T, law S x * ∑ o, if b ≤ (S ∩ report o).card then kernel x o else 0) ≤ M := by
    refine le_trans (b := ∑ S ∈ T, ∑ o, if b ≤ (S ∩ report o).card then kernel x o else 0) ?_ ?_
    · refine sum_le_sum fun S hs => mul_le_of_le_one_left ?_
        ((valid S (mem_filter.mp hs).2).le_one x)
      exact sum_nonneg fun o _ => ite_nonneg ((random x).1 o) le_rfl
    rw [sum_comm]
    refine (sum_le_sum fun o _ => each x o).trans ?_
    rw [← sum_mul,(random x).2,one_mul]
  rw [sum_comm]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum all

end SplitRecallResult
