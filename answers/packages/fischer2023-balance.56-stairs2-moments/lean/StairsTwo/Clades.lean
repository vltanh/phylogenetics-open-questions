module

/- Adapted from the companion symmetric split toll formalization, PR #616
   (Apache-2.0), preserving the original finite probability model. -/

public import StairsTwo.MomentProofs
import all StairsTwo.Defs
import all StairsTwo.Branching

public noncomputable section
namespace StairsTwo
open scoped BigOperators

/-- One contribution at each internal vertex, indexed by its clade size. -/
def accumulated (h : ℕ → ℝ) : Tree → ℝ
  | .leaf => 0
  | .fork l r => accumulated h l + accumulated h r + h (l.size+r.size)

def expectedClades (M : Model) (n k : ℕ) : ℝ :=
  average M n (accumulated (fun s => if s=k then 1 else 0))

theorem mean_at_leaf (M : Model) (t : Toll) : additiveMean M t 1 = 0 := by
  simp [additiveMean, average, allTrees, Tree.additiveScore, Tree.raw]

theorem variance_at_leaf (M : Model) (t : Toll) : additiveVariance M t 1 = 0 := by
  simp [additiveVariance, mean_at_leaf, average, allTrees, Tree.additiveScore, Tree.raw]

private theorem accumulated_at_leaf (M : Model) (h : ℕ → ℝ) :
    average M 1 (accumulated h) = 0 := by
  simp [average, allTrees, accumulated]

private theorem probability_sum (M : Model) (n : ℕ) (hn : 2 ≤ n) :
    ∑ i ∈ Finset.Ico 1 n, prob M n i = 1 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  have h := average_fork M k (fun _ => 1)
  rw [average_const M _ (by omega)] at h
  calc
    _ = ∑ i ∈ Finset.Ico 1 (k+2),
        prob M (k+2) i * average M i (fun _ => average M (k+2-i) (fun _ => 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hb := Finset.mem_Ico.mp hi
      simp only [average_const M (k+2-i) (by omega), average_const M i (by omega), mul_one]
    _ = 1 := h.symm

theorem rootMean_recurrence (M : Model) (t : Toll) (n : ℕ) (hn : 2 ≤ n) :
    additiveMean M t n = additiveRootMean M t n + ∑ i ∈ Finset.Ico 1 n,
      prob M n i * (additiveMean M t i + additiveMean M t (n-i)) := by
  rw [mean_recurrence M t n hn, additiveRootMean, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold splitValue
  ring

theorem accumulated_recurrence (M : Model) (h : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    average M n (accumulated h) = h n + ∑ i ∈ Finset.Ico 1 n,
      prob M n i * (average M i (accumulated h) + average M (n-i) (accumulated h)) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  rw [average_fork]
  conv_rhs => lhs; rw [← one_mul (h (k+2)), ← probability_sum M (k+2) (by omega), Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hb := Finset.mem_Ico.mp hi
  have hi' : 0 < i := by omega
  have hj' : 0 < k+2-i := by omega
  have hconvert :
      (average M i (fun l => average M (k+2-i) (fun r => accumulated h (.fork l r)))) =
      average M i (fun l => average M (k+2-i)
        (fun r => accumulated h l + accumulated h r + h (k+2))) := by
    apply average_congr
    intro l hl
    apply average_congr
    intro r hr
    rw [accumulated, size_of_mem_allTrees hl, size_of_mem_allTrees hr,
      show i+(k+2-i)=k+2 by omega]
  simp only [hconvert, average_add, average_const _ _ hi', average_const _ _ hj']
  ring

theorem recurrence_unique (M : Model) (h x y : ℕ → ℝ)
    (hx1 : x 1 = 0) (hy1 : y 1 = 0)
    (hx : ∀ n, 2 ≤ n → x n = h n + ∑ i ∈ Finset.Ico 1 n, prob M n i * (x i + x (n-i)))
    (hy : ∀ n, 2 ≤ n → y n = h n + ∑ i ∈ Finset.Ico 1 n, prob M n i * (y i + y (n-i)))
    (n : ℕ) (hn : 1 ≤ n) : x n = y n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n=1
    · rw [hs,hx1,hy1]
    · rw [hx n (by omega),hy n (by omega)]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hb := Finset.mem_Ico.mp hi
      rw [ih i (by omega) (by omega), ih (n-i) (by omega) (by omega)]

theorem mean_accumulated (M : Model) (t : Toll) (n : ℕ) (hn : 1 ≤ n) :
    additiveMean M t n = average M n (accumulated (additiveRootMean M t)) :=
  recurrence_unique M (additiveRootMean M t) (additiveMean M t) (fun n => average M n (accumulated (additiveRootMean M t)))
    (mean_at_leaf M t) (accumulated_at_leaf M _) (rootMean_recurrence M t)
    (accumulated_recurrence M _) n hn

theorem variance_accumulated (M : Model) (t : Toll) (n : ℕ) (hn : 1 ≤ n) :
    additiveVariance M t n = average M n (accumulated (additiveRootVariance M t)) :=
  recurrence_unique M (additiveRootVariance M t) (additiveVariance M t) (fun n => average M n (accumulated (additiveRootVariance M t)))
    (variance_at_leaf M t) (accumulated_at_leaf M _) (variance_recurrence M t)
    (accumulated_recurrence M _) n hn

private theorem accumulated_linear (h : ℕ → ℝ) (n : ℕ) (t : Tree) (ht : t.size ≤ n) :
    accumulated h t = ∑ k ∈ Finset.Icc 2 n,
      accumulated (fun s => if s=k then 1 else 0) t * h k := by
  induction t with
  | leaf => simp [accumulated]
  | fork l r hl hr =>
    have hp := l.size_pos
    have hq := r.size_pos
    simp only [Tree.size] at ht
    have hm : l.size+r.size ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega,ht⟩
    have hone : (∑ k ∈ Finset.Icc 2 n, (if l.size+r.size=k then (1 : ℝ) else 0)*h k) =
        h (l.size+r.size) := by
      rw [Finset.sum_eq_single_of_mem _ hm]
      · simp
      · intro k _ hne
        simp [Ne.symm hne]
    rw [accumulated, hl (by omega), hr (by omega), ← hone]
    simp only [accumulated, add_mul, Finset.sum_add_distrib]

theorem expected_clade_sum (M : Model) (n : ℕ) (h : ℕ → ℝ) :
    average M n (accumulated h) =
      ∑ k ∈ Finset.Icc 2 n, expectedClades M n k * h k := by
  simp only [average_as_mass, expectedClades, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.Icc 2 n)]
  apply Finset.sum_congr rfl
  intro t ht
  rw [accumulated_linear h n t (size_of_mem_allTrees ht).le, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem mean_expected_clades (M : Model) (t : Toll) (n : ℕ) (hn : 1 ≤ n) :
    additiveMean M t n = ∑ k ∈ Finset.Icc 2 n, expectedClades M n k * additiveRootMean M t k := by
  rw [mean_accumulated M t n hn, expected_clade_sum]

theorem variance_expected_clades (M : Model) (t : Toll) (n : ℕ) (hn : 1 ≤ n) :
    additiveVariance M t n = ∑ k ∈ Finset.Icc 2 n, expectedClades M n k * additiveRootVariance M t k := by
  rw [variance_accumulated M t n hn, expected_clade_sum]

/-- Inserting the published closed form for the clade counts gives the explicit additiveMean. -/
theorem mean_clade_formula_of_counts (M : Model) (t : Toll) (n : ℕ) (hn : 1 ≤ n)
    (hcounts : ∀ k ∈ Finset.Icc 2 n, expectedClades M n k = clades M n k) :
    additiveMean M t n = cladeSum M n (additiveRootMean M t) := by
  rw [mean_expected_clades M t n hn, cladeSum]
  exact Finset.sum_congr rfl (fun k hk => by rw [hcounts k hk])

/-- Inserting the published closed form for the clade counts gives the explicit additiveVariance. -/
theorem variance_clade_formula_of_counts (M : Model) (t : Toll) (n : ℕ) (hn : 1 ≤ n)
    (hcounts : ∀ k ∈ Finset.Icc 2 n, expectedClades M n k = clades M n k) :
    additiveVariance M t n = cladeSum M n (additiveRootVariance M t) := by
  rw [variance_expected_clades M t n hn, cladeSum]
  exact Finset.sum_congr rfl (fun k hk => by rw [hcounts k hk])

end StairsTwo
