module

public import SShape.ClosedForms
import all SShape.Defs
import all SShape.Branching

@[expose] public noncomputable section
namespace SShape
open scoped BigOperators

private theorem hook_pos (t : Tree) : 0 < t.hook := by
  induction t with
  | leaf => decide
  | fork l r hl hr =>
    have hl' := l.size_pos
    have hr' := r.size_pos
    exact Nat.mul_pos (Nat.mul_pos (by omega) hl) hr

theorem hook_identity (t : Tree) : t.score=Real.log t.hook := by
  induction t with
  | leaf => simp [Tree.score, Tree.hook]
  | fork l r hl hr =>
    have hl' : (l.hook : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hook_pos l).ne'
    have hr' : (r.hook : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hook_pos r).ne'
    have hn : (↑(l.size+r.size-1 : ℕ) : ℝ) ≠ 0 := by
      have hs := l.size_pos
      have ht := r.size_pos
      exact Nat.cast_ne_zero.mpr (by omega)
    simp only [Tree.score, Tree.hook, Nat.cast_mul, hl, hr, Real.log_mul hn hl',
      Real.log_mul (mul_ne_zero hn hl') hr']
    ring

private theorem yule_weight_hook (t : Tree) : t.weight .yule * t.hook = (t.size-1).factorial := by
  induction t with
  | leaf => decide
  | fork l r hl hr =>
    have hl' := l.size_pos
    have hr' := r.size_pos
    simp only [Tree.weight, Tree.hook, Tree.size, branchWeight]
    have he := Nat.choose_mul_factorial_mul_factorial
      (show l.size-1 ≤ l.size+r.size-2 by omega)
    rw [show l.size+r.size-2-(l.size-1)=r.size-1 by omega, ← hl, ← hr] at he
    calc
      _ = ((l.size+r.size-2).choose (l.size-1) * (l.weight .yule * l.hook) *
          (r.weight .yule * r.hook)) * (l.size+r.size-1) := by ring
      _ = _ := by
        rw [he, show l.size+r.size-1=(l.size+r.size-2)+1 by omega, Nat.factorial_succ]
        ring

theorem yule_probability (t : Tree) :
    (t.weight .yule : ℝ)/total .yule t.size=Real.exp (-t.score) := by
  have hs := t.size_pos
  have hh : (t.hook : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hook_pos t).ne'
  have ht : (total .yule t.size : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (total_pos .yule hs).ne'
  rw [hook_identity, Real.exp_neg, Real.exp_log (by exact_mod_cast hook_pos t), ← one_div]
  apply (div_eq_div_iff ht hh).mpr
  simp only [one_mul]
  exact_mod_cast (yule_weight_hook t).trans (by conv_rhs => rw [← show t.size-1+1=t.size by omega, yule_total])

private def logToll (i j : ℕ) : ℝ := Real.log (i+j-1 : ℕ)

private theorem index_logToll (t : Tree) : t.index logToll = t.score := by
  induction t with
  | leaf => rfl
  | fork l r hl hr => simp [Tree.index, Tree.score, logToll, hl, hr]

private theorem mean_logToll (M : Model) (n : ℕ) : tollMean M logToll n = mean M n := by
  unfold tollMean mean
  exact average_congr _ _ (fun t _ => index_logToll t)

private theorem variance_logToll (M : Model) (n : ℕ) :
    tollVariance M logToll n = variance M n := by
  unfold tollVariance variance
  simp only [index_logToll, mean_logToll]

theorem finite_mean (M : Model) (n : ℕ) (hn : 1≤n) : mean M n=mu M n := by
  rw [← mean_logToll, mean_clade_formula_of_counts M logToll n hn (fun k hk =>
    expected_closed M n k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)]
  unfold cladeSum mu
  apply Finset.sum_congr rfl
  intro k hk
  have hb := Finset.mem_Icc.mp hk
  congr 1
  unfold rootMean
  calc
    _ = ∑ i ∈ Finset.Ico 1 k, prob M k i * Real.log (k-1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_Ico.mp hi
      rw [logToll, show i+(k-i)=k by omega]
    _ = _ := by rw [← Finset.sum_mul, probability_sum M k hb.1, one_mul]

theorem finite_variance (M : Model) (n : ℕ) (hn : 1≤n) :
    variance M n=∑ k ∈ Finset.Icc 2 n, clade M n k*rootVar M k := by
  rw [← variance_logToll, variance_clade_formula_of_counts M logToll n hn (fun k hk =>
    expected_closed M n k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)]
  unfold cladeSum
  apply Finset.sum_congr rfl
  intro k hk
  have hb := Finset.mem_Icc.mp hk
  congr 1
  unfold rootVariance rootVar
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_Ico.mp hi
  rw [splitValue, mean_logToll, mean_logToll, mean_logToll, finite_mean M i hi'.1,
    finite_mean M (k-i) (by omega), finite_mean M k (by omega), logToll,
    show i+(k-i)=k by omega]
  ring

theorem externalTree_skeleton (t : Tree) : t.skeleton.externalTree = t := by
  induction t with
  | leaf => rfl
  | fork l r hl hr => simp [Tree.skeleton, Skeleton.externalTree, hl, hr]

theorem skeleton_externalTree (s : Skeleton) : s.externalTree.skeleton = s := by
  induction s with
  | empty => rfl
  | node l r hl hr => simp [Tree.skeleton, Skeleton.externalTree, hl, hr]

theorem skeleton_key_count (t : Tree) : t.skeleton.keys = t.size-1 := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    have hl' := l.size_pos
    have hr' := r.size_pos
    simp only [Tree.skeleton, Skeleton.keys, Tree.size, hl, hr]
    omega

theorem skeleton_score (t : Tree) : t.skeleton.shape = t.score := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    have hl' := l.size_pos
    have hr' := r.size_pos
    simp only [Tree.skeleton, Skeleton.shape, Tree.score, hl, hr, skeleton_key_count]
    rw [show l.size-1+(r.size-1)+1=l.size+r.size-1 by omega]

private theorem uniform_weight (t : Tree) : t.weight .uniform = 1 := by
  induction t with
  | leaf => rfl
  | fork l r hl hr => simp [Tree.weight, branchWeight, hl, hr]

theorem uniform_probability (t : Tree) :
    (t.weight .uniform : ℝ) / total .uniform t.size = 1 / cat (t.size-1) := by
  rw [uniform_weight, Nat.cast_one, ← show t.size-1+1=t.size by
    have h := t.size_pos
    omega, uniform_total, Nat.add_sub_cancel, cat_eq]

private theorem yule_reciprocal (t : Tree) : mass .yule t.size t = 1/t.hook := by
  rw [mass, yule_probability, hook_identity, Real.exp_neg,
    Real.exp_log (by exact_mod_cast hook_pos t), one_div]

/-- Choosing Yule on a tie attains the smallest sum of the two errors for equal priors. -/
theorem likelihood_optimal (n : ℕ) (classifyYule : Tree → Bool) :
    error .yule n + error .uniform n ≤
      average .yule n (fun t => if classifyYule t then 0 else 1) +
        average .uniform n (fun t => if classifyYule t then 1 else 0) := by
  simp only [error, average_as_mass, decide_true, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t ht
  have hsize := size_of_mem_allTrees ht
  have hy := yule_reciprocal t
  have hu := uniform_probability t
  rw [← hsize]
  rw [hy, mass, hu]
  have hh : 0 < (t.hook : ℝ) := by exact_mod_cast hook_pos t
  have hc : 0 < (cat (t.size-1) : ℝ) := by
    have hs := t.size_pos
    have h := total_pos .uniform hs
    rw [← show t.size-1+1=t.size by omega, uniform_total, ← cat_eq] at h
    exact_mod_cast h
  by_cases h : t.hook ≤ cat (t.size-1)
  · have he : (1 : ℝ) / cat (t.size-1) ≤ 1 / t.hook :=
      one_div_le_one_div_of_le hh (by exact_mod_cast h)
    cases classifyYule t <;> simp [h] <;> simpa only [one_div] using he
  · have he : (1 : ℝ) / t.hook ≤ 1 / cat (t.size-1) :=
      one_div_le_one_div_of_le hc (by exact_mod_cast (Nat.le_of_not_ge h))
    cases classifyYule t <;> simp [h] <;> simpa only [one_div] using he

theorem add_errors_transfer (n : ℕ) (classifyYule : Tree → Bool) (bound : ℝ)
    (hY : average .yule n (fun t => if classifyYule t then 0 else 1) ≤ bound)
    (hU : average .uniform n (fun t => if classifyYule t then 1 else 0) ≤ bound) :
    ∀ M, error M n ≤ 2*bound := by
  have hsum := (likelihood_optimal n classifyYule).trans (add_le_add hY hU)
  have nonneg (M : Model) : 0 ≤ error M n := by
    unfold error average
    refine div_nonneg (Finset.sum_nonneg ?_) (by positivity)
    intro t _
    exact mul_nonneg (Nat.cast_nonneg _) (by dsimp only; split <;> norm_num)
  intro M
  cases M
  · linarith [nonneg .yule]
  · linarith [nonneg .uniform]

end SShape
