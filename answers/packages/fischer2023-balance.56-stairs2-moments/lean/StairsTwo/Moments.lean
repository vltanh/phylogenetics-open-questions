module

public import StairsTwo.ClosedForms
import all StairsTwo.Defs
import all StairsTwo.Branching

@[expose] public noncomputable section
namespace StairsTwo
open scoped BigOperators

def rawSecond (M : Model) (w : Toll) (n : ℕ) : ℝ := average M n (fun t => (t.raw w)^2)

private theorem squared_fork (M : Model) (w : Toll) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    (average M i (fun l => average M j (fun r => ((l.fork r).raw w)^2))) =
      rawSecond M w i + rawSecond M w j + 2 * additiveMean M w i * additiveMean M w j +
      2 * w i j * (additiveMean M w i + additiveMean M w j) + (w i j)^2 := by
  calc
    _ = average M i (fun l => average M j (fun r =>
        (l.raw w)^2 + (r.raw w)^2 + (2 * l.raw w) * r.raw w +
        (2 * w i j) * l.raw w + (2 * w i j) * r.raw w + (w i j)^2)) := by
      apply average_congr
      intro l hl
      apply average_congr
      intro r hr
      rw [Tree.raw, size_of_mem_allTrees hl, size_of_mem_allTrees hr]
      ring
    _ = _ := by
      have hp : (average M i fun l => (2 * l.raw w) * additiveMean M w j) =
          (2 * additiveMean M w j) * additiveMean M w i := by
        change _ = (2 * additiveMean M w j) * average M i (fun l => l.raw w)
        rw [← average_mul]
        exact average_congr M i (fun _ _ => by ring)
      simp only [average_add, average_const M j hj, average_const M i hi, average_mul]
      change rawSecond M w i + rawSecond M w j +
        (average M i fun l => (2 * l.raw w) * additiveMean M w j) +
        (2 * w i j) * additiveMean M w i + (2 * w i j) * additiveMean M w j + (w i j)^2 = _
      rw [hp]
      ring

theorem rawSecond_recurrence (M : Model) (w : Toll) (n : ℕ) (hn : 2 ≤ n) :
    rawSecond M w n = ∑ i ∈ Finset.Ico 1 n, prob M n i *
      (rawSecond M w i + rawSecond M w (n-i) + 2 * additiveMean M w i * additiveMean M w (n-i) +
        2 * w i (n-i) * (additiveMean M w i + additiveMean M w (n-i)) + (w i (n-i))^2) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2, by omega⟩
  conv_lhs => unfold rawSecond; rw [average_fork]
  apply Finset.sum_congr rfl
  intro i hi
  have hs := Finset.mem_Ico.mp hi
  rw [squared_fork M w i (k+2-i) (by omega) (by omega)]

theorem reflected_sum (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.Ico 1 n, f (n-i)) = ∑ i ∈ Finset.Ico 1 n, f i := by
  rw [Finset.sum_Ico_reflect f 1 (m := n) (n := n) (by omega)]
  simp

private theorem triangle_single (a b X Y : Coeff) (n : ℕ) :
    (∑ i ∈ Finset.Ico 1 n, a (min i (n-i)) * b (max i (n-i)) * X i * Y (n-i)) =
      triangle a b X Y n := by
  let f : ℕ → ℝ := fun i => a (min i (n-i)) * b (max i (n-i)) * X i * Y (n-i)
  let g : ℕ → ℝ := fun i => if i<n-i then a i*b (n-i)*(X i*Y (n-i)+Y i*X (n-i))
    else if i=n-i then a i*b i*X i*Y i else 0
  have he : (∑ i ∈ Finset.Ico 1 n, (f i + f (n-i))) =
      ∑ i ∈ Finset.Ico 1 n, (g i + g (n-i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have href : n-(n-i)=i := by omega
    rcases lt_trichotomy i (n-i) with h | h | h
    · simp only [f, g, href, min_eq_left h.le, min_eq_right h.le, max_eq_left h.le, max_eq_right h.le,
        if_pos h, if_neg (by omega : ¬n-i < i), if_neg (by omega : n-i ≠ i), add_zero]
      ring
    · dsimp only [f, g]
      simp only [href]
      rw [← h]
      simp
    · simp only [f, g, href, min_eq_left h.le, min_eq_right h.le, max_eq_left h.le, max_eq_right h.le,
        if_pos h, if_neg (by omega : ¬i < n-i), if_neg (by omega : i ≠ n-i), zero_add]
      ring
  simp only [Finset.sum_add_distrib, reflected_sum] at he
  change (∑ i ∈ Finset.Ico 1 n, f i) = ∑ i ∈ Finset.Ico 1 n, g i
  linarith

theorem triangleIdentity {r : ℕ} (a b : Fin r → Coeff) (X Y : Coeff) (n : ℕ) : bilinear (factors a b) X Y n = ∑ k, triangle (a k) (b k) X Y n := by
  simp only [bilinear, factors, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => triangle_single (a k) (b k) X Y n)

theorem mean_scale (M : Model) (n : ℕ) : mean M n = additiveMean M ratio n / (n-1 : ℕ) := by
  unfold mean additiveMean
  rw [div_eq_inv_mul, ← average_mul]
  apply average_congr M n
  intro t ht
  rw [Tree.stairs, size_of_mem_allTrees ht, div_eq_inv_mul]

theorem variance_scale (M : Model) (n : ℕ) :
    variance M n = additiveVariance M ratio n / ((n-1 : ℕ) : ℝ)^2 := by
  unfold variance additiveVariance
  rw [div_eq_inv_mul, ← average_mul]
  apply average_congr M n
  intro t ht
  rw [Tree.stairs, size_of_mem_allTrees ht, mean_scale, ← sub_div, div_pow, div_eq_inv_mul]

private def centeredRatio (i j : ℕ) : ℝ := if i=j then 0 else ratio i j-1

private theorem centered_eq (i j : ℕ) (hi : 0 < i) :
    centeredRatio i j = ratio i j-1 := by
  by_cases h : i=j
  · subst j
    have hz : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
    simp [centeredRatio, ratio, hi.ne', hz]
  · simp [centeredRatio, h]

private theorem centered_raw (t : Tree) :
    t.raw centeredRatio = t.raw ratio - ((t.size-1 : ℕ) : ℝ) := by
  induction t with
  | leaf => norm_num [Tree.raw, Tree.size]
  | fork l r hl hr =>
    have h := l.size_pos
    have k := r.size_pos
    rw [Tree.raw, Tree.raw, hl, hr, centered_eq _ _ h, Tree.size]
    rw [Nat.cast_sub (by omega : 1 ≤ l.size), Nat.cast_sub (by omega : 1 ≤ r.size),
      Nat.cast_sub (by omega : 1 ≤ l.size+r.size), Nat.cast_add]
    push_cast
    ring

private theorem centered_mean (M : Model) (n : ℕ) (hn : 0 < n) :
    additiveMean M centeredRatio n = additiveMean M ratio n - ((n-1 : ℕ) : ℝ) := by
  unfold additiveMean
  rw [← average_const M n hn ((n-1 : ℕ) : ℝ), ← average_sub]
  apply average_congr M n
  intro t ht
  simp [Tree.additiveScore, centered_raw, size_of_mem_allTrees ht]

private theorem centered_variance (M : Model) (n : ℕ) (hn : 0 < n) :
    additiveVariance M centeredRatio n = additiveVariance M ratio n := by
  unfold additiveVariance
  rw [centered_mean M n hn]
  apply average_congr M n
  intro t ht
  simp only [Tree.additiveScore, centered_raw, size_of_mem_allTrees ht]
  ring

theorem finiteLowerBound (n : ℕ) (hn : 4≤n) : (49/1620 : ℝ)*n ≤ ((n-1 : ℕ) : ℝ)^2*variance .yule n ∧ (49/2880 : ℝ)*n ≤ ((n-1 : ℕ) : ℝ)^2*variance .uniform n := by
  have hz : ((n-1 : ℕ) : ℝ)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  simp only [variance_scale, mul_div_cancel₀ _ hz]
  have hs : Symmetric centeredRatio := by
    intro i j
    by_cases h : i=j
    · subst j
      rfl
    · simp only [centeredRatio, if_neg h, if_neg (Ne.symm h), ratio, min_comm j i, max_comm j i]
  have hd : ∀ i, centeredRatio i i = 0 := by simp [centeredRatio]
  have hy := yule_linear_bound centeredRatio hs hd n hn
  have hp := pda_linear_bound centeredRatio hs hd n hn
  rw [centered_variance _ _ (by omega)] at hy hp
  norm_num [centeredRatio, ratio] at hy hp
  exact ⟨by linarith, by linarith⟩

theorem centerOrder : alpha .uniform < 1/2 ∧ (1/2 : ℝ) < alpha .yule := by
  constructor
  · have hp : Real.pi < (16 : ℝ)/5 := by linarith [Real.pi_lt_d2]
    have h : (5 : ℝ)/2 < 8/Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by linarith)
    unfold alpha
    linarith
  · unfold alpha
    nlinarith [Real.pi_gt_d2, sq_nonneg (Real.pi - 3.14)]

end StairsTwo
