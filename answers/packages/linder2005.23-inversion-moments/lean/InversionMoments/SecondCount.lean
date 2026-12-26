module

public import InversionMoments.SecondStep

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


variable {n L k : ℕ} {eta : Fin L → ℝ} {X Y : Order n}

variable {f : Order n → ℂ} {g : Order n → ℝ} {c d : ℝ}

theorem avgStep_bound (hn : 0 < n) (hl : 2*L ≤ n) (h : ∀ i, 0 ≤ eta i)
    (v : isOrder X) {F : Order n → ℝ}
    (u : ∀ Z, isOrder Z → 0 ≤ g Z ∧ g Z ≤ c * F Z + d) :
    0 ≤ avgStep eta g X ∧ avgStep eta g X ≤ c * avgStep eta F X + d := by
  rcases (show 0 ≤ exposure eta from sum_nonneg fun i _ => h i).eq_or_lt with e|p
  · simpa only [avgStep,ite_eq_left e.symm] using u X v
  obtain ⟨nw,z⟩ := event_normalized n L hn eta h p
  have t (i : Fin n × Fin L) := u _ (order_preserved n i.1 (i.2.val+1) i.1.isLt (by omega) X v)
  simp only [avgStep,ite_eq_right p.ne']
  refine ⟨sum_nonneg fun i _ => mul_nonneg (nw i) (t i).1,?_⟩
  refine (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (t i).2 (nw i)).trans_eq ?_
  simp only [mul_add,mul_left_comm (eventProbability eta _) c,sum_add_distrib,← mul_sum,
    ← sum_mul,z,one_mul]

theorem rate_sq (n k : ℕ) (hl : 2*L ≤ n) (h : ∀ i, 0 ≤ eta i) :
    rateFactor n k eta ^ 2 ≤ 1 := by
  have e : 0 ≤ exposure eta := sum_nonneg fun i _ => h i
  have w : 0 ≤ intensity (angle n k) eta := sum_nonneg fun i _ =>
    mul_nonneg (kernel_bounds _ _).1 (h i)
  have p : intensity (angle n k) eta ≤ (n : ℝ) * exposure eta := by
    unfold exposure intensity
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      ((kernel_bounds _ _).2.trans (by exact_mod_cast (by omega : 2*(i.val+1) ≤ n))) (h i)
  rcases e.eq_or_lt with z|z
  · simp [rateFactor,← z]
  have y := div_le_one_of_le₀ p (by positivity)
  have j := div_nonneg w (show 0 ≤ (n : ℝ)*exposure eta by positivity)
  unfold rateFactor; nlinarith

theorem count_bound (hn : 0 < n) (hl : 2*L ≤ n) (h : ∀ i, 0 ≤ eta i)
    (v : isOrder X) (m : ℕ) (a : Moves n L k f) (hc : 0 ≤ c)
    (u : ∀ Z, isOrder Z → 0 ≤ g Z ∧ g Z ≤ c * sqObs f Z + d) :
    0 ≤ avgCount eta g m X ∧
    avgCount eta g m X ≤ c * ((rateFactor n k eta ^ 2)^m * sqObs f X +
      m * stepCost n eta) + d := by
  induction m generalizing X with
  | zero => simpa only [avgCount,pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero] using u _ v
  | succ m ih =>
    rw [avgCount]
    let q := rateFactor n k eta
    have r (Y : Order n) (w : isOrder Y) :
        0 ≤ avgCount eta g m Y ∧
        avgCount eta g m Y ≤ c * (q^2)^m * sqObs f Y + (c * (m * stepCost n eta) + d) := by
      exact ⟨(ih w).1,(ih w).2.trans_eq (by unfold q; ring)⟩
    have b := avgStep_bound hn hl h v r
    refine ⟨b.1,b.2.trans ?_⟩
    rw [pow_succ (rateFactor n k eta ^ 2),Nat.cast_succ]
    have t := mul_le_mul_of_nonneg_left (second_step hn h a v).1
      (by positivity : 0 ≤ c * (q^2)^m)
    unfold q at *
    have cost := stepCost_nonnegative n h
    have le := rate_sq n k hl h
    have z := pow_le_one₀ (sq_nonneg _) le (n := m)
    linarith only [t,mul_le_mul_of_nonneg_right z (mul_nonneg hc cost)]

end InversionMoments
