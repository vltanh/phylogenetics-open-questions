module

public import InversionMoments.SecondCount

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


variable {n L k : ℕ} {eta : Fin L → ℝ} {X Y : Order n}

variable {f : Order n → ℂ} {g : Order n → ℝ} {c d : ℝ}

theorem mean_count (mu : ℝ) (h : 0 ≤ mu) :
    HasSum (fun m : ℕ => poissonMass mu m * m) mu := by
  have z := ((poisson_normalized mu h).2).mul_left mu
  rw [mul_one] at z
  let F := fun m : ℕ => poissonMass mu m * m
  have a : HasSum (fun m => F (m+1)) mu := by
    refine z.congr_fun fun m => ?_
    unfold F poissonMass
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    have y : 0 < (m : ℝ) + 1 := by positivity
    field_simp
  simpa only [F,sum_range_one,Nat.cast_zero,mul_zero,add_zero] using
    (hasSum_nat_add_iff (f := F) 1).mp a

private theorem generated (mu q : ℝ) :
    HasSum (fun m : ℕ => poissonMass mu m * q^m) (Real.exp (mu*(q-1))) := by
  have s := (NormedSpace.expSeries_div_hasSum_exp (mu*q)).mul_left (Real.exp (-mu))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,show -mu + mu*q=mu*(q-1) by ring] at s
  refine s.congr_fun fun m => ?_
  rw [poissonMass,mul_pow]; ring

private theorem mixed_bound {F : ℕ → ℝ} {mu q v b : ℝ}
    (hm : 0 ≤ mu) (hq : q^2 ≤ 1) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hb : (1-q)^2*v ≤ b)
    (p : ∀ m, 0 ≤ F m ∧ F m ≤ c*((q^2)^m * v + m*b) + d) :
    0 ≤ ∑' m, poissonMass mu m * F m ∧
    ∑' m, poissonMass mu m * F m ≤ c*(Real.exp (mu*(q-1))^2 * v + 2 * mu*b) + d := by
  have r := poisson_normalized mu hm
  have u := ((((generated mu (q^2)).mul_right v).add
    ((mean_count mu hm).mul_right b)).mul_left c).add (r.2.mul_right d)
  have j (m : ℕ) : 0 ≤ poissonMass mu m * F m := mul_nonneg (r.1 _) (p m).1
  have w (m : ℕ) : poissonMass mu m * F m ≤
      c * (poissonMass mu m * (q^2)^m * v + poissonMass mu m * m * b) + poissonMass mu m*d := by
    exact (mul_le_mul_of_nonneg_left (p m).2 (r.1 m)).trans_eq (by ring)
  have k := Summable.of_nonneg_of_le j w u.summable
  refine ⟨tsum_nonneg j, (k.tsum_le_tsum w u.summable).trans (u.tsum_eq.trans_le ?_)⟩
  rw [one_mul]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hc
  let A := Real.exp (mu * (q^2-1))
  have ae : A ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hm
    (sub_nonpos.mpr hq))
  have diff : A - Real.exp (mu*(q-1))^2 ≤ mu*(1-q)^2 := by
    have id : Real.exp (mu*(q-1))^2 = A * Real.exp (-(mu*(1-q)^2)) := by
      unfold A
      rw [sq (Real.exp _),← Real.exp_add,← Real.exp_add]; congr 1; ring
    rw [id]
    have g := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (mu*(1-q)^2))
      (by unfold A; positivity : 0 ≤ A)
    linarith only [g,mul_le_mul_of_nonneg_right ae (mul_nonneg hm (sq_nonneg (1-q)))]
  unfold A at diff
  linarith only [mul_le_mul_of_nonneg_right diff hv,mul_le_mul_of_nonneg_left hb hm]

theorem cost_mean (hn : 0 < n) (h : ∀ i, 0 ≤ eta i) :
    (n : ℝ) * exposure eta * stepCost n eta = 4 * squaredLengths eta / n := by
  by_cases p : exposure eta = 0
  · have z : ∀ j, eta j = 0 := fun j =>
      (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => h i)).mp p j (mem_univ j)
    simp [p,squaredLengths,z]
  unfold stepCost squaredLengths
  rw [Fintype.sum_prod_type,sum_comm,mul_sum,mul_sum,sum_div]
  apply sum_congr rfl
  intro i _
  simp only [eventProbability,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem edge_bound (hn : 0 < n) (hl : 2*L ≤ n) (h : ∀ i, 0 ≤ eta i)
    (v : isOrder X) (a : Moves n L k f) (hc : 0 ≤ c)
    (u : ∀ Z, isOrder Z → 0 ≤ g Z ∧ g Z ≤ c * sqObs f Z + d) :
    0 ≤ edgeAvg eta g X ∧
    edgeAvg eta g X ≤ c * (expectedMoment (angle n k) eta ^ 2 * sqObs f X +
      8 * squaredLengths eta/n) + d := by
  have p : 0 ≤ exposure eta := sum_nonneg fun i _ => h i
  have t := mixed_bound (show 0 ≤ (n : ℝ)*exposure eta by positivity) (rate_sq n k hl h)
    (by unfold sqObs; positivity : 0 ≤ sqObs f X) hc (second_step hn h a v).2
    (fun m => count_bound hn hl h v m a hc u)
  rw [rate_exponent hn h, mul_assoc 2, cost_mean hn h] at t
  exact ⟨t.1,t.2.trans_eq (by unfold expectedMoment; ring)⟩

end InversionMoments
