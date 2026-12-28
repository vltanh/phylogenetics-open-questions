module

public import AggregateSplits.Residual

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem count_formula (n : ℕ) (hn : 4 ≤ n) :
    2 * diagonalCount n = n * (n-3) ∧
    diagonalCount n = excludedCount n + (n-3) ∧ n-3 ≤ excludedCount n ∧
      diagonalCount n ≤ n^2 := by
  have h : 2 * diagonalCount n = n * (n-3) := by
    apply Nat.two_mul_div_two_of_even
    rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]
    omega
  have hb := Nat.mul_le_mul_right (n-3) hn
  have he := Nat.mul_le_mul_left n (Nat.sub_le n 3)
  unfold excludedCount
  rw [sq]
  omega

theorem residual_failure (family : CompletionFamily E) (hne : family.Nonempty) (μ ν : E → ℝ)
    (hν : ∀ i, 0 ≤ ν i ∧ ν i ≤ μ i) (t r d b v : ℝ)
    (hd : ∀ S ∈ family, (∑ i ∈ S, (ν i)^2) ≤ d)
    (hb : 0 < b)
    (hg : t + (r + 2*Real.sqrt (d*r)) + b ≤
      Fintype.card E/2 + Real.sqrt (2/Real.pi) * ∑ i, ν i)
    (hv : 3 * (Fintype.card E : ℝ) + 4 * (∑ i, (ν i)^2) ≤ v) :
    prob (gaussianScores E) {z | aggregate family (fun i => μ i + z i) ≤ t ∧
      ∀ S ∈ family, (∑ i ∈ S, w (z i)) ≤ r} ≤ v / (v+b^2) := by
  obtain ⟨h, hm, hvar⟩ := score_sum (fun i => linearScore (ν i)) (fun _ => score_Lp _)
  simp only [score_mean, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum] at hm
  have hv' : Var[fun z => ∑ i, linearScore (ν i) (z i); gaussianScores E] ≤ v := by
    rw [hvar]
    refine le_trans (sum_le_sum (fun i _ => score_variance (ν i))) ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    linarith
  refine one_sided h b v hb hv' (Or.inl ?_)
  intro z hz
  rw [hm]
  have ha := residual_bound family hne μ ν z hν r d hz.2 hd
  linarith [hz.1]

theorem general_power {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (hne : family.Nonempty) (s : ℕ) (hu : UniformCard family s)
    (μ ν : E → ℝ) (hν : ∀ i, 0 ≤ ν i ∧ ν i ≤ μ i) (t r d b v : ℝ)
    (hd : ∀ S ∈ family, (∑ i ∈ S, (ν i)^2) ≤ d) (hb : 0 < b)
    (hg : t + (r + 2*Real.sqrt (d*r)) + b ≤
      Fintype.card E/2 + Real.sqrt (2/Real.pi) * ∑ i, ν i)
    (hv : 3 * (Fintype.card E : ℝ) + 4 * (∑ i, (ν i)^2) ≤ v) :
    1 - family.card * (((1 + Real.sqrt 2)/2)^s * Real.exp (-(r/4))) - v/(v+b^2) ≤
      prob (gaussianScores E) {z | t < aggregate family (fun e => μ e + z e)} := by
  let A := {z : E → ℝ | t < aggregate family (fun e => μ e + z e)}
  let B := {z : E → ℝ | ∃ S ∈ family, r < ∑ i ∈ S, w (z i)}
  let C := {z : E → ℝ | aggregate family (fun i => μ i + z i) ≤ t ∧
      ∀ S ∈ family, (∑ i ∈ S, w (z i)) ≤ r}
  have mA : MeasurableSet A :=
    measurableSet_lt measurable_const ((aggregate_measurable hne).comp (by fun_prop))
  have hs : Aᶜ ⊆ B ∪ C := by
    intro z hz
    by_cases h : z ∈ B
    · exact Or.inl h
    exact Or.inr ⟨not_lt.mp hz, fun S hs => le_of_not_gt fun he => h ⟨S, hs, he⟩⟩
  have h := (measureReal_mono (μ := gaussianScores E) hs).trans ((measureReal_union_le _ _).trans
    (add_le_add (retained_tail family s hu r)
      (residual_failure family hne μ ν hν t r d b v hd hb hg hv)))
  rw [probReal_compl_eq_one_sub mA] at h
  change _ ≤ (gaussianScores E).real A
  linarith

theorem polygon_error (N s n : ℕ) (hc : N ≤ 4^n) (hs : s ≤ n) :
    N * (((1 + Real.sqrt 2)/2)^s * Real.exp (-(10*(n:ℝ)/4))) ≤
      Real.exp (-(5/2) * (1 - Real.log 2) * (n : ℝ)) := by
  have hN : (N : ℝ) ≤ 4^n := by exact_mod_cast hc
  have he : (1 + Real.sqrt 2)/2 ≤ Real.sqrt 2 := by
    have : 1 ≤ Real.sqrt 2 := by norm_num
    linarith
  have hp : ((1 + Real.sqrt 2)/2)^s ≤ (Real.sqrt 2)^n :=
    (pow_le_pow_left₀ (by positivity) he s).trans
    (pow_le_pow_right₀ (by norm_num : 1 ≤ Real.sqrt 2) hs)
  refine (mul_le_mul hN (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
    (by positivity) (by positivity)).trans_eq ?_
  have h4 : (4:ℝ) = Real.exp (2 * Real.log 2) := by
    rw [two_mul, Real.exp_add, Real.exp_log (by norm_num)]
    norm_num
  have h2 : Real.sqrt 2 = Real.exp (Real.log 2/2) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by norm_num), sq, ← Real.exp_add, add_halves, Real.exp_log (by norm_num)]
  nth_rw 1 [h4]
  rw [h2, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

omit [Fintype E] [DecidableEq E] in
theorem capped_square_sum (ν : E → ℝ) (hν : ∀ i, 0 ≤ ν i ∧ ν i ≤ 1) (S : Finset E) :
    (∑ i ∈ S, (ν i)^2) ≤ S.card := by
  calc
    _ ≤ ∑ _ ∈ S, (1:ℝ) := sum_le_sum fun i _ => by nlinarith [(hν i).1, (hν i).2]
    _ = _ := by simp

theorem capped_power {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (hne : family.Nonempty) (n : ℕ) (hn : 4 ≤ n)
    (hd : Fintype.card E = diagonalCount n) (hu : UniformCard family (n - 3))
    (hc : family.card ≤ 4^n) (μ ν : E → ℝ) (hμ : ∀ e, ν e ≤ μ e)
    (hν : ∀ i, 0 ≤ ν i ∧ ν i ≤ 1) (α t b : ℝ) (hα : 0 < α)
    (calibrated : prob (positiveSquareLaw (excludedCount n)) (Set.Ioi t) = α)
    (hb : 0 < b)
    (hg : b ≤ Real.sqrt (2/Real.pi) * (∑ i, ν i) + ((n-3:ℕ) : ℝ)/2 -
      (10 + 2*Real.sqrt 10) * n - Real.sqrt (5*excludedCount n*(1-α)/(4*α))) :
    1 - Real.exp (-(5/2)*(1 - Real.log 2)*(n:ℝ)) -
      7 * (Fintype.card E : ℝ) / (7 * Fintype.card E + b^2) ≤
        prob (gaussianScores E) {z | t < aggregate family (fun i => μ i + z i)} := by
  have h : (Fintype.card E : ℝ) = excludedCount n + ((n-3:ℕ) : ℝ) := by
    exact_mod_cast hd.trans (count_formula n hn).2.1
  have hd' (S : Finset E) (hs : S ∈ family) : (∑ i ∈ S, (ν i)^2) ≤ n := by
    refine (capped_square_sum ν hν S).trans ?_
    exact_mod_cast (hu S hs).trans_le (Nat.sub_le n 3)
  refine le_trans (sub_le_sub (sub_le_sub le_rfl (polygon_error _ _ _ hc (Nat.sub_le n 3))) le_rfl) ?_
  refine general_power family hne (n-3) hu μ ν (fun i => ⟨(hν i).1, hμ i⟩) t (10*n) n b
    (7*Fintype.card E) hd' hb ?_ ?_
  · have he : Real.sqrt ((n:ℝ)*(10*n)) = Real.sqrt 10 * n := by
      rw [show (n:ℝ)*(10*n) = 10 * (n:ℝ)^2 by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by positivity)]
    rw [he]
    linarith [quantile_bound _ _ _ hα calibrated]
  · have hs := capped_square_sum ν hν univ
    rw [card_univ] at hs
    linarith

theorem aggregate_power {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (hne : family.Nonempty) (n : ℕ) (hn : 4 ≤ n)
    (hd : Fintype.card E = diagonalCount n) (huniform : UniformCard family (n - 3))
    (hcount : family.card ≤ 4^n) (μ : E → ℝ) (hμ : ∀ e, 0 ≤ μ e ∧ μ e ≤ 1)
    (α t : ℝ) (hα : 0 < α ∧ α < 1 / 2) (_ht : 0 < t)
    (calibrated : prob (positiveSquareLaw (excludedCount n)) (Set.Ioi t) = α)
    (slack : 0 < powerSlack n α μ) :
    1 - Real.exp (-(5 / 2) * (1 - Real.log 2) * (n : ℝ)) -
      32 * (Fintype.card E : ℝ) / (powerSlack n α μ)^2 ≤
      prob (gaussianScores E) {z | t < aggregate family (fun e => μ e + z e)} := by
  have hg : powerSlack n α μ ≤
      Real.sqrt (2/Real.pi) * (∑ i, μ i) + ((n-3:ℕ) : ℝ)/2 -
      (10 + 2*Real.sqrt 10) * n - Real.sqrt (5*excludedCount n*(1-α)/(4*α)) := by
    have hs : Real.sqrt 10 ≤ 6 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hx : Real.sqrt (5*excludedCount n*(1-α)/(4*α)) ≤
        Real.sqrt (5*excludedCount n/(4*α)) := by
      apply Real.sqrt_le_sqrt
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (sub_le_self _ hα.1.le)) (by linarith [hα.1])
    unfold powerSlack
    nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n)]
  refine le_trans ?_ (capped_power family hne n hn hd huniform hcount μ μ (fun _ => le_rfl)
    hμ _ t _ hα.1 calibrated slack hg)
  exact sub_le_sub_left (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by norm_num)
      (by positivity)) (by positivity)
    (le_add_of_nonneg_left (by positivity))) _

end AggregateSplits
