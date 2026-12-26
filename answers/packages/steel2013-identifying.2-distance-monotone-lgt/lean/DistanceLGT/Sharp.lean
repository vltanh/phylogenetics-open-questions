import DistanceLGT.Flow

open Filter Set
open scoped Topology

namespace DistanceLGT

theorem poisson_power_hasSum (m q : ℝ) :
    HasSum (fun n => poisson m n * q^n) (Real.exp (m*(q-1))) := by
  have h : HasSum (fun n : ℕ => (m*q)^n/(n.factorial : ℝ)) (Real.exp (m*q)) := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (m*q))
  have h' := HasSum.mul_left (Real.exp (-m)) h
  have he : Real.exp (-m)*Real.exp (m*q) = Real.exp (m*(q-1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  convert h' using 1
  · funext n
    simp [poisson,mul_pow]
    ring
  · exact he.symm

theorem equal_fork_iterates (c R d : ℝ) (hR : R ≠ 0) (hc : 2*c+7 ≠ 0) (n : ℕ) :
    let A := 4*(c-1)/(2*c+7)
    let p := 1-(2*c+7)/R
    let q := 1-(2*c+5)/R
    (forkStep (c/R) (c/R) (1/R))^[n] (forkTerminal d) =
      ![(A+p^n*(1+d-A)+q^n*(1-d))/2,
        (A+p^n*(1+d-A)-q^n*(1-d))/2] := by
  dsimp
  induction n with
  | zero =>
    ext i
    fin_cases i <;> simp [forkTerminal] <;> ring
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    ext i
    fin_cases i <;> simp [forkStep,pow_succ]
    all_goals field_simp [hR,hc] <;> ring

theorem equal_fork_closed_form {c R t d : ℝ} (hc : 1 ≤ c) (hR : 0 < R)
    (ht : 0 ≤ t) :
    poissonFlow (R*t) (forkStep (c/R) (c/R) (1/R)) (forkTerminal d) =
      ![forkEarly c t d,forkLate c t d] := by
  let A := 4*(c-1)/(2*c+7)
  let p := 1-(2*c+7)/R
  let q := 1-(2*c+5)/R
  have hc0 : 2*c+7 ≠ 0 := by linarith
  have h0 := (poisson_weights (mul_nonneg hR.le ht)).2
  have hp := poisson_power_hasSum (R*t) p
  have hq := poisson_power_hasSum (R*t) q
  have ep : (R*t)*(p-1) = -(2*c+7)*t := by dsimp [p]; field_simp [hR.ne']; ring
  have eq : (R*t)*(q-1) = -(2*c+5)*t := by dsimp [q]; field_simp [hR.ne']; ring
  ext i
  fin_cases i
  · have H := (((h0.mul_right A).add (hp.mul_right (1+d-A))).add
      (hq.mul_right (1-d))).div_const 2
    have H' : HasSum
        (fun n => poisson (R*t) n * ((forkStep (c/R) (c/R) (1/R))^[n] (forkTerminal d)) 0)
        (forkEarly c t d) := by
      convert H using 1
      · funext n
        rw [equal_fork_iterates c R d hR.ne' hc0 n]
        dsimp [A,p,q]
        ring
      · simp [forkEarly,A,ep,eq]
        ring
    exact H'.tsum_eq
  · have H := (((h0.mul_right A).add (hp.mul_right (1+d-A))).sub
      (hq.mul_right (1-d))).div_const 2
    have H' : HasSum
        (fun n => poisson (R*t) n * ((forkStep (c/R) (c/R) (1/R))^[n] (forkTerminal d)) 1)
        (forkLate c t d) := by
      convert H using 1
      · funext n
        rw [equal_fork_iterates c R d hR.ne' hc0 n]
        dsimp [A,p,q]
        ring
      · simp [forkLate,A,ep,eq]
        ring
    exact H'.tsum_eq

theorem fork_late_deriv_zero {c d : ℝ} (hc : 1 ≤ c) :
    HasDerivAt (fun t => forkLate c t d) (2*c-3-(2*c+6)*d) 0 := by
  have hA := (((hasDerivAt_id (0 : ℝ)).const_mul (-(2*c+7))).exp).const_mul
    (1+d-4*(c-1)/(2*c+7))
  have hB := (((hasDerivAt_id (0 : ℝ)).const_mul (-(2*c+5))).exp).const_mul (1-d)
  have H := (((hasDerivAt_const (0 : ℝ) (4*(c-1)/(2*c+7))).add hA).sub hB).div_const 2
  convert H using 1
  · funext t
    simp [forkLate]
  · simp
    have hc0 : 2*c+7 ≠ 0 := by linarith
    field_simp [hc0]
    ring

theorem fork_late_zero (c d : ℝ) : forkLate c 0 d = d := by
  simp [forkLate]

theorem fork_threshold_factorization (c t d : ℝ) :
    2*forkLate c t d =
      (Real.exp (-(2*c+7)*t)+Real.exp (-(2*c+5)*t))*(d-forkThreshold c t) := by
  have hden : Real.exp (-(2*c+7)*t)+Real.exp (-(2*c+5)*t) ≠ 0 :=
    ne_of_gt (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have algebra (A E F : ℝ) (H : E+F ≠ 0) :
      2*((A+(1+d-A)*E-(1-d)*F)/2) =
        (E+F)*(d-(F-A-(1-A)*E)/(E+F)) := by
    field_simp [H]
    ring
  exact algebra _ _ _ hden

theorem fork_threshold_classification (c t d : ℝ) :
    (0 < forkLate c t d ↔ forkThreshold c t < d) ∧
    (forkLate c t d = 0 ↔ forkThreshold c t = d) ∧
    (forkLate c t d < 0 ↔ d < forkThreshold c t) := by
  have hden : 0 < Real.exp (-(2*c+7)*t)+Real.exp (-(2*c+5)*t) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hf := fork_threshold_factorization c t d
  constructor
  · constructor <;> intro H
    · by_contra hn
      have := mul_nonpos_of_nonneg_of_nonpos hden.le (sub_nonpos.mpr (le_of_not_gt hn))
      nlinarith
    · have := mul_pos hden (sub_pos.mpr H)
      nlinarith
  constructor
  · constructor <;> intro H
    · have : d-forkThreshold c t = 0 := by
        apply (mul_eq_zero.mp (by nlinarith [hf] :
          (Real.exp (-(2*c+7)*t)+Real.exp (-(2*c+5)*t))*(d-forkThreshold c t)=0)).resolve_left
        exact hden.ne'
      linarith
    · rw [H] at hf
      nlinarith
  · constructor <;> intro H
    · by_contra hn
      have := mul_nonneg hden.le (sub_nonneg.mpr (le_of_not_gt hn))
      nlinarith
    · have := mul_neg_of_pos_of_neg hden (sub_neg.mpr H)
      nlinarith

theorem fork_late_continuous_delta (c t : ℝ) : Continuous (fun d => forkLate c t d) := by
  unfold forkLate
  fun_prop

/- The open local counterexample is proved from the exact closed form, not a numerical sample. -/
theorem fork_ratio_sharp {c : ℝ} (hc : 1 ≤ c) (hc15 : c < 3/2) :
    ∃ t d : ℝ, 0 < t ∧ 0 < d ∧ d < 1 ∧ forkLate c t d < 0 := by
  have hd := fork_late_deriv_zero (d := 0) hc
  have hn : 2*c-3-(2*c+6)*0 < 0 := by linarith
  have hs := hd.tendsto_slope_zero_right
  have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹*(forkLate c (0+t) 0-forkLate c 0 0) < 0 :=
    hs.eventually (eventually_lt_nhds hn)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hneg⟩ := (hpos.and hevent).exists
  have hV : forkLate c t 0 < 0 := by
    have hneg' : t⁻¹ * forkLate c t 0 < 0 := by simpa [fork_late_zero] using hneg
    by_contra hn
    have hnon : 0 ≤ forkLate c t 0 := le_of_not_gt hn
    have := mul_nonneg (inv_pos.mpr ht).le hnon
    linarith
  have hcδ := (fork_late_continuous_delta c t).continuousAt (x := 0)
  have hδneg : ∀ᶠ d in 𝓝 (0 : ℝ), forkLate c t d < 0 :=
    hcδ.eventually (eventually_lt_nhds hV)
  have hδsmall : ∀ᶠ d in 𝓝 (0 : ℝ), d < 1 := eventually_lt_nhds (by norm_num)
  have hδright : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d ∧ d < 1 ∧ forkLate c t d < 0 :=
    (show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from self_mem_nhdsWithin).and
      ((hδsmall.and hδneg).filter_mono nhdsWithin_le_nhds)
  obtain ⟨d,hd0,hd1,hdneg⟩ := hδright.exists
  exact ⟨t,d,ht,hd0,hd1,hdneg⟩

theorem gap_realizable {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ∃ t : ℝ, 0 < t ∧ Real.exp (-6*t) = d := by
  refine ⟨-Real.log d/6, ?_, ?_⟩
  · have : Real.log d < 0 := Real.log_neg hd hd1
    linarith
  · have he : -6*(-Real.log d/6) = Real.log d := by ring
    rw [he,Real.exp_log hd]

theorem exponential_rate_ratio (lambda beta near far t : ℝ) :
    lambda * Real.exp (-beta*(2*(near-t))) =
      Real.exp (2*beta*(far-near)) * (lambda * Real.exp (-beta*(2*(far-t)))) := by
  have he : Real.exp (-beta*(2*(near-t))) =
      Real.exp (2*beta*(far-near))*Real.exp (-beta*(2*(far-t))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

theorem exponential_bias {lambda beta near far t : ℝ} (hl : 0 ≤ lambda)
    (hb : Real.log (3/2) ≤ 2*beta*(far-near)) :
    3*(lambda*Real.exp (-beta*(2*(far-t)))) ≤
      2*(lambda*Real.exp (-beta*(2*(near-t)))) := by
  have he : (3/2 : ℝ) ≤ Real.exp (2*beta*(far-near)) := by
    have hi := Real.exp_le_exp.mpr hb
    have hlog : Real.exp (Real.log (3/2 : ℝ)) = (3/2 : ℝ) :=
      Real.exp_log (by norm_num)
    rw [hlog] at hi
    exact hi
  rw [exponential_rate_ratio lambda beta near far t]
  have hz : 0 ≤ lambda*Real.exp (-beta*(2*(far-t))) := mul_nonneg hl (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_right he hz]

theorem exponential_rate_order {lambda beta t1 t2 t3 t : ℝ}
    (hl : 0 ≤ lambda) (hb : 0 ≤ beta) (h12 : t1 ≤ t2) (h23 : t2 ≤ t3) :
    let x := lambda*Real.exp (-beta*(2*(t1-t)))
    let y := lambda*Real.exp (-beta*(2*(t2-t)))
    let z := lambda*Real.exp (-beta*(2*(t3-t)))
    0 ≤ z ∧ z ≤ y ∧ y ≤ x := by
  dsimp
  refine ⟨mul_nonneg hl (Real.exp_pos _).le, ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ hl
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hb (sub_nonneg.mpr h23)]
  · apply mul_le_mul_of_nonneg_left _ hl
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hb (sub_nonneg.mpr h12)]

end DistanceLGT
