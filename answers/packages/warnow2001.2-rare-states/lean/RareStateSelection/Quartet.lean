module
public import RareStateSelection.Local
public noncomputable section

namespace RareStateSelection

private theorem event_nonnegative {Ω : Type} [Fintype Ω] (P : Ω → ℝ)
    (hP : probabilityVector P) (E : Finset Ω) :
    0 ≤ eventMass P E := Finset.sum_nonneg fun i _ => hP.1 i

private theorem event_le {Ω : Type} [Fintype Ω] (P : Ω → ℝ)
    (hP : probabilityVector P) {E F : Finset Ω} (h : E ⊆ F) :
    eventMass P E ≤ eventMass P F :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => hP.1 i

/-- A gap between the true quartet products persists under a Hellinger
perturbation controlled by the observed event masses and covariances. -/
theorem quartet_hellinger_gap {Ω : Type} [Fintype Ω] [DecidableEq Ω] (P Q : Ω → ℝ)
    (hP : probabilityVector P) (hQ : probabilityVector Q)
    (event : Fin 4 → Finset Ω) (s t a eta hi : ℝ)
    (positive : 0 < s) (massBound : ∀ i, eventMass P (event i) ≤ t)
    (targetMass : s ≤ t) (signal : 0 < a) (signalUpper : a ≤ 1)
    (eta_pos : 0 < eta) (eta_lt : eta < 1)
    (retainsGap : hi * (1 + eta) ^ 2 < (1 - eta) ^ 2)
    (positiveCov : ∀ i j, i ≠ j → a * s / 4 ≤ covariance P event i j)
    (trueLeft : covariance P event 0 2 * covariance P event 1 3 ≤
      hi * (covariance P event 0 1 * covariance P event 2 3))
    (trueRight : covariance P event 0 3 * covariance P event 1 2 ≤
      hi * (covariance P event 0 1 * covariance P event 2 3))
    (disagrees : covariance Q event 0 1 * covariance Q event 2 3 ≤
        covariance Q event 0 2 * covariance Q event 1 3 ∨
      covariance Q event 0 1 * covariance Q event 2 3 ≤
        covariance Q event 0 3 * covariance Q event 1 2) :
    (eta * a * s) ^ 2 / (4096 * t) ≤ squaredHellinger P Q := by
  by_contra! ht
  let b := eta * a * s
  have hb : 0 < b := mul_pos (mul_pos eta_pos signal) positive
  have htpos : 0 < t := positive.trans_le targetMass
  have hle : b ≤ t := calc
    _ ≤ (1:ℝ) * 1 * s := mul_le_mul_of_nonneg_right
      (mul_le_mul eta_lt.le signalUpper signal.le (by norm_num)) positive.le
    _ = s := by ring
    _ ≤ t := targetMass
  let H := squaredHellinger P Q
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hscale : H * t ≤ (b / 64) ^ 2 := by
    have := (lt_div_iff₀ (mul_pos (by norm_num) htpos)).1 ht
    change H * (4096 * t) < b ^ 2 at this
    nlinarith
  have hsmall : H ≤ b / 4096 := by
    have hbt : b*b ≤ b*t := mul_le_mul_of_nonneg_left hle hb.le
    apply (le_of_mul_le_mul_right ?_ htpos)
    nlinarith
  have hdiff (E : Finset Ω) (hm : eventMass P E ≤ t) :
      |eventMass Q E - eventMass P E| ≤ 2 * (b / 64) + b / 4096 := by
    rw [abs_sub_comm]
    have hsqrt : Real.sqrt (H * eventMass P E) ≤ b / 64 := by
      rw [← Real.sqrt_sq (show 0 ≤ b / 64 by positivity)]
      exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hm hH).trans hscale)
    exact (hellinger_event_bound P Q hP hQ E).trans (by linarith)
  have hunit (D : Ω → ℝ) (hD : probabilityVector D) (E : Finset Ω) :
      eventMass D E ≤ 1 := by
    have hh := event_le D hD (Finset.subset_univ E)
    simpa only [eventMass, hD.2] using hh
  have hcov (i j : Fin 4) :
      |covariance Q event i j - covariance P event i j| ≤
        3 * (2 * (b / 64) + b / 4096) := by
    let pi := eventMass P (event i)
    let pj := eventMass P (event j)
    let qi := eventMass Q (event i)
    let qj := eventMass Q (event j)
    let Δ := eventMass Q (event i ∩ event j) - eventMass P (event i ∩ event j)
    have hpj := event_nonnegative P hP (event j)
    have hqi := event_nonnegative Q hQ (event i)
    have hprod : |qi * qj - pi * pj| ≤
        (2 * (b / 64) + b / 4096) + (2 * (b / 64) + b / 4096) := calc
      _ = |(qi - pi) * pj + qi * (qj - pj)| := by congr 1; ring
      _ ≤ |(qi - pi) * pj| + |qi * (qj - pj)| := abs_add_le _ _
      _ = |qi - pi| * pj + qi * |qj - pj| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hpj, abs_of_nonneg hqi]
      _ ≤ _ := add_le_add
        ((mul_le_mul_of_nonneg_right (hdiff _ (massBound i)) hpj).trans
          (mul_le_of_le_one_right (by positivity) (hunit P hP _)))
        ((mul_le_mul_of_nonneg_left (hdiff _ (massBound j)) hqi).trans
          (mul_le_of_le_one_left (by positivity) (hunit Q hQ _)))
    calc
      _ = |Δ - (qi*qj - pi*pj)| := by unfold covariance; congr 1; dsimp [Δ, qi, qj, pi, pj]; ring
      _ ≤ |Δ| + |qi*qj - pi*pj| := by
        rw [abs_sub_comm (qi*qj) (pi*pj)]
        simpa using abs_sub_le Δ 0 (qi*qj - pi*pj)
      _ ≤ _ := by
        have hevent := hdiff (event i ∩ event j)
          ((event_le P hP Finset.inter_subset_left).trans (massBound i))
        change |Δ| ≤ _ at hevent
        linarith
  have rel (i j : Fin 4) (ne : i ≠ j) :
      (1 - eta) * covariance P event i j ≤ covariance Q event i j ∧
      covariance Q event i j ≤ (1 + eta) * covariance P event i j := by
    have hmain := mul_le_mul_of_nonneg_left (positiveCov i j ne) eta_pos.le
    have hlocal : |covariance Q event i j - covariance P event i j| ≤
        eta * covariance P event i j := (hcov i j).trans (by dsimp [b] at *; nlinarith)
    constructor
    · linarith [neg_abs_le (covariance Q event i j - covariance P event i j)]
    · linarith [le_abs_self (covariance Q event i j - covariance P event i j)]
  have posP (i j : Fin 4) (ne : i ≠ j) : 0 < covariance P event i j :=
    (show 0 < a * s / 4 by positivity).trans_le (positiveCov i j ne)
  have posQ (i j : Fin 4) (ne : i ≠ j) : 0 < covariance Q event i j :=
    (mul_pos (sub_pos.mpr eta_lt) (posP i j ne)).trans_le (rel i j ne).1
  have same :
      (1 - eta) ^ 2 * (covariance P event 0 1 * covariance P event 2 3) ≤
        covariance Q event 0 1 * covariance Q event 2 3 := by
    calc
      _ = ((1-eta) * covariance P event 0 1) * ((1-eta) * covariance P event 2 3) := by ring
      _ ≤ _ := mul_le_mul (rel 0 1 (by decide)).1 (rel 2 3 (by decide)).1
        (mul_nonneg (by linarith) (posP 2 3 (by decide)).le) (posQ 0 1 (by decide)).le
  have cross (i j k l : Fin 4) (ne₁ : i ≠ j) (ne₂ : k ≠ l)
      (hc : covariance P event i j * covariance P event k l ≤
        hi * (covariance P event 0 1 * covariance P event 2 3)) :
      covariance Q event i j * covariance Q event k l <
        covariance Q event 0 1 * covariance Q event 2 3 := calc
    _ ≤ ((1+eta)*covariance P event i j)*((1+eta)*covariance P event k l) :=
      mul_le_mul (rel i j ne₁).2 (rel k l ne₂).2 (posQ k l ne₂).le
        (mul_nonneg (by linarith) (posP i j ne₁).le)
    _ = (1+eta)^2*(covariance P event i j * covariance P event k l) := by ring
    _ ≤ (1+eta)^2*(hi * (covariance P event 0 1 * covariance P event 2 3)) :=
      mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = (hi*(1+eta)^2) * (covariance P event 0 1 * covariance P event 2 3) := by ring
    _ < (1-eta)^2 * (covariance P event 0 1 * covariance P event 2 3) :=
      mul_lt_mul_of_pos_right retainsGap (mul_pos (posP 0 1 (by decide)) (posP 2 3 (by decide)))
    _ ≤ _ := same
  exact disagrees.elim
    (fun hd => (not_le_of_gt (cross 0 2 1 3 (by decide) (by decide) trueLeft)) hd)
    (fun hd => (not_le_of_gt (cross 0 3 1 2 (by decide) (by decide) trueRight)) hd)

end RareStateSelection
