module

public import DiscoSmallDuplication.Common

public section
namespace DiscoSmallDuplication

theorem small_coefficient_lower (d k : ℝ) (reverse : Bool)
    (positive : 0 < d) (small : d ≤ 1/10^9) (hk : 1/5400 ≤ k) :
    d^2/691200 < commonGap d k reverse := by
  have l := common_lower d (64*k) reverse positive (by linarith) (by linarith)
  have eq : commonGap d (64*k) reverse = 64 * commonGap d k reverse := by
    simp only [commonGap]
    ring
  linarith

theorem deterministic_loss_gap (d k pI resolved pure withLoss : ℝ) (reverse : Bool)
    (positive : 0 < d) (small : d ≤ 1/10^9) (hk : 1/5400 ≤ k)
    (mass : pI = Real.exp (-2*d*d^3))
    (conditional : commonGap d k reverse - 120*d^3 - 121*d^3 ≤ resolved)
    (birth : pI * resolved - 22*d^4 ≤ pure)
    (loss : pure - 8192*d^4 ≤ withLoss) :
    d^2 / 2000000 < withLoss := by
  have h3 : d^3 ≤ d^2 / 10^9 := by
    calc
      d^3 = d^2 * d := by ring
      _ ≤ d^2 * (1/10^9) := mul_le_mul_of_nonneg_left small (sq_nonneg d)
      _ = _ := by ring
  have h4 : d^4 ≤ d^2 / 10^18 := by
    calc
      d^4 = d^3 * d := by ring
      _ ≤ (d^2 / 10^9) * (1/10^9) :=
        mul_le_mul h3 small positive.le (by positivity)
      _ = _ := by ring
  have hcond : (1/691200 - 241/10^9) * d^2 < resolved := by
    linarith only [small_coefficient_lower d k reverse positive small hk, conditional, h3]
  have hpos : 0 ≤ resolved := by
    have hp : 0 ≤ (1/691200 - 241/10^9 : ℝ) * d^2 :=
      mul_nonneg (by norm_num) (sq_nonneg d)
    exact hp.trans hcond.le
  have hmass : 1/2 ≤ pI := by
    rw [mass]
    have he := Real.add_one_le_exp (-2*d*d^3)
    linarith only [he, h4, show d^2 ≤ 1 from
      calc
        d^2 ≤ (1/10^9 : ℝ)^2 := pow_le_pow_left₀ positive.le small 2
        _ ≤ 1 := by norm_num]
  have hweighted := mul_le_mul_of_nonneg_right hmass hpos
  have margin : (0 : ℝ) < (1/2)*(1/691200 - 241/10^9) - 8214/10^18 - 1/2000000 := by
    norm_num
  have hmargin := mul_pos margin (sq_pos_of_pos positive)
  linarith only [hweighted, hcond, h4, birth, loss, hmargin]

end DiscoSmallDuplication
