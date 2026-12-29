module

public import WickedForests.Bounds

set_option autoImplicit false

@[expose] public noncomputable section
namespace WickedForests
open Real

/-- For gains P and Q, the extrema x/u and z/v bound P/(-Q)
and Q/(-P), respectively. The multiplier x/u gives a valid obstruction
even when the product test is an equality. -/
theorem Proofs.pair_multiplier (P Q x u z v : ℤ)
    (hx : 0 < x) (hu : 0 < u) (hv : 0 < v) (prod : x*z ≤ u*v)
    (first : 0 < P → u*P ≤ x*(-Q)) (other : 0 < Q → v*Q ≤ z*(-P)) :
    u*P + x*Q ≤ 0 := by
  by_cases hp : 0 < P
  · linarith [first hp]
  have p := le_of_not_gt hp
  by_cases hq : 0 < Q
  · have e := mul_le_mul_of_nonneg_left (other hq) hx.le
    have d := mul_le_mul_of_nonneg_right prod (neg_nonneg.mpr p)
    apply le_of_mul_le_mul_left _ hv
    linarith
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu.le p)
    (mul_nonpos_of_nonneg_of_nonpos hx.le (le_of_not_gt hq))

/-- Invert the union bound on the simultaneous pair and order comparisons. -/
theorem Proofs.comparison_budget (a m δ d : ℝ) (ha : 0 < a) (hd : 0 < d) (hδ : 0 < δ)
    (size : 2 * log (a/δ) / d^2 ≤ m) :
    a * exp (-m*d^2/2) ≤ δ := by
  have eq : log (a/δ) = -log (δ/a) := by
    rw [log_div ha.ne' hδ.ne',log_div hδ.ne' ha.ne']
    ring
  rw [mul_comm,← le_div_iff₀ ha,← log_le_log_iff (exp_pos _) (by positivity),log_exp]
  linarith [(div_le_iff₀ (sq_pos_of_pos hd)).mp size]

private theorem coordinate_kl (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p*log (p/q) ≤ p*(p/q-1) :=
  mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hq)) hp.le

private theorem bernoulli_kl (p q : ℝ) (hp : 1/10 ≤ p) (hp' : p ≤ 9/10)
    (hq : 1/10 ≤ q) (hq' : q ≤ 9/10) :
    p*log (p/q) + (1-p)*log ((1-p)/(1-q)) ≤ 12*(p-q)^2 := by
  have q0 : 0 < q := by linarith
  have q1 : 0 < 1-q := by linarith
  calc
    _ ≤ p*(p/q-1) + (1-p)*((1-p)/(1-q)-1) :=
      add_le_add (coordinate_kl _ _ (by linarith) q0) (coordinate_kl _ _ (by linarith) q1)
    _ = (p-q)^2/(q*(1-q)) := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (mul_pos q0 q1)]
      have h : 1 ≤ 12*(q*(1-q)) := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq')]
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (p-q))]

/-- Swapping adjacent Bernoulli coordinates costs at most a constant
times the squared spacing on an interior interval. -/
theorem Proofs.swap_information (p q : ℝ) (hp : 1/10 ≤ p) (hp' : p ≤ 9/10)
    (hq : 1/10 ≤ q) (hq' : q ≤ 9/10) :
    p*log (p/q) + (1-p)*log ((1-p)/(1-q)) +
    (q*log (q/p) + (1-q)*log ((1-q)/(1-p))) ≤ 24*(q-p)^2 := by
  linarith [bernoulli_kl p q hp hp' hq hq',bernoulli_kl q p hq hq' hp hp']

/-- A Fano bound at the boundary transfers to a strict error lower
bound under a coupling with mismatch probability at most 1/8. -/
theorem Proofs.fano_transfer (N m d error : ℝ) (many : 4*log 2 ≤ log N)
    (small : m*(24*d^2) ≤ log N / 4)
    (bound : 1-(m*(24*d^2)+log 2)/log N ≤ error+1/8) :
    1/4 < error := by
  have pos : 0 < log N := by linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
  have ok : (m*(24*d^2)+log 2)/log N ≤ 1/2 := by
    rw [div_le_iff₀ pos]
    linarith
  linarith

/-- Invert the two-point relative entropy bound at small error. -/
theorem Proofs.confidence_floor (δ m d : ℝ) (pos : 0 < δ) (small : δ ≤ 1/8)
    (bound : (1-4*δ)*log ((1-2*δ)/(2*δ)) ≤ m*(24*d^2)) :
    log (1/δ) / 4 ≤ m*(24*d^2) := by
  have hp : 0 < 1-2*δ := by linarith
  have hq : 0 < 2*δ := by positivity
  have ratio : 1/δ ≤ ((1-2*δ)/(2*δ))^2 := by
    rw [div_pow]
    field_simp
    nlinarith
  have lower := log_le_log (by positivity) ratio
  rw [log_pow] at lower
  have positive : 0 ≤ log ((1-2*δ)/(2*δ)) := log_nonneg (by
    rw [le_div_iff₀ hq]
    linarith)
  push_cast at lower
  apply le_trans _ bound
  nlinarith

end WickedForests
