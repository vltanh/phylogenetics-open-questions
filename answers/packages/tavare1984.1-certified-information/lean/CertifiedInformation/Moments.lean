import CertifiedInformation.Recurrence

noncomputable section
namespace CertifiedInformation
open Finset

/-- The three finite generating-function budgets are exact fixed points of
the first-event recurrences. No infinite-series evaluation is assumed. -/
theorem budget_fixedpoint {θ z : ℝ} (h : admissible θ z) (d : ℕ) :
    G θ z (d+1) = (coalescence θ (d+1)).1 * G θ z d +
      (mutation θ (d+1)).1 * z * G θ z (d+1) ∧
    U θ z (d+1) = (coalescence θ (d+1)).1 * U θ z d +
      (mutation θ (d+1)).1 * z * (U θ z (d+1) + G θ z (d+1)) ∧
    H θ z (d+1) = (coalescence θ (d+1)).1 * H θ z d +
      (mutation θ (d+1)).1 * z *
        (H θ z (d+1) + 2*U θ z (d+1) + G θ z (d+1)) := by
  have hθ := h.1
  have hD := ne_of_gt (den_pos h d)
  have hT : θ+(d+1) ≠ 0 := ne_of_gt (by positivity : 0 < θ+(d+1))
  constructor
  · simp only [G, prod_range_succ, mutation, coalescence]
    dsimp [den] at *
    push_cast at *
    field_simp
    ring
  constructor
  · simp only [U, G, L, prod_range_succ, sum_range_succ, mutation, coalescence]
    dsimp [den] at *
    push_cast at *
    field_simp
    ring
  · simp only [H, U, G, L, V, prod_range_succ, sum_range_succ, mutation, coalescence]
    dsimp [den] at *
    push_cast at *
    field_simp
    ring

theorem prefMoment_terminal (θ z : ℝ) (f M : ℕ) :
    prefMoment θ z f 0 M 0 = 1 ∧ prefMoment θ z f 0 M 1 = 0 ∧
      prefMoment θ z f 0 M 2 = 0 := by
  simp [prefMoment, siteF, jone, jzero, apply_ite Prod.fst, mul_ite]

theorem prefMoment_nofuel (θ z : ℝ) (d M p : ℕ) :
    prefMoment θ z 0 (d+1) M p = 0 := by
  simp [prefMoment, siteF, jzero]

theorem prefMoment_at_zero (θ z : ℝ) (f d : ℕ) :
    prefMoment θ z (f+1) (d+1) 0 0 =
      (coalescence θ (d+1)).1 * prefMoment θ z f d 0 0 ∧
    prefMoment θ z (f+1) (d+1) 0 1 = 0 ∧
    prefMoment θ z (f+1) (d+1) 0 2 = 0 := by
  simp [prefMoment, siteF, jadd, jmul, jzero]

theorem prefMoment_step (θ z : ℝ) (f d M : ℕ) :
    prefMoment θ z (f+1) (d+1) (M+1) 0 =
      (coalescence θ (d+1)).1 * prefMoment θ z f d (M+1) 0 +
      (mutation θ (d+1)).1*z * prefMoment θ z f (d+1) M 0 ∧
    prefMoment θ z (f+1) (d+1) (M+1) 1 =
      (coalescence θ (d+1)).1 * prefMoment θ z f d (M+1) 1 +
      (mutation θ (d+1)).1*z *
        (prefMoment θ z f (d+1) M 1 + prefMoment θ z f (d+1) M 0) ∧
    prefMoment θ z (f+1) (d+1) (M+1) 2 =
      (coalescence θ (d+1)).1 * prefMoment θ z f d (M+1) 2 +
      (mutation θ (d+1)).1*z *
        (prefMoment θ z f (d+1) M 2 + 2*prefMoment θ z f (d+1) M 1 +
          prefMoment θ z f (d+1) M 0) := by
  have step (p : ℕ) :
      prefMoment θ z (f+1) (d+1) (M+1) p =
        (coalescence θ (d+1)).1 * prefMoment θ z f d (M+1) p +
          (mutation θ (d+1)).1*z *
            ∑ s ∈ range (M+1), ((s : ℝ)+1)^p * z^s * (siteF θ f (d+1) s).1 := by
    unfold prefMoment
    rw [sum_range_succ' _ (M+1), sum_range_succ' _ (M+1)]
    rw [mul_add, add_right_comm (_ * _) (_ * _) (_ * _)]
    apply congrArg₂ (· + ·)
    · rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro s hs
      simp only [siteF, jadd, jmul, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    · simp only [siteF, jadd, jmul, jzero]
      ring
  constructor
  · simpa only [prefMoment, pow_zero] using step 0
  constructor
  · rw [step]
    unfold prefMoment
    rw [← sum_add_distrib]
    congr 2
    apply sum_congr rfl
    intro s hs
    ring
  · rw [step]
    unfold prefMoment
    rw [mul_sum _ _ 2, ← sum_add_distrib, ← sum_add_distrib]
    congr 2
    apply sum_congr rfl
    intro s hs
    ring

/-- Exact geometric-product moment majorants for every finite event budget. -/
theorem finite_moment_bounds {θ z : ℝ} (h : admissible θ z) (f d M : ℕ) :
    prefMoment θ z f d M 0 ≤ G θ z d ∧
    prefMoment θ z f d M 1 ≤ U θ z d ∧
    prefMoment θ z f d M 2 ≤ H θ z d := by
  induction f generalizing d M with
  | zero =>
      cases d with
      | zero =>
          rcases prefMoment_terminal θ z 0 M with ⟨h0,h1,h2⟩
          rw [h0,h1,h2]
          simp [G,U,H,L,V]
      | succ d =>
          simp only [prefMoment_nofuel]
          exact ⟨(budget_nonneg h _).1, (budget_nonneg h _).2.2.2.1,
            (budget_nonneg h _).2.2.2.2⟩
  | succ f ih =>
      cases d with
      | zero =>
          rcases prefMoment_terminal θ z (f+1) M with ⟨h0,h1,h2⟩
          rw [h0,h1,h2]
          simp [G,U,H,L,V]
      | succ d =>
          have hθ := h.1
          have hz : 0 < z := by linarith [h.2.1]
          have hb : 0 ≤ (coalescence θ (d+1)).1 := by
            dsimp [coalescence]; positivity
          have ha : 0 ≤ (mutation θ (d+1)).1*z := by
            dsimp [mutation]; positivity
          have hg := (budget_nonneg h (d+1)).1
          have hu := (budget_nonneg h (d+1)).2.2.2.1
          have hh := (budget_nonneg h (d+1)).2.2.2.2
          rcases budget_fixedpoint h d with ⟨eq0, eq1, eq2⟩
          cases M with
          | zero =>
              rcases prefMoment_at_zero θ z f d with ⟨h0,h1,h2⟩
              rw [h0,h1,h2]
              refine ⟨?_,hu,hh⟩
              have hi := mul_le_mul_of_nonneg_left (ih d 0).1 hb
              have hpos := mul_nonneg ha hg
              nlinarith
          | succ M =>
              rcases prefMoment_step θ z f d M with ⟨h0,h1,h2⟩
              rcases ih d (M+1) with ⟨i0,i1,i2⟩
              rcases ih (d+1) M with ⟨j0,j1,j2⟩
              rw [h0,h1,h2]
              refine ⟨?_,?_,?_⟩
              · nlinarith [mul_le_mul_of_nonneg_left i0 hb,
                  mul_le_mul_of_nonneg_left j0 ha]
              · have hj : prefMoment θ z f (d+1) M 1 + prefMoment θ z f (d+1) M 0 ≤
                    U θ z (d+1)+G θ z (d+1) := by linarith
                nlinarith [mul_le_mul_of_nonneg_left i1 hb,
                  mul_le_mul_of_nonneg_left hj ha]
              · have hj : prefMoment θ z f (d+1) M 2 + 2*prefMoment θ z f (d+1) M 1 +
                    prefMoment θ z f (d+1) M 0 ≤
                    H θ z (d+1)+2*U θ z (d+1)+G θ z (d+1) := by linarith
                nlinarith [mul_le_mul_of_nonneg_left i2 hb,
                  mul_le_mul_of_nonneg_left hj ha]

theorem moment_eq_fuel (θ z : ℝ) (d M p : ℕ) :
    moment θ z d M p = prefMoment θ z (d+M) d M p := by
  apply sum_congr rfl
  intro s hs
  have hsM : s ≤ M := by simp only [mem_range] at hs; omega
  rw [show sites θ d s = siteF θ (d+M) d s from
    siteF_stable θ (d+s) (d+M) d s (by omega) (by omega)]

theorem moment_bounds {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    moment θ z d M 0 ≤ G θ z d ∧
    moment θ z d M 1 ≤ U θ z d ∧
    moment θ z d M 2 ≤ H θ z d := by
  simpa only [moment_eq_fuel] using finite_moment_bounds h (d+M) d M

theorem envelope_nonneg {θ : ℝ} (hθ : 0 < θ) (d s : ℕ) :
    0 ≤ envelope θ d s := by
  unfold envelope
  apply mul_nonneg (sites_bracket hθ d s).1
  positivity

theorem weighted_envelope_bound {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    (∑ s ∈ range (M+1), z^s * envelope θ d s) ≤ tailConstant θ z d := by
  have he : (∑ s ∈ range (M+1), z^s * envelope θ d s) =
      (C θ d)^2 * moment θ z d M 0 + moment θ z d M 2 / θ^2 := by
    simp only [moment, envelope, pow_zero, one_mul, sum_div, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    ring
  rw [he]
  have hm := moment_bounds h d M
  have h0 := mul_le_mul_of_nonneg_left hm.1 (sq_nonneg (C θ d))
  have h2 := div_le_div_of_nonneg_right hm.2.2 (sq_nonneg θ)
  dsimp [tailConstant, H] at h2 ⊢
  exact (add_le_add h0 h2).trans_eq (by ring)

theorem tail_envelope_bound {θ z : ℝ} (h : admissible θ z) (d M N : ℕ) :
    (∑ s ∈ (range (N+1)).filter (fun s => M < s), envelope θ d s) ≤
      errorBound θ z d M := by
  have hz : 0 < z := by linarith [h.2.1]
  have hp : 0 < z^(M+1) := pow_pos hz _
  have hterm : ∀ s ∈ (range (N+1)).filter (fun s => M < s),
      envelope θ d s ≤ (z^s * envelope θ d s) / z^(M+1) := by
    intro s hs
    have hs' : M+1 ≤ s := by have := (mem_filter.mp hs).2; omega
    have hpow := pow_le_pow_right₀ h.2.1.le hs'
    apply (le_div_iff₀ hp).2
    nlinarith [mul_le_mul_of_nonneg_right hpow (envelope_nonneg h.1 d s)]
  calc
    _ ≤ ∑ s ∈ (range (N+1)).filter (fun s => M < s),
          (z^s*envelope θ d s)/z^(M+1) := sum_le_sum hterm
    _ = (∑ s ∈ (range (N+1)).filter (fun s => M < s), z^s*envelope θ d s)/z^(M+1) :=
      (sum_div _ _ _).symm
    _ ≤ (∑ s ∈ range (N+1), z^s*envelope θ d s)/z^(M+1) := by
      apply div_le_div_of_nonneg_right _ hp.le
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro s hs hnot
      exact mul_nonneg (pow_nonneg hz.le _) (envelope_nonneg h.1 d s)
    _ ≤ tailConstant θ z d / z^(M+1) :=
      div_le_div_of_nonneg_right (weighted_envelope_bound h d N) hp.le
    _ = errorBound θ z d M := rfl

end CertifiedInformation
