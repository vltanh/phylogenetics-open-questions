module

public import CalibratedGap.ReportDefs
public import CalibratedGap.Level

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {Ω G : Type} [Fintype Ω] [Fintype G]

lemma tower (μ : Ω → ℝ) (R : Ω → G → ℝ) (Y : G → ℝ) :
    average (marginal μ R) Y = average μ (report R Y) := by
  simp only [report,average,marginal,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

lemma lawMarginal (μ : Ω → ℝ) (R : Ω → G → ℝ) (hμ : Law μ)
    (hR : ∀ w, Law (R w)) : Law (marginal μ R) := by
  refine ⟨fun g => sum_nonneg (fun w _ => mul_nonneg (hμ.1 _) ((hR w).1 g)),?_⟩
  unfold marginal
  rw [sum_comm]
  simp only [← mul_sum, (hR _).2,mul_one,hμ.2]

omit [Fintype Ω] in
lemma stopBase (Q Y : G → ℝ) (hQ : Law Q) (c : ℝ) :
    0 ≤ stopLoss Q Y c ∧ average Q Y - c ≤ stopLoss Q Y c := by
  constructor
  · exact sum_nonneg fun g _ => mul_nonneg (hQ.1 g) (le_max_right ..)
  · have e : average Q Y - c = ∑ g, Q g * (Y g - c) := by
      simp [average,mul_sub,sum_sub_distrib, ← sum_mul,hQ.2]
    rw [e]
    exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (le_max_left ..) (hQ.1 g)

/-- `thm:marginal` The tail of any conditional mean is controlled by the positive part under one unconditional draw. -/
theorem reportTail (μ : Ω → ℝ) (R : Ω → G → ℝ) (Y : G → ℝ) (hμ : Law μ)
    (hR : ∀ w, Law (R w)) {t c : ℝ} (hc : c < t) :
    tail μ (report R Y) t ≤ stopLoss (marginal μ R) Y c / (t-c) := by
  rw [le_div_iff₀ (sub_pos.mpr hc)]
  unfold tail stopLoss
  rw [sum_mul,tower]
  apply sum_le_sum
  intro w _
  change _ ≤ μ w * stopLoss (R w) Y c
  obtain ⟨h1,h2⟩ := stopBase (R w) Y (hR w) c
  split
  next h =>
    exact mul_le_mul_of_nonneg_left (le_trans (sub_le_sub h le_rfl) h2) (hμ.1 _)
  next => simpa only [zero_mul] using mul_nonneg (hμ.1 w) h1

omit [Fintype G] in
lemma tailOne (μ T : Ω → ℝ) (hμ : Law μ) (t : ℝ) : tail μ T t ≤ 1 := by
  rw [← hμ.2]
  exact sum_le_sum fun w _ => by split <;> first | exact le_rfl | exact hμ.1 _

/-- `thm:marginal` Upper certificates for the observed threshold may select a different cutoff at every observation. -/
theorem calibratedReport (μ : Ω → ℝ) (R : Ω → G → ℝ) (Y : G → ℝ) (hμ : Law μ)
    (hR : ∀ w, Law (R w)) (p : Ω → ℝ)
    (hp : ∀ w, 1 ≤ p w ∨ ∃ c < report R Y w,
      stopLoss (marginal μ R) Y c ≤ p w * (report R Y w-c))
    (α : ℝ) (hα : α ∈ Set.Icc (0:ℝ) 1) :
    (∑ w, if p w ≤ α then μ w else 0) ≤ α := by
  apply composite_null_level μ (report R Y) p hμ.1 hμ.2 _ α hα
  intro w
  rcases hp w with hw|⟨c,hc,hs⟩
  · exact (tailOne _ _ hμ _).trans hw
  · exact (reportTail μ R Y hμ hR hc).trans ((div_le_iff₀ (sub_pos.mpr hc)).mpr hs)

/-- `thm:posterior` Correct posterior marginals of saved draws recover the latent distribution after averaging over data. -/
theorem posteriorMarginal {G D : Type} [Fintype D]
    (p : D → ℝ) (M : D → G → ℝ) (A : D → Ω → ℝ) (R : Ω → G → ℝ)
    (hpost : ∀ d g, p d * marginal (A d) R g = M d g) :
    marginal (marginal p A) R = fun g => ∑ d, M d g := by
  funext g
  simp only [← hpost,marginal,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

/-- `thm:posterior` A clipped likelihood ratio bound transfers a reference marginal certificate to misspecified data. -/
theorem robustReport (p q : Ω → ℝ) (h : Ω → G → ℝ) (Y : G → ℝ)
    (hh : ∀ w, Law (h w)) (c κ H : ℝ)
    (hH : ∀ g, max (Y g - c) 0 ≤ H) :
    stopLoss (marginal p h) Y c ≤ κ * stopLoss (marginal q h) Y c +
      discrepancy p q κ * H := by
  unfold stopLoss discrepancy
  rw [tower,tower]
  unfold average
  rw [mul_sum,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  let F := fun g => max (Y g-c) 0
  have ht : report h F w ≤ H := by
    apply le_trans (b := ∑ g, h w g * H)
    · exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hH g) ((hh w).1 g)
    · rw [← sum_mul, (hh w).2,one_mul]
  have hb : 0 ≤ report h F w := (stopBase (h w) Y (hh w) c).1
  have he := mul_le_mul (le_max_left (p w - κ * q w) 0) ht hb (le_max_right ..)
  change p w * report h F w ≤ κ * (q w * report h F w) + _
  linarith

end CalibratedGap
