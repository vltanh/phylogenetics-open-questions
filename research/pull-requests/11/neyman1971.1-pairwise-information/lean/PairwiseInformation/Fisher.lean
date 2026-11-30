import PairwiseInformation.Information
import PairwiseInformation.Conditional
import Mathlib.Topology.Order.OrderClosed

/-! Derivative bridges for the full and marginal multinomial experiments, and
nonnegativity of the exact information loss. -/
noncomputable section
namespace PairwiseInformation
open scoped BigOperators Topology

/-- The multinomial mass has derivative equal to mass times the stated score. -/
theorem mass_hasDerivAt (p : ℝ → Weights) (dp : Weights) (t : ℝ)
    (hp : Positive (p t)) (x : Counts)
    (ha : HasDerivAt (fun u => (p u).a) dp.a t)
    (hb : HasDerivAt (fun u => (p u).b) dp.b t)
    (hc : HasDerivAt (fun u => (p u).c) dp.c t)
    (hd : HasDerivAt (fun u => (p u).d) dp.d t)
    (he : HasDerivAt (fun u => (p u).e) dp.e t) :
    HasDerivAt (fun u => mass (p u) x) (mass (p t) x * score (p t) dp x) t := by
  have hlog := logLikelihood_hasDerivAt p dp t hp x ha hb hc hd he
  have hexp := hlog.exp.const_mul (multinomialCoefficient x)
  have hlocal : (fun u => mass (p u) x) =ᶠ[𝓝 t]
      (fun u => multinomialCoefficient x * Real.exp (logLikelihood (p u) x)) := by
    rcases hp with ⟨hpa, hpb, hpc, hpd, hpe⟩
    filter_upwards [continuousAt_const.eventually_lt ha.continuousAt hpa,
      continuousAt_const.eventually_lt hb.continuousAt hpb,
      continuousAt_const.eventually_lt hc.continuousAt hpc,
      continuousAt_const.eventually_lt hd.continuousAt hpd,
      continuousAt_const.eventually_lt he.continuousAt hpe] with u ha' hb' hc' hd' he'
    have hpu : Positive (p u) := ⟨ha', hb', hc', hd', he'⟩
    rw [← log_likelihood hpu x, Real.exp_log (likelihood_pos hpu x)]
    rfl
  convert hexp.congr_of_eventuallyEq hlocal using 1
  rw [← log_likelihood hp x, Real.exp_log (likelihood_pos hp x)]
  dsimp [mass]
  ring

/-- The actual score of a marginal event is the mass-weighted average score.
In particular, take F to be a fibre of the pairwise-summary map. -/
theorem marginal_logMass_hasDerivAt (p : ℝ → Weights) (dp : Weights) (t : ℝ)
    (hp : Positive (p t)) (F : Finset Counts) (hF : F.Nonempty)
    (ha : HasDerivAt (fun u => (p u).a) dp.a t)
    (hb : HasDerivAt (fun u => (p u).b) dp.b t)
    (hc : HasDerivAt (fun u => (p u).c) dp.c t)
    (hd : HasDerivAt (fun u => (p u).d) dp.d t)
    (he : HasDerivAt (fun u => (p u).e) dp.e t) :
    HasDerivAt (fun u => Real.log (∑ x ∈ F, mass (p u) x))
      ((∑ x ∈ F, mass (p t) x * score (p t) dp x) /
        (∑ x ∈ F, mass (p t) x)) t := by
  have hsum := HasDerivAt.fun_sum (fun x (_hx : x ∈ F) =>
    mass_hasDerivAt p dp t hp x ha hb hc hd he)
  have hpos : 0 < ∑ x ∈ F, mass (p t) x := by
    apply Finset.sum_pos'
    · intro x _
      exact (mass_pos hp x).le
    · obtain ⟨x, hx⟩ := hF
      exact ⟨x, hx, mass_pos hp x⟩
  exact hsum.log hpos.ne'

theorem rawVariance_eq_centered {α : Type*} (F : Finset α) (w f : α → ℝ)
    (hW : (∑ x ∈ F, w x) ≠ 0) :
    rawVariance F w f =
      ∑ x ∈ F, w x * (f x - (∑ y ∈ F, w y * f y) / (∑ y ∈ F, w y)) ^ 2 := by
  let μ := (∑ x ∈ F, w x * f x) / (∑ x ∈ F, w x)
  calc
    rawVariance F w f =
        (∑ x ∈ F, w x) * ((-μ) * (-μ)) +
        (∑ x ∈ F, w x * f x) * ((-μ) * 1 + 1 * (-μ)) +
        (∑ x ∈ F, w x * f x ^ 2) * (1 * 1) := by
      dsimp [rawVariance, μ]
      field_simp [hW]
      <;> ring
    _ = ∑ x ∈ F, w x * ((-μ) + f x * 1) * ((-μ) + f x * 1) :=
      (weighted_affine_product F w f (-μ) 1 (-μ) 1).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      dsimp [μ]
      ring

theorem rawVariance_nonneg {α : Type*} (F : Finset α) (w f : α → ℝ)
    (hw : ∀ x ∈ F, 0 ≤ w x) (hW : (∑ x ∈ F, w x) ≠ 0) :
    0 ≤ rawVariance F w f := by
  rw [rawVariance_eq_centered F w f hW]
  exact Finset.sum_nonneg (fun x hx => mul_nonneg (hw x hx) (sq_nonneg _))

theorem missingCountVariance_nonneg (Ω : Finset Counts) (w : Counts → ℝ)
    (hw : ∀ x ∈ Ω, 0 < w x) : 0 ≤ missingCountVariance Ω w := by
  unfold missingCountVariance
  apply Finset.sum_nonneg
  intro s hs
  obtain ⟨r, hr, hrs⟩ := Finset.mem_image.mp hs
  have hW : 0 < ∑ x ∈ Ω with summary x = s, w x := by
    apply Finset.sum_pos'
    · intro x hx
      exact (hw x (Finset.mem_filter.mp hx).1).le
    · exact ⟨r, Finset.mem_filter.mpr ⟨hr, hrs⟩, hw r hr⟩
  exact rawVariance_nonneg _ w _
    (fun x hx => (hw x (Finset.mem_filter.mp hx).1).le) hW.ne'

/-- Pairwise compression never increases directional Fisher information. -/
theorem information_loss_nonneg (Ω : Finset Counts) (w : Counts → ℝ)
    (hw : ∀ x ∈ Ω, 0 < w x) (p dp : Weights) :
    0 ≤ fullInformation Ω w p dp dp - compressedInformation Ω w p dp dp := by
  rw [information_loss_rank_one Ω w hw]
  simpa only [pow_two, mul_assoc] using
    mul_nonneg (missingCountVariance_nonneg Ω w hw) (sq_nonneg (scoreContrast p dp))

end PairwiseInformation
