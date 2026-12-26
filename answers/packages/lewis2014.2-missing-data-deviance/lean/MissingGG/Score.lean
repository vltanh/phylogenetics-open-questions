module

public import MissingGG.Entropy

@[expose] public section
namespace MissingGG
open scoped BigOperators

variable {Ω Λ J : Type*} [Fintype Ω] [Fintype Λ] [Fintype J]

theorem expected_loss_closed (P : Law Ω) (X : Ω → J → ℝ)
    (c ε : ℝ) (a : J → ℝ) :
    expectedLoss P X c ε a = c * (entropyMoment P X ε -
      ∑ j, (mean P X j + ε) * Real.log (a j + ε)) := by
  unfold expectedLoss deviance
  rw [expect_mul_left, expect_sub, expect_sum]
  simp_rw [expect_mul_right, shifted_mean]
  rfl

theorem compromise_balance (μ ν : J → ℝ) (φ ε : ℝ) (hφ : 1 + φ ≠ 0) (j : J) :
    (1 + φ) * (compromise μ ν φ j + ε) = μ j + φ * ν j + (1 + φ) * ε := by
  unfold compromise
  field_simp [hφ] <;> ring

theorem compromise_nonneg (μ ν : J → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    (hν : ∀ j, 0 ≤ ν j) (φ : ℝ) (hφ : 0 ≤ φ) (j : J) :
    0 ≤ compromise μ ν φ j := by
  unfold compromise
  exact div_nonneg (add_nonneg (hμ j) (mul_nonneg hφ (hν j))) (by positivity)

theorem compromise_sum (μ ν : J → ℝ) (φ n : ℝ)
    (hφ : 1 + φ ≠ 0) (hμ : ∑ j, μ j = n) (hν : ∑ j, ν j = n) :
    ∑ j, compromise μ ν φ j = n := by
  simp only [compromise, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    hμ, hν]
  field_simp [hφ] <;> ring

theorem risk_closed (P : Law Ω) (X : Ω → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (c ε φ : ℝ) (a : J → ℝ) :
    risk P X Q Y c ε φ a = c * (entropyMoment P X ε + φ * entropyMoment Q Y ε -
      ∑ j, (mean P X j + φ * mean Q Y j + (1 + φ) * ε) * Real.log (a j + ε)) := by
  rw [risk, expected_loss_closed, expected_loss_closed]
  have hs : (∑ j, (mean P X j + φ * mean Q Y j + (1 + φ) * ε) *
      Real.log (a j + ε)) =
      (∑ j, (mean P X j + ε) * Real.log (a j + ε)) +
      φ * (∑ j, (mean Q Y j + ε) * Real.log (a j + ε)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs]
  ring

theorem score_is_risk (P : Law Ω) (X : Ω → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (c ε φ : ℝ) (hφ : 1 + φ ≠ 0) :
    score P X Q Y c ε φ =
      risk P X Q Y c ε φ (compromise (mean P X) (mean Q Y) φ) := by
  rw [risk_closed]
  simp_rw [← compromise_balance (mean P X) (mean Q Y) φ ε hφ]
  simp only [score, entropy, h, mul_assoc, Finset.mul_sum]

theorem risk_gap (P : Law Ω) (X : Ω → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (c ε φ : ℝ) (hφ : 1 + φ ≠ 0) (a : J → ℝ) :
    risk P X Q Y c ε φ a - score P X Q Y c ε φ =
      c * (1 + φ) * divergence
        (fun j => compromise (mean P X) (mean Q Y) φ j + ε)
        (fun j => a j + ε) := by
  rw [risk_closed]
  simp_rw [← compromise_balance (mean P X) (mean Q Y) φ ε hφ]
  simp only [score, divergence, entropy, Finset.sum_sub_distrib,
    ← Finset.mul_sum, mul_assoc]
  ring

/-- Exact optimizer for the published deviance (c=2, epsilon=0) and every
positive-pseudocount version, including Phycas's c=2n/(n+1), epsilon=1/B. -/
theorem score_minimizes (P : Law Ω) (X : Ω → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (hX : ∀ ω j, 0 ≤ X ω j) (hY : ∀ η j, 0 ≤ Y η j)
    (c ε φ : ℝ) (hc : 0 < c) (hε : 0 ≤ ε) (hφ : 0 < φ)
    (a : J → ℝ)
    (ha : Admissible
      (fun j => compromise (mean P X) (mean Q Y) φ j + ε) (fun j => a j + ε))
    (hmass : ∑ j, a j = ∑ j, compromise (mean P X) (mean Q Y) φ j) :
    score P X Q Y c ε φ ≤ risk P X Q Y c ε φ a := by
  have hφ1 : 0 < 1 + φ := by linarith
  have hu : ∀ j, 0 ≤ compromise (mean P X) (mean Q Y) φ j + ε := fun j =>
    add_nonneg (compromise_nonneg _ _ (mean_nonneg P X hX) (mean_nonneg Q Y hY)
      φ (le_of_lt hφ) j) hε
  have hmass' : (∑ j, (compromise (mean P X) (mean Q Y) φ j + ε)) =
      ∑ j, (a j + ε) := by simp only [Finset.sum_add_distrib, hmass]
  have hd := divergence_nonneg _ _ hu ha hmass'
  have hg := risk_gap P X Q Y c ε φ (ne_of_gt hφ1) a
  have hm := mul_nonneg (mul_nonneg (le_of_lt hc) (le_of_lt hφ1)) hd
  linarith

theorem score_unique_minimizer
    (P : Law Ω) (X : Ω → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (hX : ∀ ω j, 0 ≤ X ω j) (hY : ∀ η j, 0 ≤ Y η j)
    (c ε φ : ℝ) (hc : 0 < c) (hε : 0 ≤ ε) (hφ : 0 < φ)
    (a : J → ℝ)
    (ha : Admissible
      (fun j => compromise (mean P X) (mean Q Y) φ j + ε) (fun j => a j + ε))
    (hmass : ∑ j, a j = ∑ j, compromise (mean P X) (mean Q Y) φ j) :
    risk P X Q Y c ε φ a = score P X Q Y c ε φ ↔
      a = compromise (mean P X) (mean Q Y) φ := by
  have hφ1 : 0 < 1 + φ := by linarith
  have hu : ∀ j, 0 ≤ compromise (mean P X) (mean Q Y) φ j + ε := fun j =>
    add_nonneg (compromise_nonneg _ _ (mean_nonneg P X hX) (mean_nonneg Q Y hY)
      φ (le_of_lt hφ) j) hε
  have hmass' : (∑ j, (compromise (mean P X) (mean Q Y) φ j + ε)) =
      ∑ j, (a j + ε) := by simp only [Finset.sum_add_distrib, hmass]
  constructor
  · intro he
    have hg := risk_gap P X Q Y c ε φ (ne_of_gt hφ1) a
    rw [he, sub_self] at hg
    have hd : divergence (fun j => compromise (mean P X) (mean Q Y) φ j + ε)
        (fun j => a j + ε) = 0 :=
      (mul_eq_zero.mp hg.symm).resolve_left (ne_of_gt (mul_pos hc hφ1))
    have hf := (divergence_eq_zero_iff _ _ hu ha hmass').mp hd
    funext j
    have := congrFun hf j
    linarith
  · rintro rfl
    exact (score_is_risk P X Q Y c ε φ (ne_of_gt hφ1)).symm

theorem fractional_correction (P : Law Ω) (X : Ω → J → ℝ)
    (Q : Law Λ) (Y : Λ → J → ℝ) (c ε φ : ℝ) :
    score P X Q Y c ε φ = fractionalScore P X Q Y c ε φ + c * φ * jensenGap Q Y ε := by
  unfold score fractionalScore jensenGap
  ring

theorem fractional_lower_bound (P : Law Ω) (X : Ω → J → ℝ)
    (Q : Law Λ) (Y : Λ → J → ℝ) (hY : ∀ η j, 0 ≤ Y η j)
    (c ε φ : ℝ) (hc : 0 ≤ c) (hε : 0 ≤ ε) (hφ : 0 ≤ φ) :
    fractionalScore P X Q Y c ε φ ≤ score P X Q Y c ε φ := by
  rw [fractional_correction]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc hφ) (jensen_gap_nonneg Q Y hY ε hε))

theorem fractional_exact_iff (P : Law Ω) (X : Ω → J → ℝ)
    (Q : Law Λ) (Y : Λ → J → ℝ) (hY : ∀ η j, 0 ≤ Y η j)
    (c ε φ : ℝ) (hc : 0 < c) (hε : 0 ≤ ε) (hφ : 0 < φ) :
    score P X Q Y c ε φ = fractionalScore P X Q Y c ε φ ↔ ConstantOnSupport Q Y := by
  rw [fractional_correction, add_eq_left, mul_eq_zero]
  simp only [ne_of_gt (mul_pos hc hφ), false_or]
  exact jensen_gap_zero_iff Q Y hY ε hε

theorem score_decomposition (P : Law Ω) (X : Ω → J → ℝ)
    (Q : Law Λ) (Y : Λ → J → ℝ) (c ε φ : ℝ) :
    score P X Q Y c ε φ = c * jensenGap P X ε + c * φ * jensenGap Q Y ε +
      c * (entropy ε (mean P X) + φ * entropy ε (mean Q Y) -
        (1 + φ) * entropy ε (compromise (mean P X) (mean Q Y) φ)) := by
  unfold score jensenGap
  ring

theorem mean_mismatch_nonneg (μ ν : J → ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hν : ∀ j, 0 ≤ ν j)
    (ε φ : ℝ) (hε : 0 ≤ ε) (hφ : 0 ≤ φ) :
    0 ≤ entropy ε μ + φ * entropy ε ν -
      (1+φ) * entropy ε (compromise μ ν φ) := by
  have hd : 0 < 1+φ := by linarith
  have hw : 1/(1+φ) + φ/(1+φ) = 1 := by
    field_simp [ne_of_gt hd] <;> ring
  have hj : ∀ j, 0 ≤ h (μ j+ε) + φ*h (ν j+ε) -
      (1+φ)*h (compromise μ ν φ j+ε) := by
    intro j
    have hi := Real.convexOn_mul_log.2
      (show μ j + ε ∈ Set.Ici (0 : ℝ) from add_nonneg (hμ j) hε)
      (show ν j + ε ∈ Set.Ici (0 : ℝ) from add_nonneg (hν j) hε)
      (show 0 ≤ 1/(1+φ) by positivity) (show 0 ≤ φ/(1+φ) by positivity) hw
    have ha : 1/(1+φ)*(μ j+ε) + φ/(1+φ)*(ν j+ε) =
        compromise μ ν φ j+ε := by
      unfold compromise
      field_simp [ne_of_gt hd] <;> ring
    change h (1/(1+φ)*(μ j+ε) + φ/(1+φ)*(ν j+ε)) ≤
      1/(1+φ)*h (μ j+ε) + φ/(1+φ)*h (ν j+ε) at hi
    rw [ha] at hi
    have hi' := mul_le_mul_of_nonneg_left hi (le_of_lt hd)
    have hr : (1+φ)*(1/(1+φ)*h (μ j+ε) + φ/(1+φ)*h (ν j+ε)) =
        h (μ j+ε) + φ*h (ν j+ε) := by
      field_simp [ne_of_gt hd] <;> ring
    rw [hr] at hi'
    linarith
  have hs := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset J)) => hj j)
  simpa only [entropy, Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum] using hs

/-- The count-entropy normalization used in the inspected Phycas source. -/
theorem phycas_scaling (n φ A B C : ℝ) (hn : n + 1 ≠ 0) :
    (2*n/(n+1)) * (A + φ*B - (1+φ)*C) =
      2*n * ((A/(n+1)-Real.log (n+1)) +
        φ*(B/(n+1)-Real.log (n+1)) -
        (1+φ)*(C/(n+1)-Real.log (n+1))) := by
  field_simp [hn]
  ring

/-- If the compared expected bin counts and entropy moments agree, so do
their optimized scores. This is the finite observed-law invariance theorem. -/
theorem score_invariant {Ω' Λ' : Type*} [Fintype Ω'] [Fintype Λ']
    (P : Law Ω) (X : Ω → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (P' : Law Ω') (X' : Ω' → J → ℝ) (Q' : Law Λ') (Y' : Λ' → J → ℝ)
    (c ε φ : ℝ)
    (hm : mean P X = mean P' X') (hn : mean Q Y = mean Q' Y')
    (he : entropyMoment P X ε = entropyMoment P' X' ε)
    (hf : entropyMoment Q Y ε = entropyMoment Q' Y' ε) :
    score P X Q Y c ε φ = score P' X' Q' Y' c ε φ := by
  simp only [score, hm, hn, he, hf]

end MissingGG
