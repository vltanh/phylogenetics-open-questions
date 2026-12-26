module

public import TaxonSplits.Recover
public import TaxonSplits.Concentration

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

open MeasureTheory ProbabilityTheory

/-- `thm:compress` Replacing a band of eigenvalues by a common shift controls the form. -/
theorem truncate_band {n d : ℕ} (F : Distance n) (a : ℝ) (eigen ρ : Fin d → ℝ)
    (u : Fin d → Fin n → ℝ) (L : ℝ)
    (hval : ∀ k, |eigen k - (a + ρ k)| ≤ L)
    (hu : ∀ v : Fin n → ℝ, Centered v → dot v v = ∑ k, (dot v (u k))^2)
    (he : ∀ v : Fin n → ℝ, Centered v →
      dot v (mul F v) = ∑ k, eigen k * (dot v (u k))^2) :
    CenteredApprox F a ρ u L := by
  intro v hv
  rw [he v hv,hu v hv,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  rw [← add_mul,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg (dot v (u k)))]
  exact mul_le_mul_of_nonneg_right (hval k) (sq_nonneg _)

/-- `thm:sample` A single event controls direct decoding and all admissible spectral proxies. -/
theorem sample_recovery {n z m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (hn : 4 ≤ n) (hm : 0 < m)
    (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 < w k) (h : ∑ k, w k = 1)
    (ht : ∀ k, ValidDisplay (tree k)) (hcirc : Circular (weight tree w))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin m → Ω → Distance n)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hmn : ∀ k i j, (∫ ω, X k ω i j ∂μ) = MixtureF tree w i j)
    (hb : ∀ k ω i j, 0 ≤ X k ω i j ∧ X k ω i j ≤ ((n-2).choose 2 : ℝ))
    (hd : ∀ k ω i, X k ω i i = 0) (hs : ∀ k ω i j, X k ω i j = X k ω j i)
    (r L c : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (hc : 2*(productError tree w+(r+L)) ≤ c)
    (hwmin : ∀ s, 0 < weight tree w s → c < weight tree w s - 2*(productError tree w+(r+L))) :
    μ.real {ω |
      let F : Distance n := fun i j => (∑ k, X k ω i j) / (m : ℝ)
      ¬ (Recovers tree F c ∧ ∀ (d : ℕ) (a : ℝ) (ρ : Fin d → ℝ) (u : Fin d → Fin n → ℝ),
        CenteredApprox F a ρ u L → Recovers tree (proxy a ρ u) c)} ≤
      2 * (n.choose 2 : ℝ) * Real.exp (-2 * (m : ℝ) * (r / ((n-2).choose 2 : ℝ))^2) := by
  have hB : 0 < ((n-2).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ n-2 by omega)
  apply le_trans _ (matrix_tail μ hm X hX hi (MixtureF tree w) _ r hB hr hmn hb hd hs)
  refine measureReal_mono ?_
  intro ω hω
  by_contra he
  change ¬ ∃ i j, r ≤ |MixtureF tree w i j - (∑ k, X k ω i j) / (m : ℝ)| at he
  push Not at he
  let F : Distance n := fun i j => (∑ k, X k ω i j) / (m : ℝ)
  have ho : ∀ i j, |F i j - MixtureF tree w i j| ≤ r := by
    intro i j
    rw [abs_sub_comm]
    exact (he i j).le
  apply hω
  refine ⟨recover_displayed tree w hw h ht hcirc F r c hr.le ho (by linarith)
    (fun s he' => by linarith [hwmin s he']),?_⟩
  intro d a ρ u ha
  have sf (i j : Fin n) : F i j = F j i := by simp only [F,hs _ ω i j]
  have df (i : Fin n) : F i i = 0 := by simp [F,hd]
  exact recover_proxy tree w hw h ht hcirc F sf df a ρ u L hL ha r c hr.le ho hc hwmin

end TaxonSplitsProof
