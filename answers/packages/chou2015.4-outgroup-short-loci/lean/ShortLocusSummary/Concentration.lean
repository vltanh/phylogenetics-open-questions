module

public import ShortLocusSummary.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace ShortLocusSummary

private noncomputable def contrast (rival target observed : Quartet) : ℝ :=
  (if observed = rival then 1 else 0) - (if observed = target then 1 else 0)

private theorem expected_contrast (p : Quartet → ℝ) (rival target : Quartet) :
    (∑ q, p q * contrast rival target q) = p rival - p target := by
  classical
  simp [contrast, mul_sub, Finset.sum_sub_distrib, mul_ite]

private theorem count_contrast {m : ℕ} (sample : Fin m → Quartet) (rival target : Quartet) :
    (∑ j, contrast rival target (sample j)) =
      (counts sample rival : ℝ) - (counts sample target : ℝ) := by
  classical
  simp [contrast, counts, Finset.sum_sub_distrib, Finset.sum_boole]

private theorem contrast_mgf
    (p : Quartet → ℝ) (hp : isLaw p) (rival target : Quartet) (δ : ℝ)
    (hδ : 0 < δ) (hgap : δ ≤ p target - p rival) :
    (∑ q, p q * Real.exp (δ * contrast rival target q)) ≤ Real.exp (-(δ^2 / 2)) := by
  classical
  let law : PMF Quartet :=
    PMF.ofFintype (fun q => ENNReal.ofReal (p q)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => hp.1 q), hp.2]
      simp)
  let mu := law.toMeasure
  have : IsProbabilityMeasure mu := inferInstanceAs (IsProbabilityMeasure law.toMeasure)
  let x := contrast rival target
  have hmean : (∫ q, x q ∂mu) = p rival - p target := by
    rw [PMF.integral_eq_sum]
    simpa only [law, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp.1 _), smul_eq_mul]
      using expected_contrast p rival target
  have hb : ∀ᵐ q ∂mu, x q ∈ Set.Icc (-1 : ℝ) 1 := by
    apply ae_of_all
    intro q
    unfold x contrast
    split <;> split <;> norm_num
  have hg := hasSubgaussianMGF_of_mem_Icc
    (X := x) (μ := mu) (a := -1) (b := 1) (measurable_of_finite x).aemeasurable hb
  have hexp := hg.mgf_le δ
  rw [mgf, PMF.integral_eq_sum] at hexp
  simp only [law, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp.1 _), smul_eq_mul,
    hmean] at hexp
  have hfactor :
      (∑ q, p q * Real.exp (δ * (x q - (p rival - p target)))) =
        (∑ q, p q * Real.exp (δ * x q)) * Real.exp (-(δ * (p rival - p target))) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    rw [mul_sub, sub_eq_add_neg, Real.exp_add, mul_assoc]
  rw [hfactor] at hexp
  have hnorm : (↑((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 := by
    norm_num [Real.norm_eq_abs]
  rw [hnorm, one_mul] at hexp
  have hscale := mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg (δ * (p rival - p target)))
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at hscale
  apply hscale.trans
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_left hgap hδ.le
  nlinarith

private theorem rival_bound {m : ℕ} (p : Fin m → Quartet → ℝ)
    (hp : ∀ j, isLaw (p j)) (target rival : Quartet) (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ j, δ ≤ p j target - p j rival) :
    (∑ sample : Fin m → Quartet,
      if counts sample target ≤ counts sample rival then ∏ j, p j (sample j) else 0) ≤
      Real.exp (-(m : ℝ) * δ^2 / 2) := by
  classical
  calc
    _ ≤ ∑ sample : Fin m → Quartet,
        ∏ j, p j (sample j) * Real.exp (δ * contrast rival target (sample j)) := by
      apply Finset.sum_le_sum
      intro sample _
      by_cases h : counts sample target ≤ counts sample rival
      · rw [ite_eq_left h, Finset.prod_mul_distrib, ← Real.exp_sum]
        have hc : (counts sample target : ℝ) ≤ counts sample rival := by exact_mod_cast h
        have hs : 0 ≤ ∑ j, δ * contrast rival target (sample j) := by
          rw [← Finset.mul_sum, count_contrast]
          exact mul_nonneg hδ.le (sub_nonneg.mpr hc)
        exact le_mul_of_one_le_right
          (Finset.prod_nonneg (fun j _ => (hp j).1 (sample j)))
          (Real.one_le_exp_iff.mpr hs)
      · rw [ite_eq_right h]
        exact Finset.prod_nonneg (fun j _ => mul_nonneg ((hp j).1 _) (Real.exp_nonneg _))
    _ = ∏ j, ∑ q, p j q * Real.exp (δ * contrast rival target q) := by
      rw [Fintype.prod_sum]
    _ ≤ ∏ _j : Fin m, Real.exp (-(δ^2 / 2)) := by
      apply Finset.prod_le_prod₀
      · exact fun j _ => Finset.sum_nonneg
          (fun q _ => mul_nonneg ((hp j).1 q) (Real.exp_nonneg _))
      · exact fun j _ => contrast_mgf (p j) (hp j) rival target δ hδ (hgap j)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_natCast_mul]
      congr 1
      ring

/-- Hoeffding bound for independent categorical draws with a common
positive gap between the target and each rival. -/
theorem sample_margin
    {m : ℕ} (p : Fin m → Quartet → ℝ) (hp : ∀ j, isLaw (p j))
    (target : Quartet) (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ j q, q ≠ target → δ ≤ p j target - p j q) :
    sampleError p target ≤ 2 * Real.exp (-(m : ℝ) * δ^2 / 2) := by
  classical
  let rivals : Finset Quartet := Finset.univ.erase target
  let failure (sample : Fin m → Quartet) (q : Quartet) : ℝ :=
    if counts sample target ≤ counts sample q then ∏ j, p j (sample j) else 0
  have hpos : ∀ sample q, 0 ≤ failure sample q := by
    intro sample q
    dsimp [failure]
    split
    · exact Finset.prod_nonneg (fun j _ => (hp j).1 _)
    · exact le_rfl
  calc
    _ ≤ ∑ sample : Fin m → Quartet, ∑ q ∈ rivals, failure sample q := by
      unfold sampleError
      apply Finset.sum_le_sum
      intro sample _
      split
      · rename_i h
        obtain ⟨q, hq, hcounts⟩ := h
        have hmem : q ∈ rivals := Finset.mem_erase.mpr ⟨hq, Finset.mem_univ _⟩
        exact (show failure sample q = ∏ j, p j (sample j) by simp [failure, hcounts]) ▸
          Finset.single_le_sum (fun r _ => hpos sample r) hmem
      · exact Finset.sum_nonneg fun q _ => hpos sample q
    _ = ∑ q ∈ rivals, ∑ sample : Fin m → Quartet, failure sample q := Finset.sum_comm
    _ ≤ ∑ _q ∈ rivals, Real.exp (-(m : ℝ) * δ^2 / 2) := by
      apply Finset.sum_le_sum
      intro q hq
      exact rival_bound p hp target q δ hδ (fun j => hgap j q (Finset.mem_erase.mp hq).1)
    _ = _ := by
      have hcard : rivals.card = 2 := by
        simp [rivals, Finset.card_erase_of_mem (Finset.mem_univ target)]
      simp [hcard, two_mul]

end ShortLocusSummary
