module

public import TransversalSTAR.Weights

@[expose] public section
namespace TransversalSTAR

open scoped BigOperators

theorem robust_among_designs {J A : Type*} [Fintype J] [Nonempty J]
    (w : J → ℝ) (V : ℝ) (R : A → J → ℝ) (hw : ∑ j, w j = 1) (hV : 0 < V)
    (hr : ∀ a j, 0 ≤ R a j ∧ R a j ≤ V)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ a, ∀ j, R a j ≤ ε) :
    (∀ a, weightRisk w V (R a) ≤ equalShare J * V) ↔
      ∀ j, w j = equalShare J := by
  rw [← robust_risk w V hw hV]
  refine ⟨?_, fun h a => h _ (hr a)⟩
  intro h S hs
  by_contra! hlt
  let B := ∑ j, w j^2
  let δ := weightRisk w V S - equalShare J * V
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hb : 0 ≤ B := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hb' : 0 < B+1 := by positivity
  let ε := δ / (B+1)
  have he : 0 < ε := div_pos hδ hb'
  obtain ⟨a, ha⟩ := hsmall ε he
  have hgap : weightRisk w V S - weightRisk w V (R a) ≤ B * ε := by
    unfold weightRisk B
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro j _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [(hs j).1, ha j]) (sq_nonneg _)
  have hd : ε * (B + 1) = δ := div_mul_cancel₀ δ hb'.ne'
  unfold δ at hd
  nlinarith [h a]

theorem optimal_share (K V R : ℝ) (hK : 0 < K) (hV : 0 < V) (hr : 0 ≤ R) (hR : R ≤ V)
    (w : ℝ) :
    oneRisk K V R (oracleShare K V R) ≤ oneRisk K V R w ∧
    (oneRisk K V R (oracleShare K V R) = oneRisk K V R w ↔ w = oracleShare K V R) := by
  obtain ⟨_, _, h⟩ := oracle_weights K V R hK hV hr hR
  have hd : 0 < ((K+1)*V-K*R)/K := by
    exact div_pos (by nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hR)]) hK
  rw [h w]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _)), ?_⟩
  rw [left_eq_add, mul_eq_zero, or_iff_right hd.ne', sq_eq_zero_iff, sub_eq_zero]

/-- One-sided error at a positive pairwise distance contrast, including ties. -/
theorem contrast_error {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (Y : Ω → ℝ) (μ : ℝ)
    (hn : ∀ ω, 0 ≤ p ω) (hp : ∑ ω, p ω = 1)
    (hμ : 0 < μ) (hy : ∑ ω, p ω * Y ω = μ) :
    (∑ ω, p ω * ind (Y ω ≤ 0)) ≤ meanSquare p Y μ / (meanSquare p Y μ + μ^2) := by
  let V := meanSquare p Y μ
  let d := V / μ
  have hv : 0 ≤ V := Finset.sum_nonneg (fun _ _ => mul_nonneg (hn _) (sq_nonneg _))
  have hd : 0 ≤ d := div_nonneg hv hμ.le
  have hc : (∑ ω, p ω * (Y ω - μ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy, hp, one_mul, sub_self]
  have hm : (∑ ω, p ω * (Y ω - μ - d)^2) = V + d^2 := by
    calc
      _ = ∑ ω, (p ω * (Y ω - μ)^2 - 2*d * (p ω * (Y ω - μ)) + p ω * d^2) := by
        apply Finset.sum_congr rfl
        intro ω _
        ring
      _ = V + d^2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hc,
          ← Finset.sum_mul, hp]
        simp only [mul_zero, sub_zero, one_mul]
        rfl
  have hle : (∑ ω, p ω * ind (Y ω ≤ 0)) * (μ+d)^2 ≤ V + d^2 := by
    rw [← hm, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ω _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hn ω)
    by_cases h : Y ω ≤ 0
    · simp only [ind, ite_eq_left h, one_mul]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h (add_nonneg hμ.le hd)]
    · simp [ind, h, sq_nonneg]
  have heq : (V+d^2)/(μ+d)^2 = V/(V+μ^2) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    unfold d
    field_simp
    ring
  change _ ≤ V / (V+μ^2)
  rw [← heq]
  exact (le_div_iff₀ (by positivity)).mpr hle

theorem triple_error_bound {J Ω K : Type*} [Fintype J] [Fintype Ω] [Fintype K]
    (p : Ω → ℝ) (X : K → J → Ω → ℝ) (w : J → ℝ) (μ V : K → ℝ) (R : K → J → ℝ)
    (hn : ∀ ω, 0 ≤ p ω) (hp : ∑ ω, p ω = 1) (hw : ∑ j, w j = 1)
    (hμ : ∀ k, 0 < μ k) (hx : ∀ k j, ∑ ω, p ω * X k j ω = μ k)
    (hm : ∀ k i j, i ≠ j → (∑ ω, p ω * ((X k i ω - μ k) * (X k j ω - μ k))) = 0)
    (hv : ∀ k j, meanSquare p (X k j) (μ k) = V k - R k j) :
    (∑ ω, p ω * ind (∃ k, weightEstimate w (X k) ω ≤ 0)) ≤
      ∑ k, weightRisk w (V k) (R k) / (weightRisk w (V k) (R k) + μ k ^ 2) := by
  classical
  calc
    _ ≤ ∑ ω, p ω * ∑ k, ind (weightEstimate w (X k) ω ≤ 0) := by
      apply Finset.sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ (hn ω)
      have hz (k : K) (_ : k ∈ Finset.univ) :
          0 ≤ ind (weightEstimate w (X k) ω ≤ 0) := by
        unfold ind
        split <;> simp
      by_cases h : ∃ k, weightEstimate w (X k) ω ≤ 0
      · rw [show ind (∃ k, weightEstimate w (X k) ω ≤ 0) = 1 by simp [ind, h]]
        obtain ⟨k, hk⟩ := h
        exact le_trans (by simp [ind, hk]) (Finset.single_le_sum hz (Finset.mem_univ k))
      · simpa [show ind (∃ k, weightEstimate w (X k) ω ≤ 0) = 0 by simp [ind, h]]
          using Finset.sum_nonneg hz
    _ ≤ _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro k _
      rw [← weight_risk p (X k) w (μ k) (V k) (R k) hw (hm k) (hv k)]
      exact contrast_error p _ _ hn hp (hμ k) (weight_mean p (X k) w (μ k) hw (hx k))

end TransversalSTAR
