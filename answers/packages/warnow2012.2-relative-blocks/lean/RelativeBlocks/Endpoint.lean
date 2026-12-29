module
public import RelativeBlocks.Limit
public import RelativeBlocks.Grid

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

lemma cut_le {k b j : ℕ} (hb : 0 < b) (hj : j ≤ b) : cut k b j ≤ k :=
  (cut_mono k b hj).trans_eq (cut_last k b hb)

/-- `lem:endpoint` A common prefix drift bound controls all proportional endpoints. -/
theorem cut_drift (k b j : ℕ) (hb : 0 < b) (hj : j ≤ b) (P : ℕ → ℕ)
    (m R : ℝ) (hm : 0 ≤ m) (h : ∀ i ≤ k, |(P i:ℝ) - m*i| ≤ R) :
    |(cut (P k) b j:ℝ) - P (cut k b j)| ≤ 2*R + m + 1 := by
  have hr : (j:ℝ)/b ≤ 1 := (div_le_one (by positivity : 0 < (b:ℝ))).mpr
    (by exact_mod_cast hj)
  have h1 : |j*(P k:ℝ)/b - m*(j*(k:ℝ)/b)| ≤ R := by
    rw [show j*(P k:ℝ)/b - m*(j*(k:ℝ)/b) = ((j:ℝ)/b)*(P k - m*k) by ring,
        abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)/b)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans (h k le_rfl)
  have h2 := abs_le.mp (h (cut k b j) (cut_le hb hj))
  have h3 := cut_bounds (P k) b j hb
  have h4 := cut_bounds k b j hb
  have h5 := mul_le_mul_of_nonneg_left h4.1 hm
  have h6 := mul_le_mul_of_nonneg_left h4.2 hm
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

lemma family_block {Ω : Type*} (P : ℕ → Ω → ℕ) (Y : ℕ → Ω → ℝ)
    (k b : ℕ) (w : Ω) (j : ℕ) (h : Monotone (fun i => P i w)) :
    block (family P Y) k b w j =
      ∑ t ∈ Ico (P (cut k b j) w) (P (cut k b (j+1)) w), Y t w := by
  let S := fun i => ∑ t ∈ range (P i w), Y t w
  have he (i) : family P Y i w = S (i+1) - S i :=
    sum_Ico_eq_sub _ (h (Nat.le_succ i))
  have hcut := cut_mono k b (Nat.le_succ j)
  simp only [block,bin,he]
  rw [sum_Ico_sub S hcut,sum_Ico_eq_sub _ (h hcut)]

/-- `lem:endpoint` Prefix drift gives the observed length per family. -/
theorem length_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ℕ → Ω → ℕ) (m : ℝ) (R : ℕ → ℝ)
    (hr : Tendsto (fun k : ℕ => R k / (k:ℝ)) atTop (𝓝 0))
    (hd : ∀ᶠ p in highProb μ, ∀ i ≤ p.1, |(P i p.2:ℝ) - m*i| ≤ R p.1) :
    Tendsto (fun p : ℕ × Ω => (P p.1 p.2:ℝ) / p.1) (highProb μ) (𝓝 m) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hd,(highProb_fst μ).eventually (eventually_gt_atTop 0),
    (hr.comp (highProb_fst μ)).eventually (eventually_lt_nhds hε)] with p hp hk h
  have hk' : 0 < (p.1:ℝ) := by exact_mod_cast hk
  rw [Real.dist_eq,div_sub' hk'.ne',mul_comm _ m, abs_div,abs_of_pos hk']
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hp p.1 le_rfl) hk'.le) h

end RelativeBlocksProof
