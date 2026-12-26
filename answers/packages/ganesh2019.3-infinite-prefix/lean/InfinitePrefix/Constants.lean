import InfinitePrefix.Quartets

namespace InfinitePrefix

noncomputable section

/-- Exact illustrative constants, all strictly below the source's KS threshold. -/
theorem illustrative_contraction : contraction (3/4 : ℝ) 4 = 19/64 := by
  norm_num [contraction]

theorem illustrative_overlap : overlap (3/4 : ℝ) (1/64) = (63/256 : ℝ)^6 := by
  norm_num [overlap, quiet]

theorem illustrative_ks :
    (1+(3/4 : ℝ)) / (1-2*(1/64 : ℝ))^2 = 1792/961 ∧
    (1792/961 : ℝ) < 2 := by norm_num

def nearDelta (r : ℕ) : ℝ := (((2 : ℕ) : ℝ)^r)⁻¹
def nearInsertion (r : ℕ) : ℝ := 1-nearDelta r
def nearSubstitution (r : ℕ) : ℝ := nearDelta r/16

theorem near_delta_pos (r : ℕ) : 0 < nearDelta r := by
  unfold nearDelta
  positivity

theorem near_delta_le_one (r : ℕ) : nearDelta r ≤ 1 := by
  unfold nearDelta
  exact (inv_le_one₀ (by positivity : (0 : ℝ) < 2^r)).2
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

theorem near_delta_lt_one (r : ℕ) (hr : 0 < r) : nearDelta r < 1 := by
  unfold nearDelta
  exact (inv_lt_one₀ (by positivity : (0 : ℝ) < 2^r)).2
    (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.ne_of_gt hr))

theorem near_parameter_bounds (r : ℕ) :
    0 ≤ nearInsertion r ∧ nearInsertion r < 1 ∧
      0 < nearSubstitution r ∧ nearSubstitution r < 1 := by
  have hd0 := near_delta_pos r
  have hd1 := near_delta_le_one r
  unfold nearInsertion nearSubstitution
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem near_insertion_pos (r : ℕ) (hr : 0 < r) : 0 < nearInsertion r := by
  unfold nearInsertion
  exact sub_pos.mpr (near_delta_lt_one r hr)

/-- The exact reciprocal-power contraction for the near-linear family. -/
theorem near_contraction (r : ℕ) :
    contraction (nearInsertion r) r = 2*nearDelta r-(nearDelta r)^2 := by
  unfold contraction nearInsertion nearDelta
  ring

theorem near_ks_gap (r : ℕ) :
    2*(1-2*nearSubstitution r)^2-(1+nearInsertion r) =
      nearDelta r/2+(nearDelta r)^2/32 := by
  unfold nearSubstitution nearInsertion
  ring

/-- This is exp(2 lambda)<2 for the source's exact edge-length definition. -/
theorem near_below_ks (r : ℕ) :
    (1+nearInsertion r)/(1-2*nearSubstitution r)^2 < 2 := by
  have hd0 := near_delta_pos r
  have hd1 := near_delta_le_one r
  have hden0 : 0 < 1-2*nearSubstitution r := by
    unfold nearSubstitution
    linarith
  apply (div_lt_iff₀ (sq_pos_of_pos hden0)).2
  have hg := near_ks_gap r
  have hpositive : 0 < nearDelta r/2+(nearDelta r)^2/32 := by positivity
  linarith

theorem near_overlap_pos (r : ℕ) :
    0 < overlap (nearInsertion r) (nearSubstitution r) := by
  have hp := near_parameter_bounds r
  unfold overlap quiet
  exact pow_pos (mul_pos (sub_pos.mpr hp.2.2.2) (sub_pos.mpr hp.2.1)) 6

theorem near_overlap_formula (r : ℕ) :
    overlap (nearInsertion r) (nearSubstitution r) =
      (nearDelta r*(1-nearDelta r/16))^6 := by
  unfold overlap quiet nearInsertion nearSubstitution
  congr 1
  ring

theorem near_growth_factor (r : ℕ) :
    0 ≤ 2*contraction (nearInsertion r) r ∧
      2*contraction (nearInsertion r) r < 4*nearDelta r := by
  have hp := near_parameter_bounds r
  constructor
  · exact mul_nonneg (by norm_num)
      (contraction_nonneg (nearInsertion r) r hp.1 hp.2.1.le)
  · rw [near_contraction]
    nlinarith [sq_pos_of_pos (near_delta_pos r)]

/-- The exact finite-prefix inequality from which the near-linear exponent follows.
Here `4 * nearDelta r = 2^(2-r)` in real exponential notation. -/
theorem near_linear_prefix_bound (r h k : ℕ) (decision : Observation → ℝ)
    (hdec0 : ∀ x, 0 ≤ decision x) (hdec1 : ∀ x, decision x ≤ 1) :
    overlap (nearInsertion r) (nearSubstitution r)/2 *
        (1-4*((k+1:ℕ):ℝ)^r*(4*nearDelta r)^h) ≤
      max (risk (nearInsertion r) (nearSubstitution r) h (k+1) false decision)
          (risk (nearInsertion r) (nearSubstitution r) h (k+1) true decision) := by
  have hp := near_parameter_bounds r
  have hb := prefix_testing_bound (nearInsertion r) (nearSubstitution r) h k r decision
    hp.1 hp.2.1.le hp.2.2.1.le hp.2.2.2.le hdec0 hdec1
  have hg := near_growth_factor r
  have hpow := pow_le_pow_left₀ hg.1 hg.2.le h
  have hm := mul_le_mul_of_nonneg_left hpow
    (by positivity : (0 : ℝ) ≤ 4*((k+1:ℕ):ℝ)^r)
  have hc : 0 ≤ overlap (nearInsertion r) (nearSubstitution r)/2 := by
    exact div_nonneg (near_overlap_pos r).le (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hm 1) hc) hb

/-- The integer moment order can make `1-2/r` exceed any fixed gamma<1. -/
theorem near_linear_exponent_choice (γ : ℝ) (hγ : γ < 1) :
    ∃ r : ℕ, 3 ≤ r ∧ 2 < (r : ℝ)*(1-γ) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (max (2/(1-γ)) (2 : ℝ))
  have hr2 : (2 : ℝ) < r := lt_of_le_of_lt (le_max_right _ _) hr
  have hn : (2 : ℕ) < r := by exact_mod_cast hr2
  have hrq : 2/(1-γ) < (r : ℝ) := lt_of_le_of_lt (le_max_left _ _) hr
  exact ⟨r, by omega, (div_lt_iff₀ (sub_pos.mpr hγ)).1 hrq⟩

end
end InfinitePrefix
