import SplitCollapse.Collapse

namespace SplitCollapse
open scoped BigOperators
noncomputable section

theorem jc_path_product (ts : List ℝ) (a b : DNA) :
    jcPath ts a b = jc ts.prod a b := by
  induction ts generalizing a b with
  | nil => by_cases h : a = b <;> norm_num [jcPath, jc, h]
  | cons θ ts ih =>
    simp only [jcPath, List.prod_cons, ih]
    exact jc_composition θ ts.prod a b

theorem stationary_pair_match (ρ : ℝ) :
    (∑ a : DNA, (1 / 4 : ℝ) * jc ρ a a) = matchProbability ρ := by
  norm_num [jc, matchProbability, Fin.sum_univ_succ]
  ring

theorem binary_fidelity_valid (n : ℕ) (hn : 1 ≤ n) :
    0 < binaryEdgeFidelity n ∧ binaryEdgeFidelity n < 1 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < 8 * n := by positivity
  have hi : 0 < (1 : ℝ) / (8 * n) := div_pos zero_lt_one hd
  have hb : (1 : ℝ) / (8 * n) ≤ 1 / 8 := by
    apply (div_le_iff₀ hd).mpr
    linarith
  unfold binaryEdgeFidelity
  constructor <;> linarith

theorem binary_path_product_lower (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    (7 / 8 : ℝ) ≤ binaryEdgeFidelity n ^ k := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hd : (0 : ℝ) < 8 * n := by positivity
  have hi : (1 : ℝ) / (8 * n) ≤ 1 / 8 := by
    apply (div_le_iff₀ hd).mpr
    linarith
  have hbase : (-2 : ℝ) ≤ -(1 / (8 * (n : ℝ))) := by linarith
  have hb := one_add_mul_le_pow hbase k
  have hb' : 1 - (k : ℝ) / (8 * n) ≤ binaryEdgeFidelity n ^ k := by
    simpa [binaryEdgeFidelity, div_eq_mul_inv, sub_eq_add_neg] using hb
  have hk' : (k : ℝ) / (8 * n) ≤ 1 / 8 := by
    apply (div_le_iff₀ hd).mpr
    linarith
  linarith

theorem binary_within_match (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    (31 / 96 : ℝ) ≤ matchProbability ((1 / 3 : ℝ) ^ 2 * binaryEdgeFidelity n ^ k) := by
  have h := binary_path_product_lower n k hn hk
  unfold matchProbability
  nlinarith

theorem binary_cross_match (n k : ℕ) (hn : 1 ≤ n) :
    matchProbability ((1 / 3 : ℝ) ^ 2 * (1 / 2 : ℝ) * binaryEdgeFidelity n ^ k) ≤ 7 / 24 := by
  obtain ⟨h0, h1⟩ := binary_fidelity_valid n hn
  have hp : binaryEdgeFidelity n ^ k ≤ 1 := pow_le_one₀ h0.le h1.le
  unfold matchProbability
  nlinarith

theorem threshold_separation (p est : ℝ) (same : Prop)
    (hwithin : same → 31 / 96 ≤ p) (hcross : ¬ same → p ≤ 7 / 24)
    (herror : |est - p| < 1 / 64) :
    (59 / 192 : ℝ) < est ↔ same := by
  have he := abs_lt.mp herror
  constructor
  · intro hs
    by_contra hn
    have hc := hcross hn
    linarith
  · intro hs
    have hw := hwithin hs
    linarith

theorem central_split_threshold {L : Type*} (label : L → Bool)
    (p est : L → L → ℝ) (a : L)
    (hwithin : ∀ u v, u ≠ v → label u = label v → 31 / 96 ≤ p u v)
    (hcross : ∀ u v, u ≠ v → label u ≠ label v → p u v ≤ 7 / 24)
    (herror : ∀ u v, u ≠ v → |est u v - p u v| < 1 / 64) :
    ∀ v, (v = a ∨ (59 / 192 : ℝ) < est a v) ↔ label v = label a := by
  intro v
  by_cases hva : v = a
  · simp [hva]
  · have hav : a ≠ v := Ne.symm hva
    have ht := threshold_separation (p a v) (est a v) (label a = label v)
      (hwithin a v hav) (hcross a v hav) (herror a v hav)
    simpa [hva, eq_comm] using ht

theorem rational_gap_constants :
    (31 / 96 : ℝ) - 7 / 24 = 1 / 32 ∧
    ((31 / 96 : ℝ) + 7 / 24) / 2 = 59 / 192 ∧
    2 * (1 / 64 : ℝ) ^ 2 = 1 / 2048 := by norm_num

end
end SplitCollapse
