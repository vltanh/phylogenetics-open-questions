module

public import LikelihoodFaces.Weights
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

universe uV uE uX uS

open scoped BigOperators

namespace LikelihoodFaces

variable {V : Type uV} {E : Type uE} {X : Type uX}
  [Fintype E] [DecidableEq E] [Fintype X]

/-- Conditional probability of the observed character after fixing the cut set. -/
noncomputable def vertexValue {r : ℕ} (G : ObservedGraph V E X) (χ : X → Fin r)
    (D : Finset E) : ℝ :=
  by classical exact if Compatible G χ D then (r : ℝ)⁻¹ ^ blocks G D else 0

/-- Uniform finite random-cluster likelihood. -/
noncomputable def likelihood {r : ℕ} (G : ObservedGraph V E X) (χ : X → Fin r)
    (q : E → ℝ) : ℝ :=
  ∑ D : Finset E, weight q D * vertexValue G χ D

/-- The maximum likelihood value. -/
noncomputable def optimum {r : ℕ} (G : ObservedGraph V E X) (χ : X → Fin r) : ℝ :=
  (r : ℝ)⁻¹ ^ minBlocks G χ

lemma inv_card_bounds {r : ℕ} (hr : 2 ≤ r) : 0 < (r : ℝ)⁻¹ ∧ (r : ℝ)⁻¹ < 1 := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hr)
  constructor
  · exact inv_pos.mpr (lt_trans zero_lt_one hr')
  · exact (inv_lt_one₀ (lt_trans zero_lt_one hr')).mpr hr'

lemma optimum_pos {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X) (χ : X → Fin r) :
    0 < optimum G χ := pow_pos (inv_card_bounds hr).1 _

lemma vertexValue_le {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X) (χ : X → Fin r)
    (D : Finset E) : vertexValue G χ D ≤ optimum G χ := by
  classical
  unfold vertexValue optimum
  split_ifs with hD
  · exact pow_le_pow_of_le_one (inv_card_bounds hr).1.le (inv_card_bounds hr).2.le
      (minBlocks_le G χ hD)
  · exact (pow_pos (inv_card_bounds hr).1 _).le

lemma vertexValue_eq_iff {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X) (χ : X → Fin r)
    (D : Finset E) :
    vertexValue G χ D = optimum G χ ↔ Compatible G χ D ∧ blocks G D = minBlocks G χ := by
  classical
  by_cases hD : Compatible G χ D
  · simp only [vertexValue, hD, ↓reduceIte, optimum, true_and]
    exact (pow_right_strictAnti₀ (inv_card_bounds hr).1 (inv_card_bounds hr).2).injective.eq_iff
  · simp only [vertexValue, hD, ↓reduceIte, false_and]
    exact iff_false_intro (ne_of_lt (optimum_pos hr G χ))

lemma likelihood_corner {r : ℕ} (G : ObservedGraph V E X) (χ : X → Fin r)
    (D : Finset E) : likelihood G χ (corner D) = vertexValue G χ D := by
  classical
  unfold likelihood
  rw [Finset.sum_eq_single D]
  · rw [weight_corner_self, one_mul]
  · intro C _ hC
    rw [weight_corner_other D C hC, zero_mul]
  · simp

/-- Exact decomposition of the loss from the optimum into nonnegative cut-wise losses. -/
theorem deficit_identity {r : ℕ} (G : ObservedGraph V E X) (χ : X → Fin r) (q : E → ℝ) :
    optimum G χ - likelihood G χ q =
      ∑ D : Finset E, weight q D * (optimum G χ - vertexValue G χ D) := by
  classical
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weights_sum, one_mul,
    likelihood]

lemma likelihood_le {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X) (χ : X → Fin r)
    {q : E → ℝ} (hq : InCube q) : likelihood G χ q ≤ optimum G χ := by
  have hnon : 0 ≤ optimum G χ - likelihood G χ q := by
    rw [deficit_identity]
    exact Finset.sum_nonneg (fun D _ => mul_nonneg (weight_nonneg hq D)
      (sub_nonneg.mpr (vertexValue_le hr G χ D)))
  linarith

lemma likelihood_eq_iff_support {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X)
    (χ : X → Fin r) {q : E → ℝ} (hq : InCube q) :
    likelihood G χ q = optimum G χ ↔
      ∀ D : Finset E, 0 < weight q D → Compatible G χ D ∧ blocks G D = minBlocks G χ := by
  classical
  constructor
  · intro heq D hD
    have hz : ∑ C : Finset E, weight q C * (optimum G χ - vertexValue G χ C) = 0 := by
      rw [← deficit_identity, heq, sub_self]
    have hzD : weight q D * (optimum G χ - vertexValue G χ D) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun C _ => mul_nonneg (weight_nonneg hq C)
        (sub_nonneg.mpr (vertexValue_le hr G χ C)))).mp hz D (Finset.mem_univ D)
    have heqD : vertexValue G χ D = optimum G χ := by
      have := (mul_eq_zero.mp hzD).resolve_left (ne_of_gt hD)
      linarith
    exact (vertexValue_eq_iff hr G χ D).mp heqD
  · intro hall
    have hz : optimum G χ - likelihood G χ q = 0 := by
      rw [deficit_identity]
      apply Finset.sum_eq_zero
      intro D _
      by_cases hD : 0 < weight q D
      · rw [(vertexValue_eq_iff hr G χ D).mpr (hall D hD), sub_self, mul_zero]
      · have hw : weight q D = 0 := le_antisymm (le_of_not_gt hD) (weight_nonneg hq D)
        rw [hw, zero_mul]
    linarith

/-- The two-endpoint criterion: a complete classification for every finite alphabet. -/
theorem maximizer_iff {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X)
    (χ : X → Fin r) {q : E → ℝ} (hq : InCube q) :
    likelihood G χ q = optimum G χ ↔
      Compatible G χ (forced q) ∧ blocks G (possible q) = minBlocks G χ := by
  rw [likelihood_eq_iff_support hr G χ hq]
  constructor
  · intro h
    have hD := h (forced q) ((weight_pos_iff hq _).mpr
      ⟨Finset.Subset.refl _, forced_subset_possible⟩)
    have hA := h (possible q) ((weight_pos_iff hq _).mpr
      ⟨forced_subset_possible, Finset.Subset.refl _⟩)
    exact ⟨hD.1, hA.2⟩
  · rintro ⟨hD, hA⟩ C hC
    obtain ⟨hDC, hCA⟩ := (weight_pos_iff hq C).mp hC
    have hc : Compatible G χ C := compatible_mono G χ hDC hD
    refine ⟨hc, Nat.le_antisymm ?_ (minBlocks_le G χ hc)⟩
    exact hA ▸ blocks_mono G hCA

/-- The claimed value really is attained at a cube corner. -/
theorem optimum_attained {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X) (χ : X → Fin r) :
    ∃ q : E → ℝ, InCube q ∧ likelihood G χ q = optimum G χ := by
  obtain ⟨D, hD, hk⟩ := minBlocks_attained G χ
  refine ⟨corner D, corner_inCube D, ?_⟩
  rw [likelihood_corner]
  exact (vertexValue_eq_iff hr G χ D).mpr ⟨hD, hk⟩

/-- The two tests characterize global maximizers, rather than just one chosen value. -/
theorem global_maximizer_iff {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X)
    (χ : X → Fin r) {q : E → ℝ} (hq : InCube q) :
    (∀ p : E → ℝ, InCube p → likelihood G χ p ≤ likelihood G χ q) ↔
      Compatible G χ (forced q) ∧ blocks G (possible q) = minBlocks G χ := by
  rw [← maximizer_iff hr G χ hq]
  constructor
  · intro h
    obtain ⟨p, hp, heq⟩ := optimum_attained hr G χ
    exact le_antisymm (likelihood_le hr G χ hq) (heq ▸ h p hp)
  · intro heq p hp
    rw [heq]
    exact likelihood_le hr G χ hp

/-- Exact failure certificate contributed by any one deletion pattern. -/
theorem deficit_ge_cut {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X)
    (χ : X → Fin r) {q : E → ℝ} (hq : InCube q) (D : Finset E) :
    weight q D * (optimum G χ - vertexValue G χ D) ≤ optimum G χ - likelihood G χ q := by
  classical
  rw [deficit_identity]
  exact Finset.single_le_sum (fun C _ => mul_nonneg (weight_nonneg hq C)
    (sub_nonneg.mpr (vertexValue_le hr G χ C))) (Finset.mem_univ D)

end LikelihoodFaces
