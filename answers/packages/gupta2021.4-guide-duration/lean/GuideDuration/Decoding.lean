module

public import GuideDuration.Risk

public section

namespace GuideDuration

open Finset Choice

private lemma max_positive (f : Law) (hf : IsLaw f) (i : Choice) (hi : ∀ k, f k ≤ f i) :
    0 < f i := by
  by_contra! nonpos
  have bound := sum_nonpos (s := univ) fun k _ => (hi k).trans nonpos
  rw [hf.2] at bound
  exact not_le.mpr zero_lt_one bound

theorem score_optimal_iff (blocks : ℕ) (f : Law) (hf : IsLaw f) (a : Alignment blocks) :
    ScoreOptimal f a ↔ ∀ j i, f i ≤ f (a j) := by
  have score (i k : Choice) : scoreBlock f i ≤ scoreBlock f k ↔ f i ≤ f k := by
    rw [weighted_decoder_block_score f hf i, weighted_decoder_block_score f hf k]
    constructor <;> intro h <;> linarith
  constructor
  · intro opt j i
    obtain ⟨k, _, hk⟩ := exists_max_image univ f ⟨worst, mem_univ _⟩
    have mx : ∀ x, f x ≤ f k := fun x => hk x (mem_univ _)
    have better := opt.2 (fun _ => k) (fun _ => max_positive f hf k mx)
    by_contra! bad
    apply better.not_gt
    refine sum_lt_sum (fun l _ => (score _ _).mpr (mx (a l))) ⟨j, mem_univ _, ?_⟩
    exact lt_of_not_ge (fun h => bad.not_ge ((mx i).trans ((score _ _).mp h)))
  · intro modal
    refine ⟨fun j => max_positive f hf _ (modal j), fun b _ => ?_⟩
    exact sum_le_sum fun j _ => (score _ _).mpr (modal j (b j))

theorem score_decoder_iff (h n blocks : ℕ) (hn : 0 < n) (decode : Decoder h n blocks) :
    (∀ path, ScoreOptimal (empirical h n path) (decode path)) ↔ ModalDecoder decode := by
  simp only [score_optimal_iff _ _ (empirical_law hn _), empirical, ModalDecoder,
    div_le_div_iff_of_pos_right (by positivity : 0 < (n : ℚ)), Nat.cast_le]

private lemma mean_eval {I : Type} [Fintype I] (blocks : ℕ) (m : I → ℚ)
    (predict : I → Alignment blocks) (f : Law) :
    (∑ i, meanChoice blocks m predict i * f i) =
      (∑ x, m x * ∑ j, f (predict x j)) / blocks := by
  simp only [meanChoice, div_mul_eq_mul_div, ← sum_div, sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_assoc, ← mul_sum]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  simp

theorem mean_choice_law {I : Type} [Fintype I] (blocks : ℕ) (hb : 0 < blocks)
    (m : I → ℚ) (nonneg : ∀ x, 0 ≤ m x) (total : ∑ x, m x = 1)
    (predict : I → Alignment blocks) : IsLaw (meanChoice blocks m predict) := by
  constructor
  · intro i
    exact div_nonneg (sum_nonneg fun x _ => mul_nonneg (nonneg x)
      (sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl)) (by positivity)
  · simpa [← sum_mul, total, hb.ne'] using mean_eval blocks m predict (fun _ => 1)

theorem mixed_comparison {I : Type} [Fintype I] (common blocks : ℕ)
    (hc : 0 < common) (hb : 0 < blocks) (p : Law) (hp : IsLaw p)
    (m : I → ℚ) (nonneg : ∀ x, 0 ≤ m x) (total : ∑ x, m x = 1)
    (predict : I → Alignment blocks) :
    (∑ x, m x * realizedRisk common blocks p (predict x)) - GuidedRisk common blocks p =
      (blocks : ℚ) / ((common + blocks : ℕ) : ℚ) *
        ((p guide - p worst) * meanChoice blocks m predict worst -
          (p best - p guide) * meanChoice blocks m predict best) := by
  rw [← comparison_formula common blocks p _ (mean_choice_law blocks hb m nonneg total predict)]
  unfold riskDifference
  dsimp only
  congr 1
  rw [mean_eval]
  simp only [realizedRisk, risk_block_sum common blocks hc p hp, uniformAlignment,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  simp only [← mul_div_assoc, ← sum_div]
  have : 0 < (blocks : ℚ) := by positivity
  field_simp
  rw [← mul_sum]
  ring

end GuideDuration
