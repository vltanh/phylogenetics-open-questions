module

public import GuideDuration.Lower
public import GuideDuration.Upper
public import GuideDuration.Risk

public section

namespace GuideDuration

open Finset Choice

theorem best_risk_difference (common blocks : ℕ) (hc : 0 < common)
    (p : Law) (hp : IsLaw p) (a : Alignment blocks) :
    realizedRisk common blocks p a - bestRisk common blocks p =
      (∑ j, (p best - p (a j))) / ((common + blocks : ℕ) : ℚ) := by
  unfold bestRisk realizedRisk
  rw [risk_block_sum _ _ hc p hp, risk_block_sum _ _ hc p hp,
    ← sub_div, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by unfold uniformAlignment; ring

private lemma regret_expansion (common blocks h n : ℕ) (hc : 0 < common)
    (p : Law) (hp : IsLaw p) (r : ℚ) (decode : Decoder h n blocks) :
    FullRisk common h n blocks p r decode - bestRisk common blocks p =
      (∑ j, ∑ path, historyWeight p r path * (p best - p (decode path j))) /
        ((common + blocks : ℕ) : ℚ) := by
  have eq : bestRisk common blocks p = ∑ path : Fin (h+n) → Choice,
      historyWeight p r path * bestRisk common blocks p := by
    rw [← sum_mul, history_sum p hp, one_mul]
  unfold FullRisk
  rw [eq, ← sum_sub_distrib, sum_comm (s := univ) (t := univ)
    (f := fun j path => historyWeight p r path * (p best - p (decode path j))), sum_div]
  refine sum_congr rfl fun path _ => ?_
  rw [← mul_sub, ← mul_sum, mul_div_assoc]
  exact congrArg (historyWeight p r path * ·)
    (best_risk_difference common blocks hc p hp (decode path))

/-- Uniform bounds over burn-in lengths and blockwise modal tie rules. -/
theorem regret_bounds (common blocks h n : ℕ) (hc : 0 < common) (hn : 0 < n)
    (p : Law) (hp : IsLaw p) (hw : p worst < p best) (hg : p guide < p best)
    (r : ℚ) (lo : 0 < r) (hi : r ≤ 1)
    (decode : Decoder h n blocks) (modal : ModalDecoder decode) :
    (blocks : ℚ) / ((common + blocks : ℕ) : ℚ) *
        ((p best - p worst) * (p worst * (1-r+r*p worst)^n)) ≤
      FullRisk common h n blocks p r decode - bestRisk common blocks p ∧
    FullRisk common h n blocks p r decode - bestRisk common blocks p ≤
      (blocks : ℚ) / ((common + blocks : ℕ) : ℚ) * ((2-r) * momentBound p / (n*r)) := by
  have lb := sum_le_sum (s := univ) fun j _ =>
    modal_regret_lower p hp hw.le hg.le h n hn r lo.le hi (fun path => decode path j)
      (fun path => modal path j worst)
  have ub := sum_le_sum (s := univ) fun j _ =>
    modal_regret_upper p hp hw hg h n hn r lo hi (fun path => decode path j)
      (fun path => modal path j best)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at lb ub
  rw [regret_expansion _ _ _ _ hc p hp]
  have pos : 0 < ((common + blocks : ℕ) : ℚ) := by positivity
  constructor <;> rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right pos]
  · exact lb
  · exact ub

theorem example_moment_bound : momentBound exampleLaw = 24/5 := by
  rw [momentBound, num]
  norm_num [momentScore, centeredGap, exampleLaw]

theorem finite_win (common blocks h n : ℕ) (hc : 0 < common) (hb : 0 < blocks) (hn : 0 < n)
    (r : ℚ) (lo : 0 < r) (hi : r ≤ 1) (enough : 16 * (2-r) < n*r)
    (decode : Decoder h n blocks) (modal : ModalDecoder decode) :
    FullRisk common h n blocks exampleLaw r decode < GuidedRisk common blocks exampleLaw := by
  have bound := (regret_bounds common blocks h n hc hn exampleLaw law_example
    (by norm_num [exampleLaw]) (by norm_num [exampleLaw]) r lo hi decode modal).2
  rw [example_moment_bound] at bound
  have gap : GuidedRisk common blocks exampleLaw - bestRisk common blocks exampleLaw =
      (blocks : ℚ) / ((common + blocks : ℕ) : ℚ) * (3/10) := by
    change realizedRisk common blocks exampleLaw (uniformAlignment blocks guide) - _ = _
    rw [best_risk_difference _ _ hc _ law_example]
    simp only [uniformAlignment, exampleLaw, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, div_mul_eq_mul_div]
    ring
  rw [← sub_lt_sub_iff_right (bestRisk common blocks exampleLaw), gap]
  apply bound.trans_lt
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [div_lt_iff₀ (by positivity : 0 < (n : ℚ)*r)]
  linarith

end GuideDuration
