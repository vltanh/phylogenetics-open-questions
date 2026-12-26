module

public import GuideDuration.Mixture
public import GuideDuration.Modal
public import GuideDuration.Moments

public section

namespace GuideDuration

open Finset Choice

private lemma centered_gap_sum (p : Law) (hp : IsLaw p) (i : Choice) :
    ∑ x, p x * centeredGap p i x = 0 := by
  simp [centeredGap, mul_add, mul_sub, mul_ite, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, hp.2]

private lemma gap_total (p : Law) (i : Choice) (h n : ℕ) (path : Fin (h+n) → Choice) :
    retained h n path (centeredGap p i) =
      (frequency (burn := h) (samples := n) path i : ℚ) -
      frequency (burn := h) (samples := n) path best + n * (p best - p i) := by
  unfold retained centeredGap
  rw [sum_add_distrib, sum_sub_distrib, ← sum_filter, ← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin]
  rfl

private lemma gap_square (p : Law) (i : Choice) (h n : ℕ) (path : Fin (h+n) → Choice)
    (hi : p i < p best)
    (modal : frequency (burn := h) (samples := n) path best ≤
      frequency (burn := h) (samples := n) path i) :
    (n : ℚ)^2 * (p best - p i) ≤ (retained h n path (centeredGap p i))^2 / (p best - p i) := by
  have d := sub_pos.mpr hi
  rw [le_div_iff₀ d, mul_assoc, ← sq, ← mul_pow, gap_total]
  apply pow_le_pow_left₀ (by positivity)
  exact le_add_of_nonneg_left (sub_nonneg.mpr (Nat.cast_le.mpr modal))

private lemma gap_energy (p : Law) (hw : p worst < p best) (hg : p guide < p best)
    (h n : ℕ) (path : Fin (h+n) → Choice) (i : Choice)
    (modal : frequency (burn := h) (samples := n) path best ≤
      frequency (burn := h) (samples := n) path i) :
    (n : ℚ)^2 * (p best - p i) ≤
      (retained h n path (centeredGap p worst))^2 / (p best - p worst) +
      (retained h n path (centeredGap p guide))^2 / (p best - p guide) := by
  have pos := sub_pos.mpr hw
  have pos' := sub_pos.mpr hg
  cases i with
  | worst => exact le_add_of_le_of_nonneg (gap_square p worst h n path hw modal) (by positivity)
  | guide => exact le_add_of_nonneg_of_le (by positivity) (gap_square p guide h n path hg modal)
  | best => rw [sub_self, mul_zero]; positivity

private lemma marginal_bound (p : Law) (hp : IsLaw p) (r : ℚ) (lo : 0 ≤ r) (hi : r ≤ 1)
    (h n : ℕ) :
    ∑ path, historyWeight p r path * retained h n path (momentScore p) ≤ n * momentBound p := by
  unfold retained
  simp only [mul_sum]
  rw [sum_comm]
  apply le_trans (b := ∑ _ : Fin n, momentBound p) _ (by simp)
  refine sum_le_sum fun i _ => ?_
  rw [history_marginal p hp r _ _ (momentScore p)]
  have upper := le_max_left (momentScore p worst) (∑ x, p x * momentScore p x)
  have lower := le_max_right (momentScore p worst) (∑ x, p x * momentScore p x)
  have d : 0 ≤ (1-r)^(h+i.val+1) := pow_nonneg (by linarith) _
  have e : (1-r)^(h+i.val+1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  unfold momentBound
  dsimp
  nlinarith only [mul_le_mul_of_nonneg_left upper d,
    mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr e)]

private lemma combined_moment (p : Law) (hp : IsLaw p) (hw : p worst < p best)
    (hg : p guide < p best) (h n : ℕ) (r : ℚ) (lo : 0 ≤ r) (hi : r ≤ 1) :
    r * ∑ path, historyWeight p r path *
      ((retained h n path (centeredGap p worst))^2 / (p best - p worst) +
       (retained h n path (centeredGap p guide))^2 / (p best - p guide)) ≤
      (2-r) * ∑ path, historyWeight p r path * retained h n path (momentScore p) := by
  have moment (i : Choice) (hi' : p i < p best) :=
    div_le_div_of_nonneg_right
      (retained_second_moment p (centeredGap p i) hp (centered_gap_sum p hp i) r lo hi h n)
      (sub_nonneg.mpr hi'.le)
  have split (path : Fin (h+n) → Choice) :
      retained h n path (momentScore p) =
        retained h n path (fun x => (centeredGap p worst x)^2) / (p best - p worst) +
        retained h n path (fun x => (centeredGap p guide x)^2) / (p best - p guide) := by
    simp only [retained, momentScore, sum_add_distrib, sum_div]
  simp only [split, mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div]
  exact add_le_add (moment worst hw) (moment guide hg)

theorem modal_regret_upper (p : Law) (hp : IsLaw p) (hw : p worst < p best)
    (hg : p guide < p best) (h n : ℕ) (hn : 0 < n) (r : ℚ) (lo : 0 < r) (hi : r ≤ 1)
    (pick : (Fin (h+n) → Choice) → Choice)
    (modal : ∀ path, frequency (burn := h) (samples := n) path best ≤
      frequency (burn := h) (samples := n) path (pick path)) :
    ∑ path, historyWeight p r path * (p best - p (pick path)) ≤
      (2-r) * momentBound p / (n*r) := by
  have one : (0 : ℚ) < n := by positivity
  have cross := sum_le_sum (s := univ) fun path _ =>
    mul_le_mul_of_nonneg_left (gap_energy p hw hg h n path (pick path) (modal path))
      (history_nonneg p hp r lo.le hi path)
  have ub := (mul_le_mul_of_nonneg_left cross lo.le).trans
    ((combined_moment p hp hw hg h n r lo.le hi).trans
      (mul_le_mul_of_nonneg_left (marginal_bound p hp r lo.le hi h n) (by linarith)))
  rw [le_div_iff₀ (by positivity : 0 < (n : ℚ)*r), ← mul_le_mul_iff_right₀ one]
  convert ub using 1
  · rw [mul_sum, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · ring

end GuideDuration
