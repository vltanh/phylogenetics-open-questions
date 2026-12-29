import CombFitch.Defs

namespace CombFitch
open FitchState
open scoped BigOperators

theorem pathProduct_exp («λ» : ℝ) (t : ℕ → ℝ) (n : ℕ) :
    pathProduct (fun j => Real.exp (-«λ» * t j)) n =
      Real.exp (-«λ» * ∑ j ∈ Finset.range n, t j) := by
  induction n with
  | zero => simp [pathProduct]
  | succ n ih =>
      rw [pathProduct, ih, ← Real.exp_add, Finset.sum_range_succ]
      congr 1
      ring

theorem merge_pushforward (p q : Law) (s : FitchState) :
    merge p q s = pushforward p q s := by
  cases s <;> simp [merge, pushforward, states, fitch] <;> ring

theorem merge_total (p q : Law) : total (merge p q) = total p * total q := by
  simp only [total, merge]
  ring

theorem edge_total (a : ℝ) (p : Law) : total (edgeLaw a p) = total p := by
  simp only [total, edgeLaw, flip]
  ring

theorem edge_bias (a : ℝ) (p : Law) : bias (edgeLaw a p) = a * bias p := by
  simp only [bias, edgeLaw, flip]
  ring

theorem edge_ambiguity (a : ℝ) (p : Law) : ambiguity (edgeLaw a p) = ambiguity p := by
  simp only [ambiguity, edgeLaw, flip]
  ring

theorem merge_leaf_bias (p : Law) (x : ℝ) :
    bias (merge p (leafLaw x)) = (bias p + x * (total p + ambiguity p)) / 2 := by
  simp only [bias, total, ambiguity, merge, leafLaw]
  ring

theorem merge_leaf_ambiguity (p : Law) (x : ℝ) :
    ambiguity (merge p (leafLaw x)) = (total p - ambiguity p - x * bias p) / 2 := by
  simp only [bias, total, ambiguity, merge, leafLaw]
  ring

theorem accuracy_bias (p : Law) (hp : total p = 1) :
    accuracy p = (1 + bias p) / 2 := by
  simp only [total] at hp
  simp only [accuracy, bias]
  linarith

theorem collapsed_total (x : ℝ) (n : ℕ) : total (collapsedLaw x n) = 1 := by
  induction n with
  | zero => simp [collapsedLaw, total, leafLaw] <;> ring
  | succ n ih =>
      rw [collapsedLaw, merge_total, ih]
      simp [total, leafLaw] <;> ring

theorem comb_total (a : ℕ → ℝ) (n : ℕ) : total (combLaw a n) = 1 := by
  induction n with
  | zero => simp [combLaw, pureYes, total]
  | succ n ih =>
      rw [combLaw, merge_total, edge_total, ih]
      simp [total, leafLaw] <;> ring

theorem comb_bias_step (a : ℕ → ℝ) (n : ℕ) :
    bias (combLaw a (n + 1)) =
      (a n * bias (combLaw a n) + pathProduct a (n + 1) *
        (1 + ambiguity (combLaw a n))) / 2 := by
  rw [combLaw, merge_leaf_bias, edge_bias, edge_total, edge_ambiguity, comb_total]

theorem comb_ambiguity_step (a : ℕ → ℝ) (n : ℕ) :
    ambiguity (combLaw a (n + 1)) =
      (1 - ambiguity (combLaw a n) - pathProduct a (n + 1) * a n *
        bias (combLaw a n)) / 2 := by
  rw [combLaw, merge_leaf_ambiguity, edge_total, edge_ambiguity, edge_bias, comb_total]
  ring

/-- Zhang et al. (2010), Eq. (19), derived here from the literal finite-state law. -/
theorem comb_two_step (a : ℕ → ℝ) (n : ℕ) :
    bias (combLaw a (n + 2)) = pathProduct a (n + 2) +
      a (n + 1) * a n * factor (pathProduct a (n + 1)) * bias (combLaw a n) := by
  rw [show n + 2 = (n + 1) + 1 by omega, comb_bias_step,
      comb_bias_step, comb_ambiguity_step]
  simp only [pathProduct, factor]
  ring

theorem comb_factorization (a : ℕ → ℝ) (n : ℕ) :
    bias (combLaw a n) = pathProduct a n * gain (selected a n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp [combLaw, pureYes, bias, pathProduct, selected, gain]
      | succ n =>
          cases n with
          | zero => simp [combLaw, pureYes, bias, edgeLaw, leafLaw, merge, flip,
                          pathProduct, selected, gain]; ring
          | succ k =>
              have hk := ih k (by omega)
              rw [show k + 1 + 1 = k + 2 by omega, comb_two_step, hk]
              simp only [selected, gain, pathProduct]
              ring

theorem comb_accuracy (a : ℕ → ℝ) (n : ℕ) :
    accuracy (combLaw a n) = (1 + pathProduct a n * gain (selected a n)) / 2 := by
  rw [accuracy_bias _ (comb_total a n), comb_factorization]

theorem collapsed_two_step (x : ℝ) (n : ℕ) :
    bias (collapsedLaw x (n + 2)) = x + factor x * bias (collapsedLaw x n) := by
  change bias (merge (merge (collapsedLaw x n) (leafLaw x)) (leafLaw x)) = _
  rw [merge_leaf_bias, merge_leaf_bias, merge_leaf_ambiguity, merge_total]
  simp only [collapsed_total]
  simp only [total, leafLaw]
  simp only [factor]
  ring

theorem collapsed_geometric (x : ℝ) (n : ℕ) :
    bias (collapsedLaw x n) = x * geometric (factor x) (n / 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp [collapsedLaw, bias, leafLaw, geometric]; ring
      | succ n =>
          cases n with
          | zero => simp [collapsedLaw, bias, leafLaw, merge, geometric]; ring
          | succ k =>
              have hk := ih k (by omega)
              have hd : (k + 2) / 2 = k / 2 + 1 := by omega
              rw [show k + 1 + 1 = k + 2 by omega, collapsed_two_step, hk, hd, geometric]
              ring

theorem geometric_mul (q : ℝ) (m : ℕ) :
    (1 - q) * geometric q m = 1 - q ^ (m + 1) := by
  induction m with
  | zero => simp [geometric]
  | succ m ih =>
      calc
        (1 - q) * geometric q (m + 1) =
            (1 - q) + q * ((1 - q) * geometric q m) := by
              rw [geometric]
              ring
        _ = (1 - q) + q * (1 - q ^ (m + 1)) := by rw [ih]
        _ = 1 - q ^ (m + 1 + 1) := by rw [pow_succ]; ring

theorem geometric_closed (x : ℝ) (m : ℕ) :
    geometric (factor x) m = 4 / (3 + x ^ 2) * (1 - factor x ^ (m + 1)) := by
  have h := geometric_mul (factor x) m
  have hd : 3 + x ^ 2 ≠ 0 := by nlinarith [sq_nonneg x]
  field_simp [hd]
  dsimp [factor] at h ⊢
  nlinarith [h]

theorem gain_replicate (x : ℝ) (m : ℕ) :
    gain (List.replicate m x) = geometric (factor x) m := by
  induction m with
  | zero => simp [gain, geometric]
  | succ m ih => simp [List.replicate_succ, gain, geometric, ih]

theorem collapsed_accuracy_closed (x : ℝ) (n : ℕ) :
    accuracy (collapsedLaw x n) =
      1 / 2 + 2 * x / (3 + x ^ 2) * (1 - factor x ^ (n / 2 + 1)) := by
  rw [accuracy_bias _ (collapsed_total x n), collapsed_geometric, geometric_closed]
  ring

theorem exact_error (x : ℝ) (n : ℕ) :
    (1 / 2 + 2 * x / 3) - accuracy (collapsedLaw x n) =
      2 * x * (x ^ 2 + 3 * factor x ^ (n / 2 + 1)) / (3 * (3 + x ^ 2)) := by
  rw [collapsed_accuracy_closed]
  have hd : 3 + x ^ 2 ≠ 0 := by nlinarith [sq_nonneg x]
  field_simp [hd]
  ring

theorem hard_star_three_gap (x : ℝ) :
    accuracy (starThreeLaw x) - accuracy (collapsedLaw x 2) = x * (1 - x ^ 2) / 8 := by
  simp [starThreeLaw, majorityThree, binaryStates, accuracy, collapsedLaw,
        merge, leafLaw]
  ring

theorem hard_star_three_strict (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    accuracy (collapsedLaw x 2) < accuracy (starThreeLaw x) := by
  have hxx : x ^ 2 < 1 := by nlinarith [mul_pos hx (sub_pos.mpr hx1)]
  have hpos : 0 < x * (1 - x ^ 2) / 8 := by positivity
  linarith [hard_star_three_gap x]

theorem binary_resolution_gap (x : ℝ) :
    accuracy (balancedFourLaw x) - accuracy (collapsedLaw x 3) =
      x * (1 - x ^ 2) / 8 := by
  simp [balancedFourLaw, accuracy, collapsedLaw, merge, leafLaw]
  ring

end CombFitch
