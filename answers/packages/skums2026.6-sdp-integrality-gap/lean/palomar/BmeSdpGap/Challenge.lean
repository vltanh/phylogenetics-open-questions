import BmeSdpGap.Defs

open scoped BigOperators

namespace BmeSdpGap

variable {V : Type*} {E : Type*}

theorem diagonal_level_sum (rooted : Bool) (d : ℕ) (hd : 1 ≤ d) :
    dyadic (2 * d) * (∑ k ∈ Finset.range (d + 1), beta rooted k) = 1 := by
  sorry

theorem row_level_sum (rooted : Bool) (d : ℕ) (hd : 1 ≤ d) :
    dyadic d * (∑ k ∈ Finset.range (d + 1), beta rooted k * dyadic k) =
      if rooted then 3 / 2 - dyadic d / 2 else 3 / 2 := by
  sorry

theorem mccormick_metric_lower_bound [Fintype V] (D Z : V → V → ℝ)
    (z : V → ℝ) (L : ℝ) (hL : 0 < L) (hV : 0 < Fintype.card V)
    (hdiag : ∀ i, D i i = 0) (hnonnegative : ∀ i j, 0 ≤ D i j)
    (hsym : ∀ i j, D i j = D j i)
    (htriangle : ∀ i j k, D i j ≤ D i k + D k j)
    (hweight : ∑ i, z i = 1) (hlower : ∀ i, L ≤ z i)
    (hmccormick : ∀ i j, i ≠ j → L * (z i + z j) - L ^ 2 ≤ Z i j) :
    L * total D / (2 * (Fintype.card V : ℝ)) ≤ score D Z := by
  sorry

theorem geometric_tail_ratio (k K : ℕ) (hk : 2 ≤ k) (hK : k ≤ K) :
    dyadic k / 2 * (∑ d ∈ Finset.Icc k K, (4 / 3 : ℝ) ^ d * dyadic d) ≤
      ∑ d ∈ Finset.Icc k K, (4 / 3 : ℝ) ^ d * dyadic (2 * d) := by
  sorry

theorem constant_block_psd (b : ℕ) (s u : ℝ) (hu : 0 ≤ u) (hs : u ≤ s) :
    PosSemidefinite (fun (i j : Fin b) => if i = j then s else u) := by
  sorry

theorem off_diag_monotone_step (k : ℕ) (p znext snext : ℝ)
    (hz : 0 ≤ znext) :
    dyadic (k + 1) * znext - snext ≤
      dyadic k * (dyadic k * p + znext) - (dyadic (2 * k) * p + snext) := by
  sorry

theorem quartet_opposite_weights (W : Fin 4 → Fin 4 → ℝ)
    (hsym : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0)
    (hrow : ∀ i, (∑ j, W i j) = 1) :
    W 0 1 = W 2 3 ∧ W 0 2 = W 1 3 ∧ W 0 3 = W 1 2 := by
  sorry

theorem balanced_cut_polynomial (x : ℝ) (hlow : 1 / 2 ≤ x) (hhigh : x ≤ 1) :
    1 / 2 ≤ 3 * x / 2 - x ^ 2 := by
  sorry

theorem additive_cut_bound [Fintype V] [DecidableEq V] [Fintype E]
    (W : V → V → ℝ) (split : E → Finset V) (length : E → ℝ)
    (hlen : ∀ e, 0 ≤ length e) (hcut : ∀ e, 1 / 2 ≤ cutMass W (split e)) :
    (∑ e, length e) ≤ ∑ e, 2 * length e * cutMass W (split e) := by
  sorry

end BmeSdpGap
