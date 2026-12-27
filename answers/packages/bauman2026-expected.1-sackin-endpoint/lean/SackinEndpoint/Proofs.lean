import SackinEndpoint.Defs

open scoped BigOperators
namespace SackinEndpoint

private theorem majorAt_child (t : OccupiedTree) (j : ℕ) :
    majorAt (majorChild t) j = majorAt t (j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [majorAt, ih]

private theorem majorAt_vacant (j : ℕ) : majorAt OccupiedTree.vacant j = .vacant := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [majorAt, ih, majorChild]

private def contribution (t : OccupiedTree) (j : ℕ) : ℕ :=
  size (majorAt t (j + 1)) +
    (size (minorChild (majorAt t j)) + internalLength (minorChild (majorAt t j)))

private theorem sum_contributions (n : ℕ) (t : OccupiedTree) (hn : size t ≤ n) :
    (∑ j ∈ Finset.range n, contribution t j) = internalLength t := by
  induction n generalizing t with
  | zero =>
    cases t with
    | vacant => simp [internalLength]
    | occupied small large => simp only [size] at hn; omega
  | succ n ih =>
    cases t with
    | vacant => simp [contribution, majorAt_vacant, size, minorChild, internalLength]
    | occupied small large =>
      have hlarge : size large ≤ n := by simp only [size] at hn; omega
      have hshift (j : ℕ) :
          contribution (.occupied small large) (j + 1) = contribution large j := by
        simp only [contribution, ← majorAt_child, majorChild]
      rw [Finset.sum_range_succ', show (∑ j ∈ Finset.range n,
        contribution (.occupied small large) (j + 1)) =
          ∑ j ∈ Finset.range n, contribution large j from Finset.sum_congr rfl fun j _ => hshift j,
        ih large hlarge]
      simp only [contribution, majorAt, majorChild, minorChild, internalLength]
      omega

theorem external_completion_identity (t : OccupiedTree) :
    sackin t = internalLength t + 2 * size t := by
  induction t with
  | vacant => rfl
  | occupied small large hs hl =>
    simp only [sackin, internalLength, size, hs, hl]
    omega

theorem major_path_decomposition (t : OccupiedTree) :
    internalLength t =
      (∑ j ∈ Finset.range (size t), size (majorAt t (j + 1))) +
      ∑ j ∈ Finset.range (size t),
        (size (minorChild (majorAt t j)) + internalLength (minorChild (majorAt t j))) := by
  rw [← sum_contributions (size t) t le_rfl]
  unfold contribution
  rw [Finset.sum_add_distrib]

theorem drift_trajectory_bound (m τ : ℕ) (q C : ℝ)
    (hq : q ∈ Set.Icc 0 1) (hC : 0 ≤ C) (hτ : τ ≤ m)
    (M : ℕ → ℕ) (ξ : ℕ → ℝ) (h0 : M 0 = m)
    (absorb : ∀ j, τ ≤ j → M j = 0)
    (transition : ∀ j, j < τ →
      (M (j + 1) : ℝ) = q * ((M j : ℝ) - 1) + ξ (j + 1))
    (partialBound : ∀ k, k ≤ m → |∑ i ∈ Finset.range k, ξ (i + 1)| ≤ C) :
    ∀ j, j ≤ m → |(M j : ℝ) - max (drift m q j) 0| ≤ 2 * C := by
  let Z (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, ξ (i + 1)
  let D (j : ℕ) : ℝ := (M j : ℝ) - drift m q j
  have centered (j : ℕ) (hj : j ≤ τ) : |D j - Z j| ≤ C := by
    induction j with
    | zero => simpa [D, Z, h0, drift] using hC
    | succ j ih =>
      have hprev : |D j - Z j| ≤ C := ih (by omega)
      have hsum : |Z j| ≤ C := partialBound j (by omega)
      have hstep : D (j + 1) - Z (j + 1) = q * (D j - Z j) - (1 - q) * Z j := by
        simp only [D, Z, drift, Finset.sum_range_succ (f := fun i => ξ (i + 1)),
          transition j (by omega)]
        ring
      calc
        |D (j + 1) - Z (j + 1)| = |q * (D j - Z j) - (1 - q) * Z j| := by rw [hstep]
        _ ≤ |q * (D j - Z j)| + |(1 - q) * Z j| := abs_sub _ _
        _ = q * |D j - Z j| + (1 - q) * |Z j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hq.1, abs_of_nonneg (sub_nonneg.mpr hq.2)]
        _ ≤ q * C + (1 - q) * C := add_le_add
          (mul_le_mul_of_nonneg_left hprev hq.1)
          (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hq.2))
        _ = C := by ring
  have before_stop (j : ℕ) (hj : j ≤ τ) :
      |(M j : ℝ) - max (drift m q j) 0| ≤ 2 * C := by
    have hD : |D j| ≤ 2 * C := by
      calc
        |D j| = |(D j - Z j) + Z j| := by ring_nf
        _ ≤ |D j - Z j| + |Z j| := abs_add_le _ _
        _ ≤ C + C := add_le_add (centered j hj) (partialBound j (by omega))
        _ = 2 * C := by ring
    by_cases hnonneg : 0 ≤ drift m q j
    · rwa [max_eq_left hnonneg]
    · rw [max_eq_right (le_of_not_ge hnonneg), sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
      exact le_trans (by dsimp [D]; exact le_trans (by linarith) (le_abs_self _)) hD
  have clipped_step (j : ℕ) : max (drift m q (j + 1)) 0 ≤ max (drift m q j) 0 := by
    apply max_le
    · rw [drift]
      calc
        q * (drift m q j - 1) ≤ q * max (drift m q j) 0 := by
          apply mul_le_mul_of_nonneg_left _ hq.1
          have := le_max_left (drift m q j) 0
          linarith
        _ ≤ 1 * max (drift m q j) 0 := mul_le_mul_of_nonneg_right hq.2 (le_max_right _ _)
        _ = _ := one_mul _
    · exact le_max_right _ _
  intro j _
  by_cases ht : j ≤ τ
  · exact before_stop j ht
  · have hpost : τ ≤ j := by omega
    have hjτ : max (drift m q j) 0 ≤ max (drift m q τ) 0 :=
      (antitone_nat_of_succ_le (f := fun k => max (drift m q k) 0) clipped_step) hpost
    have hτbound := before_stop τ le_rfl
    rw [absorb τ le_rfl, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (le_max_right _ _)] at hτbound
    rw [absorb j hpost, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (le_max_right _ _)]
    exact hjτ.trans hτbound

end SackinEndpoint
