module
public import GroupElimination.Rigidity
import all GroupElimination.Rigidity
import Mathlib.Tactic

@[expose] public noncomputable section
namespace GroupElimination

private theorem pair_factor {W : Weights} {i j : ℕ} (h : RootTest W 2 i j) :
    weight W (2+i) j * clade W 2 i + weight W i (2+j) * clade W 2 j =
      (scale W (i+j) * clade W 2 (i+j) - weight W 2 (i+j)) /
        scale W (i+j-2) * weight W i j := by
  unfold RootTest split at h
  rw [show 2+(i+j)-2 = i+j by omega, show 2+i+j-2 = i+j by omega,
      show i+(2+j)-2 = i+j by omega] at h
  field_simp [(scale_pos W (i+j)).ne', (scale_pos W (i+j-2)).ne'] at h ⊢
  linarith only [h]

theorem pair_contrast_of_tests {W : Weights} {i j : ℕ} (hi : 0 < i)
    (h : RootTest W 2 i j) (g : RootTest W 2 1 (i+j-1)) :
    PairContrast W i j := by
  have r := pair_factor g
  rw [show 1+(i+j-1)=i+j by omega] at r
  unfold PairContrast
  rw [pair_factor h, show 3 = 2+1 by rfl, r]
  ring

theorem pair_root_of_patterns (W : Weights) {n i j : ℕ}
    (h : ∀ t, leaves t ≤ n → joint W 2 t = clade W 2 (leaves t) * mass W t)
    (hi : 0 < i) (hj : 0 < j) (bound : i+j ≤ n) : RootTest W 2 i j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simpa [RootTest, joint, leaves, mass] using h (.fork (.block i) (.block j)) bound

theorem pair_contrast_of_patterns (W : Weights) {n i j : ℕ}
    (h : ∀ t, leaves t ≤ n → joint W 2 t = clade W 2 (leaves t) * mass W t)
    (hi : 0 < i) (hj : 0 < j) (bound : i+j ≤ n) : PairContrast W i j :=
  pair_contrast_of_tests hi (pair_root_of_patterns W h hi hj bound)
    (pair_root_of_patterns W h (by decide) (by omega) (by omega))

private theorem pair_edge {U V : Weights} (k : ℕ)
    (agree : ∀ i j, i+j < k+4 → U.q i j = V.q i j)
    (hu : PairContrast U 2 (k+2)) (hv : PairContrast V 2 (k+2)) :
    U.q 0 (k+4) = V.q 0 (k+4) := by
  have reduce (W : Weights) (h : PairContrast W 2 (k+2)) :
      (W.q 3 (k+1) * clade W 2 2 + W.q 1 (k+3) * clade W 2 (k+2)) * W.q 0 (k+2) =
      (W.q 2 (k+2) * clade W 2 1 + W.q 0 (k+4) * clade W 2 (k+3)) * W.q 1 (k+1) := by
    simpa only [PairContrast, weight, show 2+(k+2)=k+4 by omega,
      show 2+(k+3)=k+5 by omega, Nat.reduceAdd, Nat.reduceSub, Nat.succ_sub_one] using h
  have ct (j : ℕ) (hj : j ≤ k+3) : clade U 2 j = clade V 2 j :=
    clade_agree agree (by decide) j (by omega)
  have eu := reduce U hu
  have ev := reduce V hv
  rw [ct 2 (by omega), ct (k+2) (by omega), ct 1 (by omega), ct (k+3) le_rfl,
      agree 0 (k+2) (by omega), agree 1 (k+1) (by omega)] at eu
  let δ := U.q 0 (k+4) - V.q 0 (k+4)
  have d₁ : U.q 1 (k+3) - V.q 1 (k+3) = -δ := by
    dsimp [δ]
    linarith only [U.pascal 0 (k+3), V.pascal 0 (k+3), agree 0 (k+3) (by omega)]
  have d₂ : U.q 2 (k+2) - V.q 2 (k+2) = δ := by
    linarith only [U.pascal 1 (k+2), V.pascal 1 (k+2), agree 1 (k+2) (by omega), d₁]
  have d₃ : U.q 3 (k+1) - V.q 3 (k+1) = -δ := by
    linarith only [U.pascal 2 (k+1), V.pascal 2 (k+1), agree 2 (k+1) (by omega), d₂]
  have prod : δ * ((clade V 2 2 + clade V 2 (k+2)) * V.q 0 (k+2) +
      (clade V 2 1 + clade V 2 (k+3)) * V.q 1 (k+1)) = 0 := by
    dsimp [δ] at *
    linear_combination ev - eu + (clade V 2 2 * V.q 0 (k+2)) * d₃ +
      (clade V 2 (k+2) * V.q 0 (k+2)) * d₁ - (clade V 2 1 * V.q 1 (k+1)) * d₂
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right
    (add_pos_of_pos_of_nonneg
      (mul_pos (add_pos (clade_pos _ _ _) (clade_pos _ _ _)) (edge_pos _ _))
      (mul_nonneg (add_pos (clade_pos _ _ _) (clade_pos _ _ _)).le (V.nonneg _ _))).ne')

private theorem odd_edge {U V : Weights} (n : ℕ)
    (agree : ∀ i j, i+j<n → U.q i j = V.q i j) (odd : n % 2 = 1) :
    U.q 0 n = V.q 0 n := by
  have return_to_edge (i j : ℕ) (sum : i+j=n) (same : U.q i j = V.q i j) :
      U.q 0 n = V.q 0 n := by
    induction i generalizing j with
    | zero => simpa only [← sum, Nat.zero_add] using same
    | succ i ih =>
      apply ih (j+1) (by omega)
      linarith only [agree i j (by omega), U.pascal i j, V.pascal i j, same]
  let r := n / 2
  apply return_to_edge r (r+1) (by dsimp [r]; omega)
  linarith only [agree r r (by dsimp [r]; omega), U.pascal r r, V.pascal r r,
    U.symm r (r+1), V.symm r (r+1)]

/-- A common four-leaf weight and the indicated comparisons on even sizes determine
the splitting table up to total size `n+2`. The array indices start at zero. -/
theorem pair_rigid_prefix (U V : Weights) (n : ℕ) (same : U.q 1 1 = V.q 1 1)
    (hu : ∀ k, k+4 ≤ n → k % 2 = 0 → PairContrast U 2 (k+2))
    (hv : ∀ k, k+4 ≤ n → k % 2 = 0 → PairContrast V 2 (k+2)) :
    ∀ i j, i+j ≤ n → U.q i j = V.q i j := by
  have rows : ∀ m, m ≤ n → ∀ i j, i+j=m → U.q i j = V.q i j := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro bound
      have prev (i j : ℕ) (lt : i+j<m) := ih (i+j) lt (by omega) i j rfl
      apply propagate m prev
      match m with
      | 0 => rw [U.unit, V.unit]
      | 1 => rw [entry_0_1, entry_0_1]
      | 2 => rw [entry_0_2, entry_0_2, same]
      | 3 => rw [entry_0_3, entry_0_3, same]
      | k+4 =>
        by_cases hk : k % 2 = 0
        · exact pair_edge k prev (hu k bound hk) (hv k bound hk)
        · exact odd_edge _ prev (by omega)
  exact fun i j bound => rows (i+j) bound i j rfl

end GroupElimination
