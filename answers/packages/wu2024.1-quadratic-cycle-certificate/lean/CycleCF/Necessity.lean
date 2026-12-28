import CycleCF.Basic

noncomputable section
open scoped BigOperators
namespace CycleCF

theorem quadratic_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (h : Matches n D g z) : Quadratic n D := by
  constructor
  · intro i j k hij hjk hk
    rw [h.hybrid i j k hij hjk hk]
    exact hybrid_sum g z i j k
  · intro i j k hij hjk hk
    rw [h.hybrid i j k hij hjk hk, hybrid_left, left_of_matches h hij (by omega)]
  · intro i j k hij hjk hk
    rw [h.hybrid i j k hij hjk hk, hybrid_right,
      right_of_matches h (by omega) hjk hk]
  · intro i j k l hij hjk hkl hl
    rw [h.tree i j k l hij hjk hkl hl]
    exact tree_sum z j k
  · intro i j k l hij hjk hkl hl
    rw [h.tree i j k l hij hjk hkl hl]
    rfl
  · intro i j k l hij hjk hkl hl
    rw [h.tree i j k l hij hjk hkl hl,
      left_of_matches h hjk (by omega), right_of_matches h (by omega) hjk (by omega)]
    dsimp [treeMap]
    ring
  · intro i j hij hj
    rw [left_of_matches h (by omega) (by omega), left_of_matches h hij (by omega),
      ell_of_matches h hj, gap_of_matches h (by omega) hj, path_step_right z hij.le]
    ring
  · intro i j hi hij hj
    rw [right_of_matches h hi (by omega) hj, right_of_matches h (by omega) hij hj,
      rho_of_matches h hi (by omega), gap_of_matches h hi (by omega), path_step_left z (by omega)]
    ring
  · intro i j hi hin hj hjn
    rw [ell_of_matches h hin, ell_of_matches h hjn,
      rho_of_matches h hi (by omega), rho_of_matches h hj (by omega)]
    ring

theorem endpoint_slack {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) :
    ell n D 0 < g ∧ rho D (n + 1) < 1 - g := by
  rw [ell_of_matches h (Nat.zero_le n), rho_of_matches h (by omega) (by omega)]
  have h0 := mul_pos hl.1 (hl.2.2 0 (by omega)).1
  have h1 := mul_pos (sub_pos.mpr hl.2.1) (hl.2.2 (n + 1) (by omega)).1
  constructor <;> nlinarith

theorem bounds_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) : Bounds n D := by
  constructor
  · rw [ell_of_matches h (Nat.zero_le n)]
    exact mul_nonneg hl.1.le (sub_nonneg.mpr (hl.2.2 0 (by omega)).2)
  · rw [rho_of_matches h (by omega) (by omega)]
    exact mul_nonneg (sub_nonneg.mpr hl.2.1.le)
      (sub_nonneg.mpr (hl.2.2 (n + 1) (by omega)).2)
  · intro i hi hin
    rw [ell_of_matches h hin, rho_of_matches h hi (by omega), gap_of_matches h hi hin]
    have hz := hl.2.2 i (by omega)
    exact ⟨mul_nonneg hl.1.le (sub_nonneg.mpr hz.2),
      mul_nonneg (sub_nonneg.mpr hl.2.1.le) (sub_nonneg.mpr hz.2), by linarith⟩

theorem branch_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) :
    (∃ p, Anchor n D p) ∨ Collapsed n D := by
  by_cases hz : ∀ i, 1 ≤ i → i ≤ n → z i = 1
  · right
    constructor
    · intro i hi hin
      rw [ell_of_matches h hin, rho_of_matches h hi (by omega), hz i hi hin]
      simp
    · have he := endpoint_slack hl h
      linarith
  · push_neg at hz
    obtain ⟨p, hp, hpn, hpz⟩ := hz
    have hzp := hl.2.2 p (by omega)
    have hd : 0 < 1 - z p := by
      have : z p < 1 := lt_of_le_of_ne hzp.2 hpz
      linarith
    have he := endpoint_slack hl h
    left
    refine ⟨p, hp, hpn, ?_, ?_, ?_, ?_⟩
    · rw [ell_of_matches h hpn]
      exact mul_pos hl.1 hd
    · rw [rho_of_matches h hp (by omega)]
      exact mul_pos (sub_pos.mpr hl.2.1) hd
    · rw [gap_of_matches h hp hpn, ell_of_matches h hpn]
      have := mul_lt_mul_of_pos_left he.1 hd
      nlinarith
    · rw [gap_of_matches h hp hpn, rho_of_matches h hp (by omega)]
      have := mul_lt_mul_of_pos_left he.2 hd
      nlinarith

theorem certificate_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) : Certificate n D :=
  ⟨quadratic_of_matches h, bounds_of_matches hl h, branch_of_matches hl h⟩

end CycleCF
