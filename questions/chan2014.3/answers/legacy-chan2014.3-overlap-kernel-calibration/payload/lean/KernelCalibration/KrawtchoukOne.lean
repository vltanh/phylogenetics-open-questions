import KernelCalibration.Defs

/-! Algebraic part of the weight-one Hamming-ball eigenvalue.
    Source-reviewed draft; no elaboration or kernel check has been run. -/

namespace KernelCalibration

open scoped BigOperators

private def oneSphere (m d : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (d + 1),
    (-1 : ℝ)^s * 3^(d-s) * (Nat.choose 1 s : ℝ) * (m.choose (d-s) : ℝ)

private theorem oneSphere_zero (m : ℕ) : oneSphere m 0 = 1 := by
  norm_num [oneSphere]

private theorem oneSphere_succ (m d : ℕ) :
    oneSphere m (d+1) =
      3^(d+1) * (m.choose (d+1) : ℝ) - 3^d * (m.choose d : ℝ) := by
  let f : ℕ → ℝ := fun s =>
    (-1 : ℝ)^s * 3^(d+1-s) * (Nat.choose 1 s : ℝ) * (m.choose (d+1-s) : ℝ)
  have hs : ({0,1} : Finset ℕ) ⊆ Finset.range (d+2) := by
    intro s h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp
  have hz : ∀ s ∈ Finset.range (d+2), s ∉ ({0,1} : Finset ℕ) → f s = 0 := by
    intro s hs hnot
    have hgt : 1 < s := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      omega
    simp [f, Nat.choose_eq_zero_of_lt hgt]
  have he : (∑ s ∈ Finset.range (d+2), f s) = ∑ s ∈ ({0,1} : Finset ℕ), f s :=
    (Finset.sum_subset hs hz).symm
  change (∑ s ∈ Finset.range (d+2), f s) = _
  rw [he]
  norm_num [f]
  ring

theorem krawtchouk_weight_one (k r : ℕ) :
    krawtchoukBall k r 1 = 3^r * ((k-1).choose r : ℝ) := by
  change (∑ d ∈ Finset.range (r+1), oneSphere (k-1) d) = _
  induction r with
  | zero => simp [oneSphere_zero]
  | succ r ih =>
      rw [Finset.sum_range_succ, ih, oneSphere_succ]
      ring

theorem krawtchouk_weight_one_pos (k r : ℕ) (hr : r < k) :
    0 < krawtchoukBall k r 1 := by
  rw [krawtchouk_weight_one]
  have hc : 0 < (k-1).choose r := Nat.choose_pos (by omega)
  exact mul_pos (pow_pos (by norm_num) _) (by exact_mod_cast hc)

end KernelCalibration
