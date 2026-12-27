import SubdivisionClosure.Defs

namespace SubdivisionClosure

open Kernel

@[simp] theorem spectral_det (p t : ℝ) : (spectral p t).det = t := by
  simp [spectral, Kernel.det]
  ring

theorem stationary_iff_spectral (p : ℝ) (A : Kernel) :
    Kernel.Stationary p A ↔ A = spectral p A.det := by
  constructor
  · intro h
    unfold Kernel.Stationary at h
    ext <;> simp [spectral, Kernel.det] <;> nlinarith
  · intro h
    rw [h]
    unfold Kernel.Stationary spectral
    ring

@[simp] theorem spectral_one (p : ℝ) : spectral p 1 = Kernel.ident := by
  ext <;> simp [spectral, Kernel.ident]

theorem spectral_mul (p s t : ℝ) :
    (spectral p s).mul (spectral p t) = spectral p (s * t) := by
  ext <;> simp [spectral, Kernel.mul] <;> ring

theorem spectral_power (p t : ℝ) (n : ℕ) :
    (spectral p t).power n = spectral p (t ^ n) := by
  induction n with
  | zero => simp [Kernel.power]
  | succ n ih => simp only [Kernel.power, ih, spectral_mul, pow_succ]

theorem entry_nonneg {A : Kernel} (hA : A.Stochastic) (i j : Bool) :
    0 ≤ A.entry i j := by
  rcases hA with ⟨ha0, ha1, hb0, hb1⟩
  cases i <;> cases j <;> simp [Kernel.entry] <;> linarith

theorem entry_le_one {A : Kernel} (hA : A.Stochastic) (i j : Bool) :
    A.entry i j ≤ 1 := by
  rcases hA with ⟨ha0, ha1, hb0, hb1⟩
  cases i <;> cases j <;> simp [Kernel.entry] <;> linarith

@[simp] theorem row_sum (A : Kernel) (i : Bool) : ∑ j, A.entry i j = 1 := by
  cases i <;> simp [Fintype.sum_bool, Kernel.entry]

theorem matrix_mul (A B : Kernel) :
    (A.mul B).matrix = A.matrix * B.matrix := by
  ext i j
  rw [Matrix.mul_apply]
  cases i <;> cases j <;>
    simp [Kernel.matrix, Fintype.sum_bool, Kernel.entry, Kernel.mul] <;> ring

theorem matrix_power (A : Kernel) (n : ℕ) : (A.power n).matrix = A.matrix ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    ext i j
    rw [Matrix.one_apply]
    cases i <;> cases j <;> simp [Kernel.power, Kernel.matrix, Kernel.ident, Kernel.entry]
  | succ n ih => rw [Kernel.power, matrix_mul, ih, pow_succ]

theorem pathSum_eq_power (A : Kernel) (n : ℕ) (i j : Bool) :
    pathSum A n i j = (A.power n).entry i j := by
  induction n generalizing i j with
  | zero => cases i <;> cases j <;> simp [pathSum, Kernel.power, Kernel.ident, Kernel.entry]
  | succ n ih =>
      have hm := congrFun (congrFun (matrix_mul (A.power n) A) i) j
      rw [Matrix.mul_apply] at hm
      simpa [pathSum, Kernel.power, Kernel.matrix, ih] using hm.symm

theorem mul_stochastic {A B : Kernel} (hA : A.Stochastic) (hB : B.Stochastic) :
    (A.mul B).Stochastic := by
  have hnon : ∀ i j, 0 ≤ (A.mul B).entry i j := by
    intro i j
    have hm := congrFun (congrFun (matrix_mul A B) i) j
    change (A.mul B).entry i j = ∑ s, A.entry i s * B.entry s j at hm
    rw [hm]
    exact Finset.sum_nonneg (fun s _ => mul_nonneg (entry_nonneg hA i s) (entry_nonneg hB s j))
  have h00 := hnon false false
  have h01 := hnon false true
  have h10 := hnon true false
  have h11 := hnon true true
  simp only [Kernel.entry] at h00 h01 h10 h11
  exact ⟨h01, by linarith, h10, by linarith⟩

theorem power_stochastic {A : Kernel} (hA : A.Stochastic) (n : ℕ) :
    (A.power n).Stochastic := by
  induction n with
  | zero => norm_num [Kernel.power, Kernel.ident, Kernel.Stochastic]
  | succ n ih => exact mul_stochastic ih hA

theorem admissible_stochastic {p t : ℝ} (h : Admissible p t) :
    (spectral p t).Stochastic := by
  rcases h with ⟨hp0, hp1, ht0, ht1, ha, hb⟩
  exact ⟨mul_nonneg hp0 (by linarith), ha,
    mul_nonneg (by linarith) (by linarith), hb⟩

theorem stochastic_det_bounds {A : Kernel} (hA : A.Stochastic) :
    -1 ≤ A.det ∧ A.det ≤ 1 := by
  rcases hA with ⟨ha0, ha1, hb0, hb1⟩
  unfold Kernel.det
  constructor <;> linarith

theorem stochastic_spectral (A : Kernel) (hA : A.Stochastic) :
    ∃ p t : ℝ, Admissible p t ∧ A = spectral p t := by
  rcases hA with ⟨ha0, ha1, hb0, hb1⟩
  by_cases hz : A.a + A.b = 0
  · have ha : A.a = 0 := by linarith
    have hb : A.b = 0 := by linarith
    refine ⟨1 / 2, 1, ?_, ?_⟩
    · norm_num [Admissible]
    · ext <;> simp [spectral, ha, hb]
  · have hs : 0 < A.a + A.b := lt_of_le_of_ne (add_nonneg ha0 hb0) (Ne.symm hz)
    let p := A.a / (A.a + A.b)
    let t := 1 - A.a - A.b
    have hp0 : 0 ≤ p := div_nonneg ha0 hs.le
    have hp1 : p ≤ 1 := (div_le_one hs).2 (by linarith)
    have heq : A = spectral p t := by
      ext <;> dsimp [spectral, p, t] <;> field_simp [ne_of_gt hs] <;> ring
    refine ⟨p, t, ⟨hp0, hp1, by dsimp [t]; linarith,
      by dsimp [t]; linarith, ?_, ?_⟩, heq⟩
    · have := congrArg Kernel.a heq
      change A.a = p * (1 - t) at this
      linarith
    · have := congrArg Kernel.b heq
      change A.b = (1 - p) * (1 - t) at this
      linarith

theorem admissible_nonnegative {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Admissible p t := by
  refine ⟨hp0, hp1, by linarith, ht1, ?_, ?_⟩ <;> nlinarith

theorem admissible_symmetric {t : ℝ} (ht0 : -1 ≤ t) (ht1 : t ≤ 1) :
    Admissible (1 / 2) t := by
  exact ⟨by norm_num, by norm_num, ht0, ht1, by linarith, by linarith⟩

theorem admissible_neg_one {p : ℝ} (h : Admissible p (-1)) : p = 1 / 2 := by
  rcases h with ⟨hp0, hp1, ht0, ht1, ha, hb⟩
  nlinarith

theorem spectral_close {p s t ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hε : |s - t| < ε) : Kernel.Close ε (spectral p s) (spectral p t) := by
  have ha : |p * (1 - s) - p * (1 - t)| = p * |s - t| := by
    rw [show p * (1 - s) - p * (1 - t) = -(p * (s - t)) by ring,
      abs_neg, abs_mul, abs_of_nonneg hp0]
  have hb : |(1 - p) * (1 - s) - (1 - p) * (1 - t)| = (1 - p) * |s - t| := by
    rw [show (1 - p) * (1 - s) - (1 - p) * (1 - t) = -((1 - p) * (s - t)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
  change |p * (1 - s) - p * (1 - t)| < ε ∧
    |(1 - p) * (1 - s) - (1 - p) * (1 - t)| < ε
  rw [ha, hb]
  constructor <;> nlinarith [abs_nonneg (s - t)]

theorem close_entries {A B : Kernel} {ε : ℝ} (h : Kernel.Close ε A B) (i j : Bool) :
    |A.entry i j - B.entry i j| < ε := by
  rcases h with ⟨ha, hb⟩
  cases i <;> cases j <;> simp only [Kernel.entry]
  · simpa only [show (1 - A.a) - (1 - B.a) = -(A.a - B.a) by ring, abs_neg] using ha
  · exact ha
  · exact hb
  · simpa only [show (1 - A.b) - (1 - B.b) = -(A.b - B.b) by ring, abs_neg] using hb

end SubdivisionClosure
