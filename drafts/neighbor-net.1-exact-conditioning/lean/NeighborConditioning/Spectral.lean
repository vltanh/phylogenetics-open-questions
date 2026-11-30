import NeighborConditioning.Core

/-!
An explicit complete unitary diagonalization of the inverse circular split
matrix. The Fourier frequencies and their orthogonality are proved below;
no spectral or singular-value formula is an input hypothesis.

Source-reviewed draft, not compiled in this session.
-/
noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace NeighborConditioning

private theorem sum_pairs {n : ℕ} (f : Fin n → Fin n → ℂ) :
    (∑ p : Pair n, f p.1.1 p.1.2) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
  classical
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
    (by intro p; simp) (fun p => f p.1 p.2)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

private theorem sum_split_pairs {n : ℕ} (f : Fin n → Fin n → ℂ)
    (hf : ∀ i, f i i = 0) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
      ∑ p : Pair n, (f p.1.1 p.1.2 + f p.1.2 p.1.1) := by
  classical
  have hs (i j : Fin n) : f i j =
      (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, not_lt_of_ge hij.le]
    · subst j; simp [hf]
    · simp [hij, not_lt_of_ge hij.le]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n,
        ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact hs i j
    _ = (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) := by
      simp only [Finset.sum_add_distrib]
    _ = (∑ p : Pair n, f p.1.1 p.1.2) +
        (∑ p : Pair n, f p.1.2 p.1.1) := by
      rw [← sum_pairs]
      congr 1
      rw [Finset.sum_comm, ← sum_pairs]
    _ = _ := (Finset.sum_add_distrib).symm

/-- The two-by-two Cauchy–Binet identity, proved by finite-sum expansion. -/
theorem secondCompound_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    secondCompound (M * N) = secondCompound M * secondCompound N := by
  classical
  ext p q
  let f : Fin n → Fin n → ℂ := fun k l =>
    (M p.1.1 k * N k q.1.1) * (M p.1.2 l * N l q.1.2) -
      (M p.1.1 k * N k q.1.2) * (M p.1.2 l * N l q.1.1)
  have hf : ∀ k, f k k = 0 := by intro k; dsimp [f]; ring
  calc
    secondCompound (M * N) p q = ∑ k : Fin n, ∑ l : Fin n, f k l := by
      simp only [secondCompound, Matrix.mul_apply, f, Finset.sum_mul,
        Finset.mul_sum, Finset.sum_sub_distrib]
    _ = ∑ r : Pair n, (f r.1.1 r.1.2 + f r.1.2 r.1.1) := sum_split_pairs f hf
    _ = (secondCompound M * secondCompound N) p q := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro r _
      dsimp [f, secondCompound]
      ring

theorem secondCompound_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    secondCompound Mᴴ = (secondCompound M)ᴴ := by
  ext p q
  simp only [secondCompound, Matrix.conjTranspose_apply, star_sub, star_mul]
  ring

theorem secondCompound_smul {n : ℕ} (z : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    secondCompound (z • M) = z ^ 2 • secondCompound M := by
  ext p q
  simp only [secondCompound, Matrix.smul_apply, smul_eq_mul]
  ring

theorem secondCompound_diagonal {n : ℕ} (d : Fin n → ℂ) :
    secondCompound (Matrix.diagonal d) =
      Matrix.diagonal (fun p : Pair n => d p.1.1 * d p.1.2) := by
  classical
  ext p q
  have hp := p.2
  have hq := q.2
  by_cases h : p = q
  · subst q
    simp [secondCompound, Matrix.diagonal, ne_of_lt hp, ne_of_gt hp]
  · have hsame : ¬(p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := by
      rintro ⟨h₁, h₂⟩
      exact h (Subtype.ext (Prod.ext h₁ h₂))
    have hswap : ¬(p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := by
      rintro ⟨h₁, h₂⟩
      rw [h₁, h₂] at hp
      exact (not_lt_of_ge hq.le) hp
    simp only [secondCompound, Matrix.diagonal, h, if_false]
    split_ifs <;> simp_all

theorem secondCompound_one (n : ℕ) :
    secondCompound (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simpa using secondCompound_diagonal (fun _ : Fin n => (1 : ℂ))

/-- A primitive `2n`-th root of unity; odd powers are the signed-cycle frequencies. -/
def antiRoot (n : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / (n : ℂ))

def frequency {n : ℕ} (k : Fin n) : ℂ := antiRoot n ^ (2 * k.val + 1)

theorem antiRoot_primitive {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (antiRoot n) (2 * n) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := Complex.isPrimitiveRoot_exp (2 * n) (by omega)
  convert h using 1
  unfold antiRoot
  congr 1
  push_cast
  field_simp [hnC]
  <;> ring

theorem antiRoot_pow {n : ℕ} (hn : 0 < n) : antiRoot n ^ n = -1 := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold antiRoot
  rw [← Complex.exp_natCast_mul]
  have h : (n : ℂ) * (Real.pi * Complex.I / (n : ℂ)) = Real.pi * Complex.I := by
    field_simp [hnC]
    <;> ring
  rw [h, Complex.exp_pi_mul_I]

theorem frequency_pow {n : ℕ} (hn : 0 < n) (k : Fin n) :
    frequency k ^ n = -1 := by
  unfold frequency
  rw [← pow_mul, Nat.mul_comm (2 * k.val + 1) n, pow_mul, antiRoot_pow hn]
  simp [pow_add, pow_mul]

theorem frequency_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (frequency (n := n)) := by
  intro k l h
  have hk := k.2
  have hl := l.2
  have he := (antiRoot_primitive hn).pow_inj (by omega : 2 * k.val + 1 < 2 * n)
    (by omega : 2 * l.val + 1 < 2 * n) h
  apply Fin.ext
  omega

theorem frequency_norm {n : ℕ} (hn : 0 < n) (k : Fin n) : ‖frequency k‖ = 1 := by
  have hr := (antiRoot_primitive hn).norm'_eq_one (by omega : 2 * n ≠ 0)
  simp [frequency, norm_pow, hr]

theorem frequency_star_mul {n : ℕ} (hn : 0 < n) (k : Fin n) :
    star (frequency k) * frequency k = 1 := by
  change Complex.conj (frequency k) * frequency k = 1
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    frequency_norm hn]
  norm_num

theorem frequency_mul_star {n : ℕ} (hn : 0 < n) (k : Fin n) :
    frequency k * star (frequency k) = 1 := by
  rw [mul_comm, frequency_star_mul hn]

theorem frequency_sum {n : ℕ} (hn : 0 < n) (k l : Fin n) :
    (∑ i : Fin n, star (frequency k ^ i.val) * frequency l ^ i.val) =
      if k = l then (n : ℂ) else 0 := by
  classical
  simp only [star_pow, ← mul_pow]
  by_cases hkl : k = l
  · subst l
    simp [frequency_star_mul hn]
  · have hq : star (frequency k) * frequency l ≠ 1 := by
      intro h
      have hh := congrArg (fun z : ℂ => frequency k * z) h
      have he : frequency l = frequency k := by
        simpa only [← mul_assoc, frequency_mul_star hn, one_mul, mul_one] using hh
      exact hkl ((frequency_injective hn he).symm)
    have hpow : (star (frequency k) * frequency l) ^ n = 1 := by
      rw [mul_pow, ← star_pow, frequency_pow hn, frequency_pow hn]
      simp
    rw [if_neg hkl, Fin.sum_univ_eq_sum_range, geom_sum_eq hq]
    simp [hpow]

/-- Unnormalized antiperiodic discrete Fourier matrix. -/
def fourier (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i k => frequency k ^ i.val

theorem fourier_gram {n : ℕ} (hn : 0 < n) :
    (fourier n)ᴴ * fourier n = (n : ℂ) • 1 := by
  classical
  ext k l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourier]
  rw [frequency_sum hn]
  by_cases h : k = l <;> simp [h, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

theorem C_fourier {n : ℕ} (hn : 0 < n) :
    C n * fourier n = fourier n * Matrix.diagonal (fun k => 1 - frequency k) := by
  classical
  ext i k
  rw [Matrix.mul_diagonal]
  change (∑ j : Fin n, C n i j * frequency k ^ j.val) =
    frequency k ^ i.val * (1 - frequency k)
  by_cases hi : i.val + 1 < n
  · simp_rw [C_row_nonwrap hn i _ hi, sub_mul, delta]
    simp only [Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [next, dif_pos hi]
    rw [pow_succ]
    ring
  · have hilast : i.val + 1 = n := by have hh := i.2; omega
    simp_rw [C_row_wrap hn i _ hilast, add_mul, delta]
    simp only [Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [next, dif_neg hi, pow_zero]
    have hp : frequency k ^ i.val * frequency k = -1 := by
      rw [← pow_succ, hilast, frequency_pow hn]
    rw [mul_sub, mul_one, hp]
    ring

/-- The Fourier basis on unordered pairs; the normalization is exactly `1/n`. -/
def pairFourier (n : ℕ) : Matrix (Pair n) (Pair n) ℂ :=
  (n : ℂ)⁻¹ • secondCompound (fourier n)

theorem pairFourier_gram {n : ℕ} (hn : 0 < n) :
    (pairFourier n)ᴴ * pairFourier n = 1 := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold pairFourier
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    ← secondCompound_conjTranspose, ← secondCompound_mul, fourier_gram hn,
    secondCompound_smul, secondCompound_one]
  simp only [star_inv₀, star_natCast, smul_smul]
  convert one_smul ℂ (1 : Matrix (Pair n) (Pair n) ℂ) using 1
  congr 1
  field_simp [hnC]
  <;> ring

theorem pairFourier_cogram {n : ℕ} (hn : 0 < n) :
    pairFourier n * (pairFourier n)ᴴ = 1 :=
  mul_eq_one_comm.mp (pairFourier_gram hn)

theorem pairFourier_unitary {n : ℕ} (hn : 0 < n) :
    pairFourier n ∈ unitary (Matrix (Pair n) (Pair n) ℂ) := by
  exact ⟨pairFourier_gram hn, pairFourier_cogram hn⟩

def eigenB {n : ℕ} (p : Pair n) : ℂ :=
  (1 - frequency p.1.1) * (1 - frequency p.1.2) / 2

theorem B_pairFourier {n : ℕ} (hn : 0 < n) :
    B n * pairFourier n = pairFourier n * Matrix.diagonal eigenB := by
  unfold B pairFourier
  rw [Matrix.smul_mul, Matrix.mul_smul, ← secondCompound_mul, C_fourier hn,
    secondCompound_mul, secondCompound_diagonal]
  ext p q
  simp only [Matrix.smul_apply, Matrix.mul_diagonal, eigenB, smul_eq_mul]
  ring

/-- A complete, explicitly normalized unitary diagonalization. -/
theorem B_diagonalization {n : ℕ} (hn : 0 < n) :
    B n = pairFourier n * Matrix.diagonal eigenB * (pairFourier n)ᴴ := by
  rw [← B_pairFourier hn, Matrix.mul_assoc, pairFourier_cogram hn, Matrix.mul_one]

theorem B_gram_diagonalization {n : ℕ} (hn : 0 < n) :
    (pairFourier n)ᴴ * ((B n)ᴴ * B n) * pairFourier n =
      Matrix.diagonal (fun p : Pair n => (‖eigenB p‖ ^ 2 : ℂ)) := by
  calc
    _ = (B n * pairFourier n)ᴴ * (B n * pairFourier n) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (pairFourier n * Matrix.diagonal eigenB)ᴴ *
        (pairFourier n * Matrix.diagonal eigenB) := by rw [B_pairFourier hn]
    _ = (Matrix.diagonal (eigenB (n := n)))ᴴ * Matrix.diagonal eigenB := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (pairFourier n)ᴴ, pairFourier_gram hn, Matrix.one_mul]
    _ = _ := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1
      funext p
      change Complex.conj (eigenB p) * eigenB p = (‖eigenB p‖ ^ 2 : ℂ)
      simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]

def theta (n : ℕ) : ℝ := Real.pi / (2 * (n : ℝ))

def angle {n : ℕ} (k : Fin n) : ℝ := (2 * (k.val : ℝ) + 1) * theta n

def singularB {n : ℕ} (p : Pair n) : ℝ :=
  2 * Real.sin (angle p.1.1) * Real.sin (angle p.1.2)

theorem theta_pos {n : ℕ} (hn : 0 < n) : 0 < theta n := by
  unfold theta
  positivity

theorem n_mul_theta {n : ℕ} (hn : 0 < n) : (n : ℝ) * theta n = Real.pi / 2 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold theta
  field_simp [hnR]
  <;> ring

theorem angle_bounds {n : ℕ} (hn : 0 < n) (k : Fin n) :
    theta n ≤ angle k ∧ angle k ≤ Real.pi - theta n := by
  have ht := (theta_pos hn).le
  have hnθ := n_mul_theta hn
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt k.2)
  have hk0 : (0 : ℝ) ≤ k.val := by positivity
  have hlower := mul_nonneg hk0 ht
  have hupper := mul_le_mul_of_nonneg_right hk ht
  unfold angle
  constructor <;> nlinarith

theorem angle_mem_Ioo {n : ℕ} (hn : 0 < n) (k : Fin n) :
    angle k ∈ Set.Ioo (0 : ℝ) Real.pi := by
  have ht := theta_pos hn
  have hk := angle_bounds hn k
  constructor <;> linarith

theorem frequency_exp {n : ℕ} (k : Fin n) :
    frequency k = Complex.exp (Complex.I * ((2 * angle k : ℝ) : ℂ)) := by
  unfold frequency antiRoot
  rw [← Complex.exp_natCast_mul]
  congr 1
  unfold angle theta
  push_cast
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt k.2)
  field_simp [hnC]
  <;> ring

theorem frequency_gap_norm {n : ℕ} (hn : 0 < n) (k : Fin n) :
    ‖1 - frequency k‖ = 2 * Real.sin (angle k) := by
  rw [norm_sub_rev, frequency_exp, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hhalf : 2 * angle k / 2 = angle k := by ring
  rw [hhalf, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
    (angle_mem_Ioo hn k).1.le (angle_mem_Ioo hn k).2.le)

theorem eigenB_norm {n : ℕ} (hn : 0 < n) (p : Pair n) :
    ‖eigenB p‖ = singularB p := by
  simp only [eigenB, norm_div, norm_mul, frequency_gap_norm hn,
    Complex.norm_ofNat, singularB]
  ring

theorem singularB_pos {n : ℕ} (hn : 0 < n) (p : Pair n) :
    0 < singularB p := by
  unfold singularB
  exact mul_pos (mul_pos (by norm_num) (Real.sin_pos_of_mem_Ioo
    (angle_mem_Ioo hn p.1.1))) (Real.sin_pos_of_mem_Ioo (angle_mem_Ioo hn p.1.2))

theorem eigenB_ne_zero {n : ℕ} (hn : 0 < n) (p : Pair n) : eigenB p ≠ 0 := by
  exact norm_pos_iff.mp ((eigenB_norm hn p).symm ▸ singularB_pos hn p)

/-- The positive entries in this Gram diagonalization are the squared singular values. -/
theorem complete_singular_diagonalization {n : ℕ} (hn : 0 < n) :
    pairFourier n ∈ unitary (Matrix (Pair n) (Pair n) ℂ) ∧
    (pairFourier n)ᴴ * ((B n)ᴴ * B n) * pairFourier n =
      Matrix.diagonal (fun p : Pair n => (singularB p ^ 2 : ℂ)) ∧
    (∀ p : Pair n, 0 < singularB p) := by
  refine ⟨pairFourier_unitary hn, ?_, singularB_pos hn⟩
  simpa only [eigenB_norm hn] using B_gram_diagonalization hn

private theorem sin_between_endpoints {δ x : ℝ} (hδ : 0 ≤ δ)
    (hδπ : δ ≤ Real.pi / 2) (hl : δ ≤ x) (hu : x ≤ Real.pi - δ) :
    Real.sin δ ≤ Real.sin x := by
  by_cases hx : x ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx hl
  · rw [← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)

private theorem sin_away_from_center {δ x : ℝ} (hδ : 0 ≤ δ)
    (hδπ : δ ≤ Real.pi / 2) (hx0 : 0 ≤ x) (hxπ : x ≤ Real.pi)
    (haway : x ≤ Real.pi / 2 - δ ∨ Real.pi / 2 + δ ≤ x) :
    Real.sin x ≤ Real.cos δ := by
  rw [← Real.sin_pi_div_two_sub δ]
  rcases haway with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) h
  · rw [← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)

theorem two_theta (n : ℕ) : 2 * theta n = Real.pi / (n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp [theta]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold theta
  field_simp [hnR]
  <;> ring

theorem theta_le_half {n : ℕ} (hn : 0 < n) : theta n ≤ Real.pi / 2 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn)
  have h := mul_le_mul_of_nonneg_right hnR (theta_pos hn).le
  nlinarith [n_mul_theta hn]

def minimumB (n : ℕ) : ℝ := 1 - Real.cos (Real.pi / (n : ℝ))

theorem minimumB_sine (n : ℕ) : minimumB n = 2 * Real.sin (theta n) ^ 2 := by
  unfold minimumB
  rw [← two_theta, Real.cos_two_mul_eq_one_sub]
  ring

theorem singularB_lower {n : ℕ} (hn : 0 < n) (p : Pair n) :
    minimumB n ≤ singularB p := by
  have h₁ := sin_between_endpoints (theta_pos hn).le (theta_le_half hn)
    (angle_bounds hn p.1.1).1 (angle_bounds hn p.1.1).2
  have h₂ := sin_between_endpoints (theta_pos hn).le (theta_le_half hn)
    (angle_bounds hn p.1.2).1 (angle_bounds hn p.1.2).2
  have hs : 0 ≤ Real.sin (theta n) := Real.sin_nonneg_of_nonneg_of_le_pi
    (theta_pos hn).le (by linarith [theta_le_half hn, Real.pi_pos])
  have hprod := mul_le_mul h₁ h₂ hs
    (Real.sin_nonneg_of_nonneg_of_le_pi (angle_mem_Ioo hn p.1.1).1.le
      (angle_mem_Ioo hn p.1.1).2.le)
  rw [minimumB_sine]
  unfold singularB
  nlinarith

theorem singularB_lower_attained {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : Pair n, singularB p = minimumB n := by
  have hnpos : 0 < n := by omega
  let i : Fin n := ⟨0, hnpos⟩
  let j : Fin n := ⟨n - 1, by omega⟩
  let p : Pair n := ⟨(i, j), by change 0 < n - 1; omega⟩
  refine ⟨p, ?_⟩
  have hi : angle i = theta n := by simp [i, angle]
  have hj : angle j = Real.pi - theta n := by
    dsimp [angle, j]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    nlinarith [n_mul_theta hnpos]
  change 2 * Real.sin (angle i) * Real.sin (angle j) = minimumB n
  rw [hi, hj, Real.sin_pi_sub, minimumB_sine]
  ring

theorem minimumB_positive {n : ℕ} (hn : 2 ≤ n) : 0 < minimumB n := by
  obtain ⟨p, hp⟩ := singularB_lower_attained hn
  rw [← hp]
  exact singularB_pos (by omega) p

theorem singularB_minimum {n : ℕ} (hn : 2 ≤ n) :
    IsLeast (Set.range (singularB (n := n))) (minimumB n) := by
  refine ⟨singularB_lower_attained hn, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact singularB_lower (by omega) p

theorem even_mode_upper {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    Real.sin (angle k) ≤ Real.cos (theta (2 * m)) := by
  have hn : 0 < 2 * m := by omega
  have ht := (theta_pos hn).le
  have hcenter := n_mul_theta hn
  have haway : angle k ≤ Real.pi / 2 - theta (2 * m) ∨
      Real.pi / 2 + theta (2 * m) ≤ angle k := by
    by_cases hk : k.val < m
    · left
      have hkR : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hk)
      have hprod := mul_le_mul_of_nonneg_right hkR ht
      unfold angle
      push_cast at hcenter
      nlinarith
    · right
      have hkR : (m : ℝ) ≤ k.val := by exact_mod_cast (Nat.le_of_not_gt hk)
      have hprod := mul_le_mul_of_nonneg_right hkR ht
      unfold angle
      push_cast at hcenter
      nlinarith
  exact sin_away_from_center ht (theta_le_half hn)
    (angle_mem_Ioo hn k).1.le (angle_mem_Ioo hn k).2.le haway

theorem singularB_upper_even {m : ℕ} (hm : 0 < m) (p : Pair (2 * m)) :
    singularB p ≤ 1 + Real.cos (Real.pi / (2 * m : ℝ)) := by
  have hn : 0 < 2 * m := by omega
  have hc : 0 ≤ Real.cos (theta (2 * m)) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [theta_pos hn, Real.pi_pos], theta_le_half hn⟩
  have hprod := mul_le_mul (even_mode_upper hm p.1.1) (even_mode_upper hm p.1.2)
    (Real.sin_nonneg_of_nonneg_of_le_pi (angle_mem_Ioo hn p.1.2).1.le
      (angle_mem_Ioo hn p.1.2).2.le) hc
  have hd := Real.cos_two_mul (theta (2 * m))
  rw [two_theta] at hd
  push_cast at hd
  unfold singularB
  nlinarith

theorem singularB_upper_even_attained {m : ℕ} (hm : 0 < m) :
    ∃ p : Pair (2 * m), singularB p = 1 + Real.cos (Real.pi / (2 * m : ℝ)) := by
  have hn : 0 < 2 * m := by omega
  let i : Fin (2 * m) := ⟨m - 1, by omega⟩
  let j : Fin (2 * m) := ⟨m, by omega⟩
  let p : Pair (2 * m) := ⟨(i, j), by change m - 1 < m; omega⟩
  have hcenter := n_mul_theta hn
  push_cast at hcenter
  have hi : angle i = Real.pi / 2 - theta (2 * m) := by
    dsimp [angle, i]
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast
    nlinarith
  have hj : angle j = Real.pi / 2 + theta (2 * m) := by
    dsimp [angle, j]
    nlinarith
  refine ⟨p, ?_⟩
  change 2 * Real.sin (angle i) * Real.sin (angle j) = _
  rw [hi, hj, Real.sin_pi_div_two_sub]
  rw [add_comm (Real.pi / 2), Real.sin_add_pi_div_two]
  have hd := Real.cos_two_mul (theta (2 * m))
  rw [two_theta] at hd
  push_cast at hd
  nlinarith

theorem singularB_maximum_even {m : ℕ} (hm : 0 < m) :
    IsGreatest (Set.range (singularB (n := 2 * m)))
      (1 + Real.cos (Real.pi / (2 * m : ℝ))) := by
  refine ⟨singularB_upper_even_attained hm, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact singularB_upper_even hm p

theorem odd_noncentral_mode_upper {m : ℕ} (hm : 0 < m) (k : Fin (2 * m + 1))
    (hk : k.val ≠ m) :
    Real.sin (angle k) ≤ Real.cos (Real.pi / (2 * m + 1 : ℝ)) := by
  have hn : 0 < 2 * m + 1 := by omega
  have ht := (theta_pos hn).le
  have hcenter := n_mul_theta hn
  push_cast at hcenter
  have hδ : 2 * theta (2 * m + 1) ≤ Real.pi / 2 := by
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hm)
    have hp := mul_le_mul_of_nonneg_right hmR ht
    nlinarith
  have haway : angle k ≤ Real.pi / 2 - 2 * theta (2 * m + 1) ∨
      Real.pi / 2 + 2 * theta (2 * m + 1) ≤ angle k := by
    rcases lt_or_gt_of_ne hk with h | h
    · left
      have hkR : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt h)
      have hprod := mul_le_mul_of_nonneg_right hkR ht
      unfold angle
      nlinarith
    · right
      have hkR : (m : ℝ) + 1 ≤ k.val := by exact_mod_cast (Nat.succ_le_of_lt h)
      have hprod := mul_le_mul_of_nonneg_right hkR ht
      unfold angle
      nlinarith
  convert sin_away_from_center (by positivity : 0 ≤ 2 * theta (2 * m + 1)) hδ
    (angle_mem_Ioo hn k).1.le (angle_mem_Ioo hn k).2.le haway using 1
  rw [two_theta]
  push_cast <;> rfl

theorem singularB_upper_odd {m : ℕ} (hm : 0 < m) (p : Pair (2 * m + 1)) :
    singularB p ≤ 2 * Real.cos (Real.pi / (2 * m + 1 : ℝ)) := by
  have hn : 0 < 2 * m + 1 := by omega
  have hs₁ : 0 ≤ Real.sin (angle p.1.1) :=
    (Real.sin_pos_of_mem_Ioo (angle_mem_Ioo hn p.1.1)).le
  have hs₂ : 0 ≤ Real.sin (angle p.1.2) :=
    (Real.sin_pos_of_mem_Ioo (angle_mem_Ioo hn p.1.2)).le
  by_cases h₁ : p.1.1.val = m
  · have h₂ : p.1.2.val ≠ m := by have hp := p.2; change p.1.1.val < p.1.2.val at hp; omega
    have hprod := mul_le_mul (Real.sin_le_one (angle p.1.1))
      (odd_noncentral_mode_upper hm p.1.2 h₂) hs₂ (by norm_num : (0 : ℝ) ≤ 1)
    unfold singularB
    nlinarith
  · have hu := odd_noncentral_mode_upper hm p.1.1 h₁
    have hc : 0 ≤ Real.cos (Real.pi / (2 * m + 1 : ℝ)) := le_trans hs₁ hu
    have hprod := mul_le_mul hu (Real.sin_le_one (angle p.1.2)) hs₂ hc
    unfold singularB
    nlinarith

theorem singularB_upper_odd_attained {m : ℕ} (hm : 0 < m) :
    ∃ p : Pair (2 * m + 1), singularB p = 2 * Real.cos (Real.pi / (2 * m + 1 : ℝ)) := by
  have hn : 0 < 2 * m + 1 := by omega
  let i : Fin (2 * m + 1) := ⟨m - 1, by omega⟩
  let j : Fin (2 * m + 1) := ⟨m, by omega⟩
  let p : Pair (2 * m + 1) := ⟨(i, j), by change m - 1 < m; omega⟩
  have hcenter := n_mul_theta hn
  push_cast at hcenter
  have hi : angle i = Real.pi / 2 - 2 * theta (2 * m + 1) := by
    dsimp [angle, i]
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast
    nlinarith
  have hj : angle j = Real.pi / 2 := by
    dsimp [angle, j]
    nlinarith
  refine ⟨p, ?_⟩
  change 2 * Real.sin (angle i) * Real.sin (angle j) = _
  rw [hi, hj, Real.sin_pi_div_two, mul_one, Real.sin_pi_div_two_sub, two_theta]
  push_cast <;> rfl

theorem singularB_maximum_odd {m : ℕ} (hm : 0 < m) :
    IsGreatest (Set.range (singularB (n := 2 * m + 1)))
      (2 * Real.cos (Real.pi / (2 * m + 1 : ℝ))) := by
  refine ⟨singularB_upper_odd_attained hm, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact singularB_upper_odd hm p

theorem A_pairFourier {n : ℕ} (hn : 0 < n) :
    A n * pairFourier n = pairFourier n * Matrix.diagonal (fun p => (eigenB p)⁻¹) := by
  have hd : Matrix.diagonal (eigenB (n := n)) *
      Matrix.diagonal (fun p => (eigenB p)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [eigenB_ne_zero hn]
  calc
    A n * pairFourier n =
        A n * (pairFourier n * (Matrix.diagonal eigenB *
          Matrix.diagonal (fun p => (eigenB p)⁻¹))) := by rw [hd, Matrix.mul_one]
    _ = A n * ((B n * pairFourier n) * Matrix.diagonal (fun p => (eigenB p)⁻¹)) := by
      rw [B_pairFourier hn, Matrix.mul_assoc]
    _ = _ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, A_mul_B hn, Matrix.one_mul]

theorem A_diagonalization {n : ℕ} (hn : 0 < n) :
    A n = pairFourier n * Matrix.diagonal (fun p => (eigenB p)⁻¹) * (pairFourier n)ᴴ := by
  rw [← A_pairFourier hn, Matrix.mul_assoc, pairFourier_cogram hn, Matrix.mul_one]

private theorem norm_unitary_conjugation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U D : Matrix ι ι ℂ) (hU : U ∈ unitary (Matrix ι ι ℂ)) :
    ‖U * D * Uᴴ‖ = ‖D‖ := by
  have hUs : Uᴴ ∈ unitary (Matrix ι ι ℂ) := Unitary.star_mem hU
  rw [CStarRing.norm_mul_mem_unitary _ hUs, CStarRing.norm_mem_unitary_mul _ hU]

theorem norm_B_spectral {n : ℕ} (hn : 0 < n) :
    ‖B n‖ = ‖(eigenB : Pair n → ℂ)‖ := by
  rw [B_diagonalization hn, norm_unitary_conjugation _ _ (pairFourier_unitary hn),
    Matrix.l2_opNorm_diagonal]

theorem norm_A_spectral {n : ℕ} (hn : 0 < n) :
    ‖A n‖ = ‖(fun p : Pair n => (eigenB p)⁻¹)‖ := by
  rw [A_diagonalization hn, norm_unitary_conjugation _ _ (pairFourier_unitary hn),
    Matrix.l2_opNorm_diagonal]

private theorem pi_norm_eq_of_maximum {ι : Type*} [Fintype ι] (f : ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (hu : ∀ i, ‖f i‖ ≤ r) (ha : ∃ i, ‖f i‖ = r) : ‖f‖ = r := by
  apply le_antisymm ((pi_norm_le_iff_of_nonneg hr).mpr hu)
  obtain ⟨i, hi⟩ := ha
  rw [← hi]
  exact norm_le_pi_norm f i

theorem norm_A_exact {n : ℕ} (hn : 2 ≤ n) :
    ‖A n‖ = 1 / (1 - Real.cos (Real.pi / (n : ℝ))) := by
  have hnpos : 0 < n := by omega
  rw [norm_A_spectral hnpos]
  change ‖(fun p : Pair n => (eigenB p)⁻¹)‖ = 1 / minimumB n
  apply pi_norm_eq_of_maximum
  · exact (one_div_pos.mpr (minimumB_positive hn)).le
  · intro p
    rw [norm_inv, eigenB_norm hnpos, inv_eq_one_div]
    exact one_div_le_one_div_of_le (minimumB_positive hn) (singularB_lower hnpos p)
  · obtain ⟨p, hp⟩ := singularB_lower_attained hn
    refine ⟨p, ?_⟩
    rw [norm_inv, eigenB_norm hnpos, hp, inv_eq_one_div]

theorem norm_B_exact_even {m : ℕ} (hm : 0 < m) :
    ‖B (2 * m)‖ = 1 + Real.cos (Real.pi / (2 * m : ℝ)) := by
  have hn : 0 < 2 * m := by omega
  rw [norm_B_spectral hn]
  obtain ⟨p, hp⟩ := singularB_upper_even_attained hm
  apply pi_norm_eq_of_maximum
  · rw [← hp]
    exact (singularB_pos hn p).le
  · intro q
    rw [eigenB_norm hn]
    exact singularB_upper_even hm q
  · exact ⟨p, (eigenB_norm hn p).trans hp⟩

theorem norm_B_exact_odd {m : ℕ} (hm : 0 < m) :
    ‖B (2 * m + 1)‖ = 2 * Real.cos (Real.pi / (2 * m + 1 : ℝ)) := by
  have hn : 0 < 2 * m + 1 := by omega
  rw [norm_B_spectral hn]
  obtain ⟨p, hp⟩ := singularB_upper_odd_attained hm
  apply pi_norm_eq_of_maximum
  · rw [← hp]
    exact (singularB_pos hn p).le
  · intro q
    rw [eigenB_norm hn]
    exact singularB_upper_odd hm q
  · exact ⟨p, (eigenB_norm hn p).trans hp⟩

/-- Euclidean condition number of the actual circular split matrix, using its proved inverse. -/
def conditionNumber (n : ℕ) : ℝ := ‖A n‖ * ‖B n‖

theorem conditionNumber_even {m : ℕ} (hm : 0 < m) :
    conditionNumber (2 * m) =
      2 / (1 - Real.cos (Real.pi / (2 * m : ℝ))) - 1 := by
  have hn : 2 ≤ 2 * m := by omega
  have hden := (minimumB_positive hn).ne'
  unfold minimumB at hden
  unfold conditionNumber
  rw [norm_A_exact hn, norm_B_exact_even hm]
  push_cast at hden ⊢
  field_simp [hden]
  <;> ring

theorem conditionNumber_odd {m : ℕ} (hm : 0 < m) :
    conditionNumber (2 * m + 1) =
      2 / (1 - Real.cos (Real.pi / (2 * m + 1 : ℝ))) - 2 := by
  have hn : 2 ≤ 2 * m + 1 := by omega
  have hden := (minimumB_positive hn).ne'
  unfold minimumB at hden
  unfold conditionNumber
  rw [norm_A_exact hn, norm_B_exact_odd hm]
  push_cast at hden ⊢
  field_simp [hden]
  <;> ring

end NeighborConditioning
