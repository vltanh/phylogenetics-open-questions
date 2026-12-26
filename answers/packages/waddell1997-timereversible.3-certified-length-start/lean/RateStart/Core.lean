module

public import RateStart.Model

@[expose] public section

open scoped BigOperators

namespace RateStart

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem frobeniusSq_trace {n : ℕ} (A : Square n) :
    frobeniusSq A = Matrix.trace (A * A.transpose) := by
  unfold frobeniusSq Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]

private theorem frobeniusSq_change_basis {n : ℕ} (A : Square n) (U V : Spectrum n) :
    frobeniusSq (U.basis.transpose * A * V.basis) = frobeniusSq A := by
  simp only [frobeniusSq_trace, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    Matrix.trace (U.basis.transpose * A * V.basis * (V.basis.transpose * (A.transpose * U.basis))) =
        Matrix.trace (U.basis.transpose * (A * A.transpose) * U.basis) := by
      congr 1
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc U.basis.transpose A, Matrix.mul_assoc U.basis.transpose (A * V.basis),
        Matrix.mul_assoc A V.basis, V.rows, mul_one]
    _ = Matrix.trace (A * A.transpose) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, U.rows, one_mul]

private theorem overlap_entry {n : ℕ} (A B : Spectrum n) (f g : ℝ → ℝ) (i j : Fin n) :
    (A.basis.transpose * (applyToSpectrum A f - applyToSpectrum B g) * B.basis) i j =
      (f (A.eigenvalue i) - g (B.eigenvalue j)) * (A.basis.transpose * B.basis) i j := by
  rw [Matrix.mul_sub, Matrix.sub_mul]
  unfold applyToSpectrum
  have hA : A.basis.transpose * (A.basis * Matrix.diagonal (fun i => f (A.eigenvalue i)) *
      A.basis.transpose) * B.basis =
      Matrix.diagonal (fun i => f (A.eigenvalue i)) * (A.basis.transpose * B.basis) := by
    simp only [← Matrix.mul_assoc, A.columns, one_mul]
  have hB : A.basis.transpose * (B.basis * Matrix.diagonal (fun i => g (B.eigenvalue i)) *
      B.basis.transpose) * B.basis =
      (A.basis.transpose * B.basis) * Matrix.diagonal (fun i => g (B.eigenvalue i)) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, B.columns, mul_one, ← Matrix.mul_assoc]
  rw [hA, hB, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

private theorem overlap_identity {n : ℕ} (A B : Spectrum n) (f g : ℝ → ℝ) :
    frobeniusSq (applyToSpectrum A f - applyToSpectrum B g) =
      ∑ i, ∑ j, (f (A.eigenvalue i) - g (B.eigenvalue j))^2 *
        ((A.basis.transpose * B.basis) i j)^2 := by
  rw [← frobeniusSq_change_basis _ A B]
  unfold frobeniusSq
  simp only [overlap_entry, mul_pow]

theorem frobenius_spectral_lipschitz {n : ℕ} (A B : Spectrum n) (a L : ℝ)
    (_hL : 0 ≤ L) (g : ℝ → ℝ)
    (ha : ∀ i, A.eigenvalue i ∈ Set.Icc a 1) (hb : ∀ i, B.eigenvalue i ∈ Set.Icc a 1)
    (lip : ∀ x ∈ Set.Icc a 1, ∀ y ∈ Set.Icc a 1, |g x - g y| ≤ L * |x - y|) :
    frobeniusSq (applyToSpectrum A g - applyToSpectrum B g) ≤
      L^2 * frobeniusSq (applyToSpectrum A id - applyToSpectrum B id) := by
  rw [overlap_identity, overlap_identity, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h := pow_le_pow_left₀ (abs_nonneg _) (lip _ (ha i) _ (hb j)) 2
  simpa only [sq_abs, mul_pow, id_eq] using h

theorem clipping_contracts_to_feasible {n : ℕ} (empirical population : Spectrum n)
    (a : ℝ) (h : ∀ i, population.eigenvalue i ∈ Set.Icc a 1) :
    frobeniusSq (applyToSpectrum empirical (clip a) - applyToSpectrum population id) ≤
      frobeniusSq (applyToSpectrum empirical id - applyToSpectrum population id) := by
  rw [overlap_identity, overlap_identity]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hj := h j
  rcases le_or_gt a (empirical.eigenvalue i) with hi | hi
  · unfold clip
    rw [max_eq_right hi]
    rcases le_or_gt (empirical.eigenvalue i) 1 with ht | ht
    · rw [min_eq_right ht]
      rfl
    · rw [min_eq_left ht.le]
      dsimp only [id_eq]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.le)
        (show 0 ≤ empirical.eigenvalue i + 1 - 2 * population.eigenvalue j from by
          linarith [hj.2])]
  · unfold clip
    rw [max_eq_left hi.le, min_eq_right (hj.1.trans hj.2)]
    dsimp only [id_eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi.le)
      (show 0 ≤ 2 * population.eigenvalue j - empirical.eigenvalue i - a from by
        linarith [hj.1])]

theorem spectral_margin {n : ℕ} (empirical population : Spectrum n)
    (a η : ℝ) (hη : 0 ≤ η)
    (herr : frobeniusSq (applyToSpectrum empirical id - applyToSpectrum population id) ≤ η^2)
    (hobs : ∀ i, a + η ≤ empirical.eigenvalue i) (htop : ∀ i, population.eigenvalue i ≤ 1) :
    ∀ i, population.eigenvalue i ∈ Set.Icc a 1 := by
  intro j
  refine ⟨?_, htop j⟩
  by_contra! hlow
  let U := empirical.basis.transpose * population.basis
  have hU : U.transpose * U = 1 := by
    dsimp [U]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      population.basis.transpose * empirical.basis * (empirical.basis.transpose * population.basis) =
          population.basis.transpose * (empirical.basis * empirical.basis.transpose) * population.basis := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [empirical.rows, mul_one, population.columns]
  have hcol : ∑ i, (U i j)^2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two, Matrix.one_apply_eq]
      using congrFun (congrFun hU j) j
  let t := a + η - population.eigenvalue j
  have ht : η < t := by dsimp [t]; linarith
  have hsq : η^2 < t^2 := by
    nlinarith [mul_pos (sub_pos.mpr ht) (by linarith : 0 < t + η)]
  have hsum : t^2 ≤ ∑ i, (empirical.eigenvalue i - population.eigenvalue j)^2 * (U i j)^2 := by
    calc
      t^2 = ∑ i, t^2 * (U i j)^2 := by rw [← Finset.mul_sum, hcol, mul_one]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact pow_le_pow_left₀ (hη.trans ht.le) (by dsimp [t]; linarith [hobs i]) 2
  have hbound : (∑ i, (empirical.eigenvalue i - population.eigenvalue j)^2 * (U i j)^2) ≤ η^2 := by
    apply le_trans _ herr
    rw [overlap_identity, Finset.sum_comm]
    simp only [id_eq]
    exact Finset.single_le_sum
      (f := fun k : Fin n => ∑ i : Fin n,
        (empirical.eigenvalue i - population.eigenvalue k)^2 * (U i k)^2)
      (fun k _ => Finset.sum_nonneg fun i _ => by positivity) (Finset.mem_univ j)
  exact hsq.not_ge (hsum.trans hbound)

theorem corrected_distance_bound {n : ℕ} (empirical population : Spectrum n)
    (H : Square n) (a L η : ℝ) (hL : 0 ≤ L) (hη : 0 ≤ η) (g : ℝ → ℝ)
    (hpop : ∀ i, population.eigenvalue i ∈ Set.Icc a 1)
    (herr : frobeniusSq (applyToSpectrum empirical id - applyToSpectrum population id) ≤ η^2)
    (lip : ∀ x ∈ Set.Icc a 1, ∀ y ∈ Set.Icc a 1, |g x - g y| ≤ L * |x - y|) :
    |innerTrace H (applyToSpectrum empirical (fun z => g (clip a z))) -
      innerTrace H (applyToSpectrum population g)| ≤ Real.sqrt (frobeniusSq H) * L * η := by
  let C : Spectrum n := {empirical with eigenvalue := fun i => clip a (empirical.eigenvalue i)}
  have hC : ∀ i, C.eigenvalue i ∈ Set.Icc a 1 := fun i => by
    have hi := hpop i
    change a ≤ min 1 (max a (empirical.eigenvalue i)) ∧
      min 1 (max a (empirical.eigenvalue i)) ≤ 1
    exact ⟨le_min (hi.1.trans hi.2) (le_max_left _ _), min_le_left _ _⟩
  let D := applyToSpectrum C g - applyToSpectrum population g
  have hD : frobeniusSq D ≤ (L*η)^2 := by
    calc
      _ ≤ L^2 * frobeniusSq (applyToSpectrum C id - applyToSpectrum population id) :=
        frobenius_spectral_lipschitz C population a L hL g hC hpop lip
      _ ≤ L^2 * η^2 := mul_le_mul_of_nonneg_left
        ((clipping_contracts_to_feasible empirical population a hpop).trans herr) (sq_nonneg L)
      _ = _ := (mul_pow _ _ _).symm
  have hinner : innerTrace H (applyToSpectrum empirical (fun z => g (clip a z))) -
      innerTrace H (applyToSpectrum population g) = innerTrace H D := by
    simp only [innerTrace, D, ← Finset.sum_sub_distrib, ← mul_sub, Matrix.sub_apply]
    rfl
  rw [hinner, mul_assoc]
  unfold innerTrace
  have hflat (M : Square n) : (∑ ij : Fin n × Fin n, (M ij.1 ij.2)^2) = frobeniusSq M := by
    simp only [frobeniusSq, Fintype.sum_prod_type]
  calc
    |∑ i, ∑ j, H i j * D i j| = |∑ ij : Fin n × Fin n, H ij.1 ij.2 * D ij.1 ij.2| := by
      rw [Fintype.sum_prod_type]
    _ ≤ ∑ ij : Fin n × Fin n, |H ij.1 ij.2 * D ij.1 ij.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ Real.sqrt (frobeniusSq H) * Real.sqrt (frobeniusSq D) := by
      simp only [abs_mul]
      simpa only [sq_abs, hflat] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun ij : Fin n × Fin n => |H ij.1 ij.2|) (fun ij => |D ij.1 ij.2|)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply (Real.sqrt_le_sqrt hD).trans_eq
      exact Real.sqrt_sq (mul_nonneg hL hη)

private theorem mulVector_sub {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    mulVector K (x - y) = mulVector K x - mulVector K y := by
  change Matrix.mulVec K (x - y) = Matrix.mulVec K x - Matrix.mulVec K y
  exact Matrix.mulVec_sub _ _ _

private theorem mulVector_mul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) (x : Fin k → ℝ) :
    mulVector A (mulVector B x) = mulVector (A * B) x :=
  Matrix.mulVec_mulVec x A B

private theorem mulVector_one {n : ℕ} (x : Fin n → ℝ) :
    mulVector 1 x = x :=
  Matrix.one_mulVec x

private theorem mulVector_mix {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (x y : Fin n → ℝ) (t : ℝ) (i : Fin m) :
    mulVector K (fun j => (1-t)*x j + t*y j) i =
      (1-t)*mulVector K x i + t*mulVector K y i := by
  unfold mulVector
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem image_projection_bound {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (estimate truth : Fin n → ℝ)
    (hfit : isFit K y estimate) (hnonnegative : ∀ i, 0 ≤ truth i) :
    squaredLoss K (mulVector K truth) estimate ≤ squaredLoss K y truth := by
  let r := fun i => mulVector K estimate i - y i
  let d := fun i => mulVector K truth i - mulVector K estimate i
  let A := ∑ i, (d i)^2
  let B := ∑ i, r i * d i
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg (d i)
  have hquad (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ 2*t*B + t^2*A := by
    have hfit' := hfit.2 (fun i => (1-t)*estimate i + t*truth i) (fun i => by
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hfit.1 i))
        (mul_nonneg ht (hnonnegative i)))
    unfold squaredLoss at hfit'
    have hexpand : (∑ i, (mulVector K (fun j => (1-t)*estimate j+t*truth j) i-y i)^2) =
        (∑ i, (mulVector K estimate i-y i)^2) + (2*t*B+t^2*A) := by
      dsimp [A, B, r, d]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [mulVector_mix]
      ring
    rw [hexpand] at hfit'
    linarith
  have hB : 0 ≤ B := by
    by_contra! h
    let t := min 1 (-B / (A+1))
    have ht : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
    have ht' : t ≤ 1 := min_le_left _ _
    have htA : t * (A+1) ≤ -B := by
      apply (le_div_iff₀ (by linarith : 0 < A+1)).mp
      exact min_le_right _ _
    have hbad : 2*B + t*A < 0 := by nlinarith
    have hh := mul_neg_of_pos_of_neg ht hbad
    have hg := hquad t ht.le ht'
    nlinarith
  unfold squaredLoss
  have hre : (∑ i, (mulVector K truth i - y i)^2) =
      (∑ i, (mulVector K estimate i - mulVector K truth i)^2) +
        (∑ i, (r i)^2) + 2*B := by
    dsimp [B, r, d]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hre]
  have hr : 0 ≤ ∑ i, (r i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg (r i)
  linarith

theorem branch_coordinate_bound {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin m) ℝ) (hR : R * K = 1)
    (y bounds : Fin m → ℝ) (estimate truth : Fin n → ℝ)
    (hfit : isFit K y estimate) (hnonnegative : ∀ i, 0 ≤ truth i)
    (herr : ∀ i, |y i - mulVector K truth i| ≤ bounds i) (edge : Fin n) :
    |estimate edge - truth edge| ≤
      Real.sqrt (∑ i : Fin m, (R edge i)^2) * Real.sqrt (∑ i : Fin m, (bounds i)^2) := by
  let d := mulVector K estimate - mulVector K truth
  have hleft : mulVector R d = estimate - truth := by
    dsimp [d]
    rw [mulVector_sub, mulVector_mul, mulVector_mul, hR, mulVector_one, mulVector_one]
  have hsum : (∑ i, (d i)^2) ≤ ∑ i, (bounds i)^2 := by
    refine (image_projection_bound K y estimate truth hfit hnonnegative).trans ?_
    apply Finset.sum_le_sum
    intro i _
    have h := herr i
    rw [abs_sub_comm] at h
    calc
      _ = |mulVector K truth i - y i|^2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [← Pi.sub_apply, ← hleft]
  unfold mulVector
  calc
    |∑ i, R edge i * d i| ≤ ∑ i, |R edge i * d i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |R edge i| * |d i| := by simp only [abs_mul]
    _ ≤ Real.sqrt (∑ i, (R edge i)^2) * Real.sqrt (∑ i, (d i)^2) := by
      simpa only [sq_abs] using
        (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |R edge i|) (fun i => |d i|))
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg _)

theorem linear_inverse_row_bound {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin m) ℝ) (hR : R * K = 1)
    (y bounds : Fin m → ℝ) (estimate truth : Fin n → ℝ)
    (hs : estimate = mulVector R y)
    (herr : ∀ i, |y i - mulVector K truth i| ≤ bounds i) (edge : Fin n) :
    |estimate edge - truth edge| ≤ ∑ i : Fin m, |R edge i| * bounds i := by
  have hv : estimate - truth = mulVector R (y - mulVector K truth) := by
    rw [mulVector_sub, mulVector_mul, hR, mulVector_one, ← hs]
  rw [← Pi.sub_apply, hv]
  unfold mulVector
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (herr i) (abs_nonneg _)

theorem gamma_all_sites_inverse (shape invariant x : ℝ) (hshape : 0 < shape)
    (hinv : 0 ≤ invariant ∧ invariant < 1) (hx : x ≤ 0) :
    gammaInverse shape invariant (gammaMGF shape invariant x) = x := by
  have hv : 0 < 1 - invariant := sub_pos.mpr hinv.2
  have hb : 0 < 1 - x / ((1 - invariant) * shape) := by
    have := div_nonpos_of_nonpos_of_nonneg hx (mul_pos hv hshape).le
    linarith
  have he : -shape * (-(1/shape)) = 1 := by
    field_simp
  unfold gammaInverse gammaMGF
  have hcancel :
      (invariant + (1-invariant)*(1-x/((1-invariant)*shape))^(-shape)-invariant) /
          (1-invariant) = (1-x/((1-invariant)*shape))^(-shape) := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hv.ne']
  rw [hcancel, ← Real.rpow_mul hb.le, he, Real.rpow_one]
  field_simp
  ring

theorem symmetric_star_parsimony_bias {R : Type} [Fintype R]
    (weight : R → ℝ) (tipProb : R → Fin 4 → ℝ)
    (hw : ∀ r, 0 ≤ weight r) (_sumW : ∑ r : R, weight r = 1)
    (hp : ∀ r i, 0 ≤ tipProb r i) (sumP : ∀ r, ∑ i : Fin 4, tipProb r i = 1)
    (strict : ∃ (r : R) (j : Fin 4), weight r > 0 ∧ j ≠ 0 ∧ tipProb r j > 0) :
    imputedDifference weight tipProb < trueDifference weight tipProb := by
  classical
  let mis (a : Fin 4) : ℝ := if a = 0 then 0 else 1
  let w r a b c := weight r * tipProb r a * tipProb r b * tipProb r c
  let T r a b c := w r a b c * (mis a + mis b + mis c)
  let P r a b c := w r a b c * siteParsimony a b c
  have hle r a b c : P r a b c ≤ T r a b c := by
    apply mul_le_mul_of_nonneg_left _
      (mul_nonneg (mul_nonneg (mul_nonneg (hw r) (hp r a)) (hp r b)) (hp r c))
    unfold siteParsimony
    simpa only [mis, eq_comm] using Finset.inf'_le (fun s : Fin 4 =>
      (if s = a then 0 else (1 : ℝ)) + (if s = b then 0 else 1) + (if s = c then 0 else 1))
      (Finset.mem_univ 0)
  obtain ⟨r, j, hr, hj, hpj⟩ := strict
  have hstrict : P r j j j < T r j j j := by
    apply mul_lt_mul_of_pos_left _ (by dsimp [w]; positivity)
    have hzero : siteParsimony j j j ≤ 0 := by
      unfold siteParsimony
      exact (Finset.inf'_le _ (Finset.mem_univ j)).trans (by simp)
    simp [mis, hj]
    linarith
  have hsum0 r a b : (∑ c, P r a b c) ≤ ∑ c, T r a b c :=
    Finset.sum_le_sum fun c _ => hle r a b c
  have hsum1 r a : (∑ b, ∑ c, P r a b c) ≤ ∑ b, ∑ c, T r a b c :=
    Finset.sum_le_sum fun b _ => hsum0 r a b
  have hs0 : (∑ c, P r j j c) < ∑ c, T r j j c :=
    Finset.sum_lt_sum (fun c _ => hle r j j c) ⟨j, Finset.mem_univ j, hstrict⟩
  have hs1 : (∑ b, ∑ c, P r j b c) < ∑ b, ∑ c, T r j b c :=
    Finset.sum_lt_sum (fun b _ => hsum0 r j b) ⟨j, Finset.mem_univ j, hs0⟩
  have hs2 : (∑ a, ∑ b, ∑ c, P r a b c) < ∑ a, ∑ b, ∑ c, T r a b c :=
    Finset.sum_lt_sum (fun a _ => hsum1 r a) ⟨j, Finset.mem_univ j, hs1⟩
  have hsum : (∑ q, ∑ a, ∑ b, ∑ c, P q a b c) < ∑ q, ∑ a, ∑ b, ∑ c, T q a b c :=
    Finset.sum_lt_sum (fun q _ => Finset.sum_le_sum fun a _ => hsum1 q a)
      ⟨r, Finset.mem_univ r, hs2⟩
  have hmis q : ∑ a, tipProb q a * mis a = 1 - tipProb q 0 := by
    have h := sumP q
    simp only [Fin.sum_univ_four, mis, Fin.isValue] at h ⊢
    norm_num
    linarith
  have hproducts q (f g h : Fin 4 → ℝ) :
      (∑ a, ∑ b, ∑ c, weight q * f a * g b * h c) =
        weight q * (∑ a, f a) * (∑ b, g b) * (∑ c, h c) := by
    simp_rw [← Finset.mul_sum]
    calc
      (∑ a, ∑ b, weight q * f a * g b * (∑ c, h c)) =
          ∑ a, weight q * f a * (∑ b, g b) * (∑ c, h c) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  have hT q : (∑ a, ∑ b, ∑ c, T q a b c) = 3 * (weight q * (1-tipProb q 0)) := by
    let v := tipProb q
    let u := fun a => v a * mis a
    have hexpand : (∑ a, ∑ b, ∑ c, T q a b c) =
        (∑ a, ∑ b, ∑ c, weight q * u a * v b * v c) +
        (∑ a, ∑ b, ∑ c, weight q * v a * u b * v c) +
        (∑ a, ∑ b, ∑ c, weight q * v a * v b * u c) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      dsimp [T, w, v, u]
      ring
    rw [hexpand, hproducts, hproducts, hproducts]
    dsimp only [u, v]
    rw [hmis, sumP]
    ring
  simp_rw [hT, ← Finset.mul_sum] at hsum
  unfold imputedDifference trueDifference
  apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
  rw [mul_comm]
  exact hsum

end

end RateStart
