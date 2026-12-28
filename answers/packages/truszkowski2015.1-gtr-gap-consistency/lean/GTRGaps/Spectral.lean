import GTRGaps.Defs

open scoped BigOperators

namespace GTRGaps

/-! A finite spectral proof of reversible exponential identifiability.
No matrix logarithm, distinct-eigenvalue assumption, or supplied inverse is
assumed. The orthogonal eigenbasis is a standard representation of a real
symmetric matrix, not an identifiability hypothesis.
-/

theorem spectral_intertwines {A : Type*} [Fintype A] [DecidableEq A]
    {U V : Matrix A A ℝ} {a b : A → ℝ}
    (hU : Orthonormal U) (hV : Orthonormal V)
    (h : spectral U a = spectral V b) :
    Matrix.diagonal a * (U.transpose * V) =
      (U.transpose * V) * Matrix.diagonal b := by
  calc
    Matrix.diagonal a * (U.transpose * V) =
        U.transpose * spectral U a * V := by
      simp only [spectral, ← Matrix.mul_assoc, hU.1, Matrix.one_mul]
    _ = U.transpose * spectral V b * V := by rw [h]
    _ = (U.transpose * V) * Matrix.diagonal b := by
      simp only [spectral, Matrix.mul_assoc, hV.1, Matrix.mul_one]

theorem spectral_of_intertwines {A : Type*} [Fintype A] [DecidableEq A]
    {U V : Matrix A A ℝ} {a b : A → ℝ}
    (hU : Orthonormal U) (hV : Orthonormal V)
    (h : Matrix.diagonal a * (U.transpose * V) =
      (U.transpose * V) * Matrix.diagonal b) :
    spectral U a = spectral V b := by
  have h' := congrArg (fun W : Matrix A A ℝ ↦ U * W * V.transpose) h
  have hl : U * (Matrix.diagonal a * (U.transpose * V)) * V.transpose =
      spectral U a := by
    simp only [spectral, Matrix.mul_assoc, hV.2, Matrix.mul_one]
  have hr : U * ((U.transpose * V) * Matrix.diagonal b) * V.transpose =
      spectral V b := by
    simp only [spectral, ← Matrix.mul_assoc, hU.2, Matrix.one_mul]
  rwa [hl, hr] at h'

theorem spectral_exp_injective {A : Type*} [Fintype A] [DecidableEq A]
    {U V : Matrix A A ℝ} {a b : A → ℝ}
    (hU : Orthonormal U) (hV : Orthonormal V)
    (h : spectralExp U a = spectralExp V b) :
    spectral U a = spectral V b := by
  have he := spectral_intertwines hU hV h
  apply spectral_of_intertwines hU hV
  ext i j
  have hij := congrFun (congrFun he i) j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
  by_cases hz : (U.transpose * V) i j = 0
  · simp [hz]
  · have hexp : Real.exp (a i) = Real.exp (b j) := by
      apply (mul_right_cancel₀ hz)
      simpa only [mul_comm] using hij
    have hab := Real.exp_injective hexp
    rw [hab, mul_comm]

theorem spectral_smul {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix A A ℝ) (a : A → ℝ) (t : ℝ) :
    spectral U (fun i ↦ t * a i) = t • spectral U a := by
  change U * Matrix.diagonal (t • a) * U.transpose =
    t • (U * Matrix.diagonal a * U.transpose)
  rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem weightedTrace_smul {A : Type*} [Fintype A]
    (π : A → ℝ) (S : Matrix A A ℝ) (t : ℝ) :
    weightedTrace π (t • S) = t * weightedTrace π S := by
  simp only [weightedTrace, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem normalized_spectral_scale_identifiable
    {A : Type*} [Fintype A] [DecidableEq A]
    {U V : Matrix A A ℝ} {a b π : A → ℝ} {t s : ℝ}
    (hU : Orthonormal U) (hV : Orthonormal V)
    (hnU : weightedTrace π (spectral U a) = -1)
    (hnV : weightedTrace π (spectral V b) = -1)
    (ht : t ≠ 0)
    (h : spectralExp U (fun i ↦ t * a i) =
      spectralExp V (fun i ↦ s * b i)) :
    t = s ∧ spectral U a = spectral V b := by
  have hlin := spectral_exp_injective hU hV h
  rw [spectral_smul, spectral_smul] at hlin
  have htr := congrArg (weightedTrace π) hlin
  rw [weightedTrace_smul, weightedTrace_smul, hnU, hnV] at htr
  have hts : t = s := by linarith
  refine ⟨hts, ?_⟩
  rw [← hts] at hlin
  ext i j
  have he := congrFun (congrFun hlin i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at he
  exact mul_left_cancel₀ ht he

/-! The one-point marginal is observed, not an externally known composition.
The two spectral representations are allowed unrelated bases and repeated
eigenvalues. The equality of their joint pair laws recovers composition first.
-/

theorem joint_pair_identifiable
    {A : Type*} [Fintype A] [DecidableEq A]
    {P R U V : Matrix A A ℝ} {π ρ a b : A → ℝ} {t s : ℝ}
    (hU : Orthonormal U) (hV : Orthonormal V)
    (hrowP : ∀ i, ∑ j, P i j = π i)
    (hrowR : ∀ i, ∑ j, R i j = ρ i)
    (hrepP : symmetrize π P = spectralExp U (fun i ↦ t * a i))
    (hrepR : symmetrize ρ R = spectralExp V (fun i ↦ s * b i))
    (hnU : weightedTrace π (spectral U a) = -1)
    (hnV : weightedTrace ρ (spectral V b) = -1)
    (ht : t ≠ 0) (h : P = R) :
    π = ρ ∧ t = s ∧ generator π (spectral U a) = generator ρ (spectral V b) := by
  have hπ : π = ρ := by
    funext i
    rw [← hrowP i, h, hrowR i]
  subst ρ
  have he : spectralExp U (fun i ↦ t * a i) =
      spectralExp V (fun i ↦ s * b i) := by
    rw [← hrepP, ← hrepR, h]
  obtain ⟨hts, hS⟩ := normalized_spectral_scale_identifiable hU hV hnU hnV ht he
  exact ⟨rfl, hts, congrArg (generator π) hS⟩

end GTRGaps
