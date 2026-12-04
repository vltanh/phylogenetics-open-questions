import AnchorConsistency.Kernel

noncomputable section
open scoped BigOperators Matrix
namespace AnchorConsistency

variable {S R : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype R] [DecidableEq R]

/-- One column per actual residue of each sampled anchor, including multiplicity.
There are no padded columns for residues outside that anchor. -/
abbrev AnchorColumn {k : ℕ} (owner : R → S) (z : Fin k → S) :=
  Σ i : Fin k, {r : R // owner r = z i}

def anchorFeatures {k : ℕ} (owner : R → S) (P : Matrix R R ℝ) (z : Fin k → S) :
    Matrix R (AnchorColumn owner z) ℝ := fun a ir => P a ir.2.1

def anchorCore {k : ℕ} (owner : R → S) (z : Fin k → S) :
    Matrix (AnchorColumn owner z) (AnchorColumn owner z) ℝ := (k : ℝ)⁻¹ • 1

theorem fiber_subtype_sum (owner : R → S) (s : S) (f : R → ℝ) :
    (∑ r : {r : R // owner r = s}, f r) = fiberSum owner s f := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun r => owner r = s)) (by simp)]
  simp only [Finset.sum_filter, fiberSum, fiberIndicator]
  apply Finset.sum_congr rfl
  intro r hr
  split_ifs <;> simp

/-- The initial low-rank factor is exactly the shared-anchor estimator before
identity resetting. The proof uses transposed pair posteriors explicitly. -/
theorem anchor_gram {k : ℕ} (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (z : Fin k → S) (a b : R) :
    (anchorFeatures owner P z * anchorCore owner z * (anchorFeatures owner P z)ᵀ) a b =
      (∑ i : Fin k, anchorProduct owner P (z i) a b) / k := by
  classical
  rw [anchorCore, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, anchorFeatures, Fintype.sum_sigma]
  rw [div_eq_mul_inv, mul_comm _ ((k : ℝ)⁻¹)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  change (∑ r : {r : R // owner r = z i}, P a r.val * P b r.val) = _
  rw [fiber_subtype_sum owner (z i) (fun r => P a r * P b r)]
  unfold fiberSum anchorProduct
  apply Finset.sum_congr rfl
  intro r hr
  change fiberIndicator owner (z i) r * (P a r * P b r) = _
  rw [hP.symmetric b r]
  ring

theorem anchor_width {k : ℕ} (owner : R → S) (z : Fin k → S) :
    Fintype.card (AnchorColumn owner z) =
      ∑ i : Fin k, Fintype.card {r : R // owner r = z i} := by
  exact Fintype.card_sigma

theorem anchor_width_bound {k L : ℕ} (owner : R → S) (z : Fin k → S)
    (hL : ∀ s : S, Fintype.card {r : R // owner r = s} ≤ L) :
    Fintype.card (AnchorColumn owner z) ≤ k * L := by
  rw [anchor_width]
  calc
    _ ≤ ∑ _i : Fin k, L := Finset.sum_le_sum (fun i hi => hL (z i))
    _ = k * L := by simp

/-- A symmetric core may be indefinite; no positive-semidefinite premise occurs. -/
def represented {K : Type*} [Fintype K] (D : Matrix R R ℝ)
    (U : Matrix R K ℝ) (H : Matrix K K ℝ) : Matrix R R ℝ := D + U * H * Uᵀ

def correctedDiagonal (owner : R → S) (A : Matrix R R ℝ) : Matrix R R ℝ :=
  1 - blockPart owner A

theorem corrected_representation (owner : R → S) (A : Matrix R R ℝ) :
    correctedDiagonal owner A + A = resetIdentity owner A := by
  ext a b
  by_cases h : owner a = owner b
  · simp [correctedDiagonal, blockPart, resetIdentity, h, Matrix.one_apply]
  · have hab : a ≠ b := fun he => h (congrArg owner he)
    simp [correctedDiagonal, blockPart, resetIdentity, h, Matrix.one_apply, hab]

theorem corrected_block_diagonal (owner : R → S) (A : Matrix R R ℝ) :
    BlockDiagonal owner (correctedDiagonal owner A) := by
  intro a b h
  have hab : a ≠ b := fun he => h (congrArg owner he)
  simp [correctedDiagonal, blockPart, h, Matrix.one_apply, hab]

theorem initial_representation {k : ℕ} (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (z : Fin k → S) :
    represented (correctedDiagonal owner
      (anchorFeatures owner P z * anchorCore owner z * (anchorFeatures owner P z)ᵀ))
      (anchorFeatures owner P z) (anchorCore owner z) = sampledKernel owner P z := by
  unfold represented sampledKernel
  rw [corrected_representation]
  congr 1
  ext a b
  exact anchor_gram owner P hP z a b

 theorem block_diagonal_product (owner : R → S) (A B : Matrix R R ℝ)
    (hA : BlockDiagonal owner A) (hB : BlockDiagonal owner B) :
    BlockDiagonal owner (A * B) := by
  intro a b hab
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro r hr
  by_cases har : owner a = owner r
  · have hrb : owner r ≠ owner b := fun h => hab (har.trans h)
    rw [hB r b hrb, mul_zero]
  · rw [hA a r har, zero_mul]

 theorem block_diagonal_smul (owner : R → S) (A : Matrix R R ℝ)
    (hA : BlockDiagonal owner A) (c : ℝ) : BlockDiagonal owner (c • A) := by
  intro a b hab
  simp [hA a b hab]

 theorem reset_add_block_diagonal (owner : R → S) (A B : Matrix R R ℝ)
    (hA : BlockDiagonal owner A) :
    resetIdentity owner (A + B) = resetIdentity owner B := by
  ext a b
  by_cases h : owner a = owner b
  · simp [resetIdentity, h]
  · simp [resetIdentity, h, hA a b h]

variable {K : Type*} [Fintype K] [DecidableEq K]

def nextFeatures (D : Matrix R R ℝ) (U : Matrix R K ℝ) : Matrix R (K ⊕ K) ℝ :=
  Matrix.fromCols U (D * U)

def nextCore (U : Matrix R K ℝ) (H : Matrix K K ℝ) : Matrix (K ⊕ K) (K ⊕ K) ℝ :=
  (Fintype.card S : ℝ)⁻¹ • Matrix.fromBlocks (H * (Uᵀ * U) * H) H H 0

/-- The only term not represented by the doubled feature core is D²/n,
which is block diagonal and disappears at the next identity reset. -/
theorem next_gram (D : Matrix R R ℝ) (U : Matrix R K ℝ) (H : Matrix K K ℝ)
    (hD : Dᵀ = D) :
    nextFeatures D U * nextCore (S := S) U H * (nextFeatures D U)ᵀ =
      (Fintype.card S : ℝ)⁻¹ •
        ((U * H * Uᵀ) * (U * H * Uᵀ) + D * (U * H * Uᵀ) + (U * H * Uᵀ) * D) := by
  unfold nextFeatures nextCore
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  congr 1
  simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.transpose_mul, hD, Matrix.mul_assoc]

/-- Exact closure of the compact representation under the unmasked ProbCons
operator with the full self-sequence blocks reset to identity on every round. -/
theorem compact_consistency (owner : R → S) (D : Matrix R R ℝ)
    (U : Matrix R K ℝ) (H : Matrix K K ℝ)
    (hblock : BlockDiagonal owner D) (hD : Dᵀ = D) :
    consistency owner (represented D U H) =
      represented (correctedDiagonal owner
        (nextFeatures D U * nextCore (S := S) U H * (nextFeatures D U)ᵀ))
        (nextFeatures D U) (nextCore (S := S) U H) := by
  let L : Matrix R R ℝ := U * H * Uᵀ
  let W : Matrix R R ℝ := nextFeatures D U * nextCore (S := S) U H * (nextFeatures D U)ᵀ
  have hW : W = (Fintype.card S : ℝ)⁻¹ • (L * L + D * L + L * D) :=
    next_gram D U H hD
  have hexpand : (Fintype.card S : ℝ)⁻¹ • ((D + L) * (D + L)) =
      (Fintype.card S : ℝ)⁻¹ • (D * D) + W := by
    rw [hW, ← smul_add]
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  rw [consistency_matrix]
  change resetIdentity owner ((Fintype.card S : ℝ)⁻¹ • ((D + L) * (D + L))) =
    correctedDiagonal owner W + W
  rw [hexpand, reset_add_block_diagonal owner _ W
    (block_diagonal_smul owner _ (block_diagonal_product owner D D hblock hblock) _),
    corrected_representation]

 theorem block_part_transpose (owner : R → S) (A : Matrix R R ℝ) :
    (blockPart owner A)ᵀ = blockPart owner Aᵀ := by
  ext a b
  simp [blockPart, eq_comm]

 theorem corrected_symmetric (owner : R → S) (A : Matrix R R ℝ) (hA : Aᵀ = A) :
    (correctedDiagonal owner A)ᵀ = correctedDiagonal owner A := by
  simp only [correctedDiagonal, Matrix.transpose_sub, Matrix.transpose_one, block_part_transpose, hA]

 theorem gram_symmetric (U : Matrix R K ℝ) (H : Matrix K K ℝ) (hH : Hᵀ = H) :
    (U * H * Uᵀ)ᵀ = U * H * Uᵀ := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hH, Matrix.mul_assoc]

 theorem next_core_symmetric (U : Matrix R K ℝ) (H : Matrix K K ℝ) (hH : Hᵀ = H) :
    (nextCore (S := S) U H)ᵀ = nextCore (S := S) U H := by
  simp only [nextCore, Matrix.transpose_smul, Matrix.fromBlocks_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero, hH, Matrix.mul_assoc]

 theorem doubled_width : Fintype.card (K ⊕ K) = 2 * Fintype.card K := by
  simp [two_mul]

/-- Column features can be added before profile scoring. Only cross-profile
sequence pairs occur, so the block-diagonal correction contributes zero. -/
def featureSum (U : Matrix R K ℝ) (A : Finset R) : K → ℝ := fun i => ∑ a ∈ A, U a i

def bilinear (H : Matrix K K ℝ) (x y : K → ℝ) : ℝ := ∑ i : K, ∑ j : K, x i * H i j * y j

 theorem gram_entry (U : Matrix R K ℝ) (H : Matrix K K ℝ) (a b : R) :
    (U * H * Uᵀ) a b = bilinear H (U a) (U b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, bilinear, Finset.sum_mul]
  rw [Finset.sum_comm]

 theorem profile_bilinear (owner : R → S) (D : Matrix R R ℝ)
    (U : Matrix R K ℝ) (H : Matrix K K ℝ) (hD : BlockDiagonal owner D)
    (A B : Finset R) (hdisjoint : ∀ a ∈ A, ∀ b ∈ B, owner a ≠ owner b) :
    (∑ a ∈ A, ∑ b ∈ B, represented D U H a b) =
      bilinear H (featureSum U A) (featureSum U B) := by
  have hentry : ∀ a ∈ A, ∀ b ∈ B, represented D U H a b = bilinear H (U a) (U b) := by
    intro a ha b hb
    simp only [represented, Matrix.add_apply, hD a b (hdisjoint a ha b hb), zero_add, gram_entry]
  calc
    (∑ a ∈ A, ∑ b ∈ B, represented D U H a b) =
        ∑ a ∈ A, ∑ b ∈ B, ∑ i : K, ∑ j : K, U a i * H i j * U b j := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      exact hentry a ha b hb
    _ = ∑ a ∈ A, ∑ i : K, ∑ j : K, ∑ b ∈ B, U a i * H i j * U b j := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ i : K, ∑ j : K, ∑ a ∈ A, ∑ b ∈ B, U a i * H i j * U b j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = bilinear H (featureSum U A) (featureSum U B) := by
      simp only [bilinear, featureSum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm

end AnchorConsistency
