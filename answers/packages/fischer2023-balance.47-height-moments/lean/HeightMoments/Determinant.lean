module

public import HeightMoments.Grades
import all HeightMoments.Defs

public noncomputable section
namespace HeightMoments
open scoped BigOperators Matrix

theorem determinant_minor (M : Model) (n : ℕ) (z : ℚ) :
    (1-z • Q M n).det = 1 := by
  classical
  let A : Matrix (State n) (State n) ℚ := 1-z • Q M n
  have htri : A.BlockTriangular partCount := by
    intro i j h
    have hne : i≠j := by intro he; subst j; exact (lt_irrefl _) h
    simp [A,Matrix.one_apply,hne,q_zero_unless_increasing M i j h.le]
  rw [show (1-z • Q M n) = A by rfl, htri.det]
  have hB (k : ℕ) : A.toSquareBlock partCount k = 1 := by
    ext i j
    have h : partCount j.val ≤ partCount i.val :=
      (j.property.trans i.property.symm).le
    have h0 := q_zero_unless_increasing M i.val j.val h
    simp [A, Matrix.toSquareBlock_def, Matrix.toBlock, Matrix.one_apply, Subtype.ext_iff, h0]
  simp [hB]

theorem adjugate_geometric (M : Model) (n : ℕ) (hn : 2 ≤ n) (z : ℚ) :
    (1-z • Q M n).adjugate = ∑ h ∈ Finset.range (n-1), (z • Q M n)^h := by
  let A : Matrix (State n) (State n) ℚ := z • Q M n
  have hp : A^(n-1) = 0 := by
    rw [show A=z • Q M n by rfl, smul_pow, nilpotence M n hn, smul_zero]
  have ha : (∑ h ∈ Finset.range (n-1), A^h) * (1-A) = 1 := by
    rw [geom_sum_mul_neg, hp, sub_zero]
  have hb : (1-A) * (1-A).adjugate = 1 := by
    rw [Matrix.mul_adjugate, determinant_minor M n z, one_smul]
  calc
    _ = (∑ h ∈ Finset.range (n-1), A^h) * (1-A) * (1-A).adjugate := by rw [ha, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, hb, Matrix.mul_one]

theorem border_algebra (M : Model) (n : ℕ) (z : ℚ) :
    (border M n z).det = 1+(z-1)*rowSum ((1-z • Q M n).adjugate) := by
  classical
  let A : Matrix (State n) (State n) ℚ := 1-z • Q M n
  let B : Matrix (State n) PUnit.{1} ℚ := fun _ _ => 1
  let C : Matrix PUnit.{1} (State n) ℚ := fun _ t => (1-z)*initial t
  have hdet : A.det = 1 := determinant_minor M n z
  letI : Invertible A := ⟨A.adjugate,
    by rw [Matrix.adjugate_mul,hdet,one_smul],
    by rw [Matrix.mul_adjugate,hdet,one_smul]⟩
  let E : Option (State n) ≃ State n ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit (State n)
  have he : Matrix.reindex E E (border M n z) = Matrix.fromBlocks A B C 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [E,border,A,B,C,Matrix.reindex_apply,Matrix.fromBlocks,Matrix.one_apply]
  rw [← Matrix.det_reindex_self E, he, Matrix.det_fromBlocks₁₁, hdet, one_mul,
    Matrix.det_unique]
  change 1 - (C * A.adjugate * B) PUnit.unit PUnit.unit = 1+(z-1)*rowSum A.adjugate
  have hprod : (C * A.adjugate * B) PUnit.unit PUnit.unit = (1-z)*rowSum A.adjugate := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [rowSum, B, C, mul_one, Finset.mul_sum, mul_assoc]
  rw [hprod]
  ring


theorem border_geometric (M : Model) (n : ℕ) (hn : 2 ≤ n) (z : ℚ) :
    (border M n z).det = 1+(z-1)*rowSum (∑ h ∈ Finset.range (n-1), (z • Q M n)^h) := by
  rw [border_algebra,adjugate_geometric M n hn]

end HeightMoments
