module
public import OrderlySplits.Vertex
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

def Tiny (x : ℝ) := x = 0 ∨ x = 1 ∨ x = -1

theorem tiny_bound (A : Matrix ι ι ℝ) (m : ∀ i j, Tiny (A i j))
    (n : 0 < Fintype.card ι) : A.det ^ 2 ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι := by
  let N := Fintype.card ι
  have pos : (0:ℝ) < N := by exact_mod_cast n
  have H := posSemidef_conjTranspose_mul_self A
  let z := H.isHermitian.eigenvalues
  have d : A.det ^ 2 = ∏ i, z i := by
    have e := H.isHermitian.det_eq_prod_eigenvalues
    rw [det_mul,det_conjTranspose,star_trivial,← sq] at e
    exact e
  have tr : ∑ i, z i ≤ (N:ℝ) * N := by
    have g : (A.conjTranspose * A).trace = ∑ i, z i := H.isHermitian.trace_eq_sum_eigenvalues
    rw [← g]
    have u : (N:ℝ) * N = ∑ _i : ι, ∑ _j : ι, (1:ℝ) := by simp [N]
    rw [u]
    apply sum_le_sum
    intro i _
    simp only [diag_apply,Matrix.mul_apply,conjTranspose_apply,star_trivial]
    apply sum_le_sum
    intro j _
    rcases m j i with k|k|k <;> rw [k] <;> norm_num
  have k : ∀ i ∈ univ, 0 ≤ z i := fun i _ => H.eigenvalues_nonneg i
  have q := Real.geom_mean_le_arith_mean univ (fun _ : ι => 1) z (by simp)
    (by simpa using pos) k
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at q
  rw [d,← Real.rpow_inv_natCast_pow (prod_nonneg k) n.ne']
  exact pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg k) _) (q.trans ((div_le_iff₀ pos).mpr tr)) _

theorem tiny_integral (A : Matrix ι ι ℝ) (m : ∀ i j, Tiny (A i j)) :
    ∃ k : ℤ, A.det = k := by
  have l (i j : ι) : ∃ k : ℤ, A i j = k := by
    rcases m i j with g|g|g
    · exact ⟨0,by simp [g]⟩
    · exact ⟨1,by simp [g]⟩
    exact ⟨-1,by simp [g]⟩
  choose f h using l
  let M := Matrix.of f
  have e : A = (Int.castRingHom ℝ).mapMatrix M := by
    ext i j
    exact h i j
  exact ⟨M.det,by rw [e,← RingHom.map_det];rfl⟩

theorem integer_coordinate {A : Matrix ι ι ℝ} {x : ι → ℝ}
    (m : ∀ i j, Tiny (A i j)) (g : ∀ i, Tiny ((A *ᵥ x) i))
    (n : 0 < Fintype.card ι) (i : ι) (u : 0 ≤ x i) :
    ∃ k : ℕ, k ^ 2 ≤ Fintype.card ι ^ Fintype.card ι ∧ (k:ℝ) = |A.det| * x i := by
  let B := A.updateCol i (A *ᵥ x)
  have r : ∀ j l, Tiny (B j l) := by
    intro j l
    rw [show B j l = _ from updateCol_apply]
    split
    · exact g j
    exact m j l
  have e : B.det = A.det * x i := by
    unfold B
    rw [← cramer_apply,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,
      smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
  obtain ⟨k,w⟩ := tiny_integral B r
  have c : (↑k.natAbs : ℝ) = |B.det| := by rw [w];simp
  refine ⟨k.natAbs,?_,?_⟩
  · have j := tiny_bound B r n
    rw [← sq_abs,c.symm] at j
    exact_mod_cast j
  rw [c,e,abs_mul,abs_of_nonneg u]

end OrderlySplits
