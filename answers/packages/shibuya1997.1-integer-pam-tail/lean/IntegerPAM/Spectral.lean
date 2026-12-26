import IntegerPAM.Defs

noncomputable section
open scoped BigOperators
namespace IntegerPAM

/-- A verifiable diagonalization over the reals.  Algebraicity is an algorithmic
input restriction, not needed for the mathematical identities. -/
structure SpectralCertificate.{u} (ι : Type u) [Fintype ι] [DecidableEq ι] where
  P : Matrix ι ι ℝ
  U : Matrix ι ι ℝ
  V : Matrix ι ι ℝ
  eigen : ι → ℝ
  stationary : ι → ℝ
  stationary_pos : ∀ i, 0 < stationary i
  positive : ∀ (i j : ι), (0 : ℝ) < P i j
  UV : U * V = 1
  VU : V * U = 1
  reconstruct : P = U * Matrix.diagonal eigen * V

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

 theorem spectral_power (c : SpectralCertificate ι) (n : ℕ) :
    c.P ^ n = c.U * Matrix.diagonal (fun i => c.eigen i ^ n) * c.V := by
  induction n with
  | zero => simpa using c.UV.symm
  | succ n ih =>
      rw [pow_succ, ih, c.reconstruct]
      calc
        (c.U * Matrix.diagonal (fun i => c.eigen i ^ n) * c.V) *
            (c.U * Matrix.diagonal c.eigen * c.V) =
            c.U * Matrix.diagonal (fun i => c.eigen i ^ n) *
              (c.V * c.U) * Matrix.diagonal c.eigen * c.V := by noncomm_ring
        _ = c.U * Matrix.diagonal (fun i => c.eigen i ^ (n + 1)) * c.V := by
          rw [c.VU, mul_one]
          rw [mul_assoc c.U, Matrix.diagonal_mul_diagonal]
          simp only [pow_succ]

 def spectralTable.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (c : SpectralCertificate ι) (i j : ι) : ExpPoly :=
  ∑ r : ι, MonoidAlgebra.single (c.eigen r)
    (c.U i r * c.V r j / c.stationary j)

 theorem table_eval (c : SpectralCertificate ι) (i j : ι) (n : ℕ) :
    eval (spectralTable c i j) n = (c.P ^ n) i j / c.stationary j := by
  unfold spectralTable
  simp only [eval, map_sum, eval_single]
  rw [spectral_power, Matrix.mul_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.mul_diagonal]
  ring

 theorem positive_power [Nonempty ι] (c : SpectralCertificate ι) (n : ℕ) (i j : ι) :
    0 < (c.P ^ (n + 1)) i j := by
  induction n generalizing i j with
  | zero => simpa using c.positive i j
  | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_pos
      · intro r hr
        exact mul_pos (by simpa using ih i r) (c.positive r j)
      · exact Finset.univ_nonempty

 theorem table_positive [Nonempty ι] (c : SpectralCertificate ι)
    (i j : ι) (n : ℕ) : 0 < eval (spectralTable c i j) (n + 1) := by
  rw [table_eval]
  exact div_pos (positive_power c n i j) (c.stationary_pos j)

 theorem likelihood_positive [Nonempty ι] (c : SpectralCertificate ι)
    (gap : ℝ) (hgap : 0 < gap) (factors : List (ι × ι)) (n : ℕ) :
    0 < eval (productPoly gap factors (fun ij => spectralTable c ij.1 ij.2)) (n + 1) := by
  rw [eval_product]
  apply mul_pos hgap
  apply List.prod_pos
  intro x hx
  obtain ⟨ij, hij, rfl⟩ := List.mem_map.mp hx
  exact table_positive c ij.1 ij.2 n

end IntegerPAM

namespace IntegerPAM
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

 theorem table_nonnegative (c : SpectralCertificate ι) (he : ∀ i, 0 ≤ c.eigen i)
    (i j : ι) : NonnegativeBases (spectralTable c i j) := by
  classical
  intro b hb
  unfold spectralTable
  rw [MonoidAlgebra.coeff_sum]
  change (Finsupp.applyAddHom b) (∑ r : ι,
    (MonoidAlgebra.single (c.eigen r)
      (c.U i r * c.V r j / c.stationary j)).coeff) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro r hr
  exact nonnegative_single _ _ (he r) b hb

 theorem likelihood_nonnegative (c : SpectralCertificate ι) (he : ∀ i, 0 ≤ c.eigen i)
    (gap : ℝ) (factors : List (ι × ι)) :
    NonnegativeBases (productPoly gap factors (fun ij => spectralTable c ij.1 ij.2)) :=
  nonnegative_product gap factors _ (fun ij => table_nonnegative c he ij.1 ij.2)

end IntegerPAM
