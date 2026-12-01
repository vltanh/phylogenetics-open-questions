import IntegerPAM.Defs
import IntegerPAM.Spectral
import IntegerPAM.Dominance
import IntegerPAM.Bellman
import IntegerPAM.Witness

noncomputable section
namespace IntegerPAM

 theorem pam_optimizer_parity {ι A : Type*} [Fintype ι] [DecidableEq ι] [Finite A]
    (c : SpectralCertificate ι) (gap : A → ℝ) (factors : A → List (ι × ι)) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ a,
      (Optimal (fun b => productPoly (gap b) (factors b)
          (fun ij => spectralTable c ij.1 ij.2)) (2*n+1) a ↔
       Optimal (fun b => productPoly (gap b) (factors b)
          (fun ij => spectralTable c ij.1 ij.2)) (2*N+1) a) ∧
      (Optimal (fun b => productPoly (gap b) (factors b)
          (fun ij => spectralTable c ij.1 ij.2)) (2*n+2) a ↔
       Optimal (fun b => productPoly (gap b) (factors b)
          (fun ij => spectralTable c ij.1 ij.2)) (2*N+2) a) :=
  optimizer_parity _

 theorem pam_optimizer_constant {ι A : Type*} [Fintype ι] [DecidableEq ι] [Finite A]
    (c : SpectralCertificate ι) (he : ∀ i, 0 ≤ c.eigen i)
    (gap : A → ℝ) (factors : A → List (ι × ι)) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ a,
      Optimal (fun b => productPoly (gap b) (factors b)
          (fun ij => spectralTable c ij.1 ij.2)) (n+1) a ↔
      Optimal (fun b => productPoly (gap b) (factors b)
          (fun ij => spectralTable c ij.1 ij.2)) (N+1) a :=
  optimizer_constant _ (fun a => likelihood_nonnegative c he (gap a) (factors a))

end IntegerPAM
