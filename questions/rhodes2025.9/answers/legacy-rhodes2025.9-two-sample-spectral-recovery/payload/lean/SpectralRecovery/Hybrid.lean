import SpectralRecovery.Kernel

/-! Exact recovery of binary inheritance and pairwise inheritance correlation. -/

noncomputable section
namespace SpectralRecovery
namespace Hybrid

open Kernel

def decodeGamma (u v : ℝ) : ℝ := (1 + u - v) / 2

def decodeRho (u v : ℝ) : ℝ :=
  1 - (1 - u - v) / (2 * decodeGamma u v * (1 - decodeGamma u v))

def massAt (A κ t : ℝ) : ℝ := A / κ * Real.exp (-κ * t)

theorem gamma_inverse (γ ρ : ℝ) :
    decodeGamma (leftMass γ ρ) (rightMass γ ρ) = γ := by
  unfold decodeGamma leftMass rightMass
  ring

theorem rho_inverse (γ ρ : ℝ) (hγ : γ ≠ 0) (hγ' : γ ≠ 1) :
    decodeRho (leftMass γ ρ) (rightMass γ ρ) = ρ := by
  unfold decodeRho
  rw [gamma_inverse]
  have hc : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ')
  unfold leftMass rightMass
  field_simp [hγ, hc]
  <;> ring

/-- The two diagonal transition ratios identify both parameters jointly. -/
theorem pair_inheritance_injective (γ ρ γ' ρ' : ℝ)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1)
    (hL : leftMass γ ρ = leftMass γ' ρ')
    (hR : rightMass γ ρ = rightMass γ' ρ') :
    γ = γ' ∧ ρ = ρ' := by
  have hG : γ = γ' := by
    calc
      γ = decodeGamma (leftMass γ ρ) (rightMass γ ρ) := (gamma_inverse γ ρ).symm
      _ = decodeGamma (leftMass γ' ρ') (rightMass γ' ρ') := by rw [hL, hR]
      _ = γ' := gamma_inverse γ' ρ'
  constructor
  · exact hG
  · subst γ'
    calc
      ρ = decodeRho (leftMass γ ρ) (rightMass γ ρ) := (rho_inverse γ ρ hγ hγ1).symm
      _ = decodeRho (leftMass γ ρ') (rightMass γ ρ') := by rw [hL, hR]
      _ = ρ' := rho_inverse γ ρ' hγ hγ1

theorem boundary_mass_from_amplitude (κ p b t : ℝ) (hκ : κ ≠ 0) :
    massAt (κ * p * Real.exp (κ * b)) κ t =
      p * Real.exp (-κ * (t - b)) := by
  unfold massAt
  rw [show -κ * (t - b) = κ * b + -κ * t by ring, Real.exp_add]
  field_simp [hκ]
  <;> ring

theorem positive_boundary_mass (A κ t : ℝ) (hA : 0 < A) (hκ : 0 < κ) :
    0 < massAt A κ t :=
  mul_pos (div_pos hA hκ) (Real.exp_pos _)

theorem diagonal_ratio_inverse (p γ ρ : ℝ) (hp : p ≠ 0)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) :
    decodeGamma ((p * leftMass γ ρ) / p) ((p * rightMass γ ρ) / p) = γ ∧
    decodeRho ((p * leftMass γ ρ) / p) ((p * rightMass γ ρ) / p) = ρ := by
  have hL : p * leftMass γ ρ / p = leftMass γ ρ := by field_simp [hp]
  have hR : p * rightMass γ ρ / p = rightMass γ ρ := by field_simp [hp]
  rw [hL, hR]
  exact ⟨gamma_inverse γ ρ, rho_inverse γ ρ hγ hγ1⟩

theorem independent_inverse (γ : ℝ) :
    decodeGamma (γ ^ 2) ((1 - γ) ^ 2) = γ := by
  unfold decodeGamma
  ring

theorem common_inverse (γ : ℝ) :
    decodeGamma γ (1 - γ) = γ := by
  unfold decodeGamma
  ring

end Hybrid
end SpectralRecovery
