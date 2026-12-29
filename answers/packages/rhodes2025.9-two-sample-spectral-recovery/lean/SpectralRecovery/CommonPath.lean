module

public import SpectralRecovery.PacketData
public import SpectralRecovery.Tensor

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Packets
noncomputable section
open scoped Classical

open Finset

variable {ι R S : Type} [Fintype ι] [Fintype R] [Fintype S]

/-- `thm:commonpath` The common-route density recovers the mass of each distinct positive rate curve. -/
theorem common_path (n : ι → ℕ) (hn : ∀ i, 2 ≤ n i) (a b : ι → ℝ)
    (x : R → ι → ℝ) (c : R → ℝ) (y : S → ι → ℝ) (d : S → ℝ)
    (u : ι → ℝ) (hu : ∀ i, 0 < u i)
    (lo hi : ι → ℝ) (hab : ∀ i, lo i < hi i)
    (h : BoxLaw lo hi (pathLaw n a b x c) (pathLaw n a b y d)) :
    coefficient x c u = coefficient y d u := by
  have inj : Function.Injective (drops n) := by
    intro v w he
    funext i
    have hi : 2 ≤ (n i:ℝ) := by exact_mod_cast hn i
    exact mul_left_cancel₀ (show (n i:ℝ)-1 ≠ 0 by linarith) (congrFun he i)
  have split {Z : Type} [Fintype Z] (z : Z → ι → ℝ) (w : Z → ℝ) :
      coefficient (fun j => drops n (z j)) (fun j => w j * pathFactor n a b (z j)) (drops n u)
        = coefficient z w u * pathFactor n a b u := by
    unfold coefficient
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    by_cases e : z j = u
    · simp [e]
    · simp [inj.eq_iff,e]
  have pos : 0 < pathFactor n a b u :=
    prod_pos (fun i _ => mul_pos (hu i) (Real.exp_pos _))
  apply mul_right_cancel₀ pos.ne'
  rw [← split x c, ← split y d]
  exact box_coefficients _ _ _ _ _ lo hi hab h


end
end SpectralRecovery.Packets
