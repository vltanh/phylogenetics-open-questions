module

public import BoundaryTrees.Tests
public import BoundaryTrees.Canopy

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]
variable {r g p : X → Character} {U V : Signal X} {S T : Finset (Finset X)} {s t : Finset X}
variable {a b : Finset X → Spectrum} {f : Spectrum} {d e h k : Character}
variable {D : Law} {Q : Signal X}

lemma exp_int (z : ℤ) (x : ℝ) : Real.exp (z*x) = Real.exp x ^ z := by
  rw [← Real.log_exp x,← Real.log_zpow,Real.exp_log (zpow_pos (Real.exp_pos x) z),Real.log_exp]

lemma size_pos : (Fintype.card (X → Character) : ℝ) ≠ 0 :=
  by exact_mod_cast (Fintype.card_pos (α := X → Character)).ne'

lemma exp_index (u : healthy U) (r : X → Character) :
    Real.exp ((Fintype.card (X → Character) : ℝ) * index U r) = powerIndex U r := by
  rw [index,walsh,mul_inv_cancel_left₀ size_pos,Real.exp_sum,powerIndex]
  refine prod_congr rfl (fun g _ => ?_)
  rw [kernel,show (∏ x, chi (r x) (g x)) = ((∏ x, signBit (r x) (g x) : ℤ) : ℝ)
    by simp [chi,Int.cast_prod],exp_int,Real.exp_log (u.2 g)]

/-- `prop:powers` A multiplicative formula avoiding logarithms and exponentials. -/
theorem Proof.powers {X : Type} [Fintype X] [DecidableEq X]
    (U V : Signal X) (u : healthy U) (v : healthy V)
    (r : X → Character) (s : Finset X) (h : Character) :
    (index U r = index V r ↔ powerIndex U r = powerIndex V r) ∧
    splitSpectrum U s h ^ Fintype.card (X → Character) = powerSplit U s h := by
  constructor
  · rw [← exp_index u,← exp_index v,Real.exp_eq_exp,mul_right_inj' size_pos]
  rw [splitSpectrum,← Real.exp_natCast_mul,restore,mul_sum,Real.exp_sum,powerSplit]
  refine prod_congr rfl (fun d _ => ?_)
  rw [mul_left_comm,← exp_index u,show chi d h - 1 = ((signBit d h - 1 : ℤ) : ℝ)
    by simp [chi],exp_int]

end
end BoundaryTrees
