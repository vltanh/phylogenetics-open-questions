module
public import RelativeBlocks.Grid
public import RelativeBlocks.Input

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

/-- `lem:bins` The running minimum bin count is the count at the minimum length. -/
theorem streaming_bins (m n : ℕ) :
    binsFor (min m n) = min (binsFor m) (binsFor n) ∧
    ∃ d : ℕ, binsFor m = 2^d * binsFor (min m n) := by
  have h : Monotone (fun k => 49 * Nat.log 2 k / 100) :=
    fun _ _ hab => Nat.div_le_div_right (Nat.mul_le_mul_left 49 (Nat.log_mono_right hab))
  have h' : Monotone binsFor :=
    fun _ _ hab => Nat.pow_le_pow_right (by decide) (h hab)
  refine ⟨h'.map_min,⟨49 * Nat.log 2 m / 100 - 49 * Nat.log 2 (min m n) / 100, ?_⟩⟩
  unfold binsFor gridPower
  rw [← pow_add, Nat.sub_add_cancel (h (min_le_left m n))]

/-- `lem:bins` Quotient and remainder give the proportional endpoint. -/
theorem streaming_cut (n b j : ℕ) (hb : 0 < b) :
    cut n b j = (n / b)*j + (n % b)*j/b := by
  have h : j*n = b*((n/b)*j)+(n%b)*j := by
    calc
      j*n = (b*(n/b)+n%b)*j := by rw [Nat.div_add_mod,mul_comm]
      _ = _ := by ring
  unfold cut
  rw [h,Nat.mul_add_div hb]

/-- `lem:bins` Adding consecutive fine bins gives the exact coarse sum for any word length. -/
theorem streaming_halving (n b j : ℕ) (Y : ℕ → ℝ) :
    (∑ t ∈ bin n (2*b) (2*j), Y t) + (∑ t ∈ bin n (2*b) (2*j+1), Y t) =
      ∑ t ∈ bin n b j, Y t := by
  have h (i : ℕ) : cut n (2*b) (2*i) = cut n b i := by
    unfold cut
    rw [mul_assoc,Nat.mul_div_mul_left _ _ (by decide)]
  unfold bin
  rw [sum_Ico_consecutive _ (cut_mono n (2*b) (Nat.le_succ (2*j)))
      (cut_mono n (2*b) (Nat.le_succ (2*j+1))),
    show (2*j+1).succ = 2*(j+1) by omega,h,h]

end RelativeBlocksProof
