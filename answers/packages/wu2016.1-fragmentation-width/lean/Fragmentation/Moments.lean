module

public import Fragmentation.Series

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

/-- `lemma:moments` A transposed Vandermonde solve realizes arbitrary moments on the grid. -/
theorem moment_identity (N : ℕ) (g : ℕ → ℝ) (k : ℕ) (hk : k ≤ N) :
    ∑ i : Node N, moments N g i * grid i ^ k = g k := by
  let A := (Matrix.vandermonde (grid (N := N))).transpose
  have hu : IsUnit A.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    apply Fin.ext
    unfold grid at hij
    exact_mod_cast hij
  let z : Node N := ⟨k, Nat.lt_succ_of_le hk⟩
  have h : A.mulVec (moments N g) = fun i : Node N => g i.val := by
    change A.mulVec (A⁻¹.mulVec _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]
  have he := congrFun h z
  change (∑ i : Node N, grid i ^ k * moments N g i) = g k at he
  simpa only [mul_comm] using he

/-- `lemma:moments` Factorial scaling recovers a branch coefficient. -/
theorem kernel_moment (N : ℕ) (c : ℕ → ℕ → ℝ) (a d : ℕ) (ha : a ≤ N) (hd : d ≤ N) :
    ∑ i : Node N, ∑ j : Node N,
      coefficient N c i j * grid i ^ a * (grid j ^ d / d.factorial) = c a d := by
  calc
    _ = (∑ i : Node N, (∑ j : Node N, coefficient N c i j * grid j ^ d) * grid i ^ a) /
        d.factorial := by
        simp only [div_eq_mul_inv, sum_mul]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        ring
    _ = c a d := by
        simp only [coefficient, moment_identity N _ _ hd, moment_identity N _ _ ha]
        have hn : (d.factorial : ℝ) ≠ 0 := by positivity
        exact mul_div_cancel_right₀ _ hn

/-- `thm:grid` Resolve a total-dependent branch into coordinate products. -/
theorem branch_separation (N : ℕ) (c : ℕ → ℕ → ℝ) (f : Counts → ℝ) (r : Counts)
    (hr : r.sum ≤ N) :
    coarseBranch N (fun s => c s.sum) f r =
      ∑ i : Node N, ∑ j : Node N,
        coefficient N c i j * tagged (grid i) (grid j) r f := by
  simp only [coarseBranch, tagged_series N _ _ f r hr, series, mul_sum]
  conv_rhs =>
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm (s := (univ : Finset (Node N))) (t := range (N + 1))]
  apply sum_congr rfl
  intro d hd
  rw [← kernel_moment N c r.sum d hr (by simpa using hd)]
  simp only [sum_mul, mul_assoc]

end Fragmentation
