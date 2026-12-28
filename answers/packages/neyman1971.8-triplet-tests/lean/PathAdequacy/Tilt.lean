module
public import PathAdequacy.Ratio
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PathAdequacy
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

theorem project_sum (p : X → ℝ) (f : X → ℕ) (S : Finset ℕ)
    (supp : ∀ x, p x ≠ 0 → f x ∈ S) (g : ℕ → ℝ) :
    (∑ k ∈ S, byCount p f k * g k) = ∑ x, p x * g (f x) := by
  simp only [byCount,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases e : p x = 0
  · simp [e]
  simp [supp x e]

theorem tilt_le (p : X → ℝ) (f : X → ℕ) (L U : ℕ) (b g : ℕ → ℝ)
    (supp : ∀ x, p x ≠ 0 → f x ∈ Icc L U)
    (adj : boundedRatio (byCount p f) b L U)
    (hb : ∀ k ∈ Icc L U, 0 < b k) (mon : Monotone g)
    (bound : (∑ k ∈ Icc L U, b k * g k) ≤ ∑ k ∈ Icc L U, b k)
    (hn : ∀ x, 0 ≤ p x) :
    (∑ x, p x * g (f x)) ≤ ∑ x, p x := by
  by_cases e : L ≤ U
  · have pos : 0 < ∑ k ∈ Icc L U, b k :=
      sum_pos hb ⟨L,mem_Icc.mpr ⟨le_rfl,e⟩⟩
    have eq : (∑ k ∈ Icc L U, byCount p f k) = ∑ x, p x := by
      simpa only [mul_one] using project_sum p f _ supp (fun _ => 1)
    have h := compare_rows hb adj g mon
    rw [eq,project_sum p f _ supp] at h
    exact le_of_mul_le_mul_right (h.trans (mul_le_mul_of_nonneg_left bound
      (sum_nonneg fun x _ => hn x))) pos
  have zero (x) : p x = 0 := by
    by_contra ne
    exact e (le_trans (mem_Icc.mp (supp x ne)).1 (mem_Icc.mp (supp x ne)).2)
  simp [zero]

theorem weighted_step {n m : ℕ} (j : Fin n) (w : Obs n → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hp : LocalBound w) (F : Sample n m → ℝ) (nn : ∀ x, 0 ≤ F x)
    (same : preserves j F) (L R : ℕ) (c : ℝ)
    (marg : ∀ x, F x ≠ 0 → before j x = L ∧ after j x = R ∧
      (occupies j x : ℝ) = L + (R:ℝ) + 2*c)
    (l : ℕ) (lo : 0 ≤ c + l)
    (bottom : ∀ x, F x ≠ 0 → l ≤ tally (span j) x)
    (b g : ℕ → ℝ) (pos : ∀ k ∈ Icc l (min L R), 0 < b k)
    (recurrence : ∀ k, l ≤ k → k < min L R →
       b (k+1) * (2 * (k+1:ℝ) * (c+k+1)) = b k * ((L-k:ℝ)*(R-k:ℝ)))
    (mon : Monotone g)
    (bound : (∑ k ∈ Icc l (min L R), b k * g k) ≤ ∑ k ∈ Icc l (min L R), b k) :
    (∑ x, productLaw w x * F x * g (tally (span j) x)) ≤ ∑ x, productLaw w x * F x := by
  apply tilt_le _ (tally (span j)) l (min L R) b g _ _ pos mon bound
  · intro x
    exact mul_nonneg (prod_nonneg fun i _ => hw _) (nn x)
  · intro x h
    have fx := right_ne_zero_of_mul h
    obtain ⟨a,d,_⟩ := marg x fx
    rw [← a,← d,before,after]
    exact mem_Icc.mpr ⟨bottom x fx,le_min (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩
  · refine ratio_of_recurrence (fun k => 2 * (k+1:ℝ) * (c+k+1))
      (fun k => (L-k:ℝ)*(R-k:ℝ)) ?_ (fun k _ _ => ratio_step j w hw hp F nn same L R c marg k)
      recurrence pos
    intro k hk _
    have h : (l : ℝ) ≤ k := by exact_mod_cast hk
    apply mul_pos (by positivity)
    linarith

end PathAdequacy
