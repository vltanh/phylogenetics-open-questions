module
public import ShiftSP.Greedy
@[expose] public noncomputable section
namespace ShiftSP
open Finset
open scoped Classical

theorem accuracy (n s eps K A E X Y : ℝ) (hn : 0 < n) (hs : 0 < s)
    (he : 0 < eps) (hk : 0 ≤ K) (ha : 0 ≤ A)
    (star : n*A ≤ 8*Y) (sampleSize : 256*K ≤ s*eps^2)
    (energy : s*E ≤ n^2*K*A)
    (bound : 2*(eps*n/32)*(X-Y) ≤ 4*(eps*n/32)^2*A + E) :
    X ≤ (1+eps)*Y := by
  have hy : 0 ≤ Y := by nlinarith
  have err : E ≤ n*eps^2*Y/32 := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [energy,mul_le_mul_of_nonneg_left star (show 0 ≤ n*K by positivity),
      mul_le_mul_of_nonneg_right sampleSize (show 0 ≤ n*Y by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < eps*n by positivity)
  linarith only [bound,err,mul_le_mul_of_nonneg_left star (show 0 ≤ eps^2*n by positivity)]

variable {I J X : Type} [Fintype I] [Fintype J]

variable [LinearOrder I] (D : Code X J) (K : ℝ) (h : Valid D K)

include h in
theorem approx [Nonempty I] (eps : ℝ) (he : 0 < eps)
    (m : ℕ) (hm : 0 < m) (size : 256*K ≤ m*eps^2) (y : I → X) :
    ∃ j : I, ∃ l : List I, l.length = m ∧ ∀ x : I → X,
      (∀ i, localCost D (y j) (est (field D (y j) y) l)
        (eps*(Fintype.card I : ℝ)/32) x i (x i) ≤
        localCost D (y j) (est (field D (y j) y) l)
        (eps*(Fintype.card I : ℝ)/32) x i (y i)) →
      score D x ≤ (1+eps)*score D y := by
  obtain ⟨j,b⟩ := anchor D K h y
  obtain ⟨l,hl,c⟩ := sample (field D (y j) y) m hm
  refine ⟨j,l,hl,?_⟩
  intro x best
  have d := comparison D K h _ _ _ (by positivity) x y best
  refine accuracy _ _ eps K _ _ _ _ (by positivity) (by positivity) he h.nonneg ?_ b size ?_ d
  · exact sum_nonneg fun i _ => sqNonneg _
  refine c.trans ?_
  rw [pow_two, mul_assoc, mul_assoc, ← mul_assoc _ K]
  exact mul_le_mul_of_nonneg_left (vectorBudget D K h (y j) y) (by positivity)

end ShiftSP
