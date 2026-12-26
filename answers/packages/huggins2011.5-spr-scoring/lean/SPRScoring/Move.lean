module
public import SPRScoring.Size
@[expose] public noncomputable section
namespace SPRScoring
open scoped Classical
open Finset SimpleGraph

theorem increment (W A d x : ℝ) :
    charge W A (d+x) - charge W A d = 2*(W*d-A)*x + W*x^2 := by
  unfold charge
  ring

theorem singleCross {p b : ℕ} (W : ℝ) (A d : Fin p → Fin b → ℝ) (x : Fin b → ℝ) :
    (∑ j, ∑ i, (charge W (A i j) (d i j+x j) - charge W (A i j) (d i j))) =
      (∑ j, (∑ i, 2*(W*d i j - A i j))*x j) + W*p*(∑ j, (x j)^2) := by
  simp_rw [increment, sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  ring

theorem coupleCross {p b : ℕ} (W : ℝ) (A d : Fin p → Fin b → ℝ)
    (x : Fin p → ℝ) (y : Fin b → ℝ) :
    (∑ i, ∑ j, charge W (A i j) (d i j+x i+y j)) =
    (∑ i, ∑ j, charge W (A i j) (d i j+x i)) +
    (∑ i, ∑ j, charge W (A i j) (d i j+y j)) -
    (∑ i, ∑ j, charge W (A i j) (d i j)) + 2*W*(∑ i, x i)*(∑ j, y j) := by
  have pair (i : Fin p) (j : Fin b) :
      charge W (A i j) (d i j+x i+y j) =
        charge W (A i j) (d i j+x i) + charge W (A i j) (d i j+y j) -
        charge W (A i j) (d i j) + 2*W*x i*y j := by
    unfold charge
    ring
  simp only [pair,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul]

theorem residualCharge (W l z r lr zp zc zr : ℝ) :
    (zc-zp-zr + W*(l-z)*z) + (-(lr-zr) + W*(l-z)*r) =
    zc - zp - lr + W*(l-z)*(z+r) := by ring

theorem heightStep {b : ℕ} (k : ℝ) (d g u v : Fin b → ℝ)
    (h : ∀ j, movesInto k (d j) (u j) (v j)) :
    let y := fun j => d j + 1 - u j - v j
    (∑ j, y j) = (∑ j, d j) + b - ((∑ j, u j) + ∑ j, v j) ∧
    (∑ j, g j*y j) = (∑ j, g j*d j) + (∑ j, g j) -
      (∑ j, g j*u j) - (∑ j, g j*v j) ∧
    (∑ j, (y j)^2) = (∑ j, (d j)^2) + 2*(∑ j, d j) +
      2*(k-1)*((∑ j, u j) + ∑ j, v j) + b - (∑ j, u j) + (∑ j, v j) := by
  let y := fun j => d j + 1 - u j - v j
  have sq (j : Fin b) : (y j)^2 = (d j)^2 + 2*d j + 2*(k-1)*(u j+v j) + 1 - u j + v j := by
    unfold y
    rcases h j with ⟨a,c⟩|⟨a,c|c,e⟩
    · rw [a,c];ring
    · rw [a,c,e];ring
    rw [a,c,e];ring
  refine ⟨?_,?_,?_⟩
  · simp [sum_add_distrib,sum_sub_distrib];ring
  · simp [mul_sub,mul_add,sum_add_distrib,sum_sub_distrib]
  change (∑ j, (y j)^2) = _
  simp only [sq,sum_add_distrib,sum_sub_distrib,← mul_sum]
  simp

end SPRScoring
