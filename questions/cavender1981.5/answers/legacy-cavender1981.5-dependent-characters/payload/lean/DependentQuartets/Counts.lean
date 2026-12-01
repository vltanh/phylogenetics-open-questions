module
public import DependentQuartets.Defs
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

def wrongCount (B : Block) (x : Outcome B) := count B .wrongA x+count B .wrongB x

theorem count_cast (B : Block) (e : Evidence) (x : Outcome B) :
    (count B e x : ℝ) = ∑ i : Fin B.b, if evidence (x i) = e then (1:ℝ) else 0 := by
  simp [count]

theorem wrongCount_cast (B : Block) (x : Outcome B) :
    (wrongCount B x : ℝ) = ∑ i : Fin B.b, if wrong (x i) then (1:ℝ) else 0 := by
  simp only [wrongCount,Nat.cast_add,count_cast,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases h : evidence (x i) <;> simp [wrong,h]

theorem wrongCount_le (B : Block) (x : Outcome B) : wrongCount B x ≤ B.b := by
  have h : (wrongCount B x : ℝ) ≤ B.b := by
    rw [wrongCount_cast]
    calc
      _ ≤ ∑ i : Fin B.b, (1:ℝ) := Finset.sum_le_sum (fun i _ => by split <;> norm_num)
      _ = _ := by simp
  exact_mod_cast h

theorem wrongCount_mean (B : Block) (law : Law (Outcome B))
    (ad : ∀ i, (∑ x : Outcome B, if wrong (x i) then law.mass x else 0) ≤ B.q) :
    (∑ x, law.mass x*(wrongCount B x:ℝ)) ≤ B.b*B.q := by
  simp only [wrongCount_cast,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i : Fin B.b, B.q := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [mul_ite,mul_one,mul_zero] using ad i
    _ = _ := by simp [mul_comm]

end DependentQuartets
