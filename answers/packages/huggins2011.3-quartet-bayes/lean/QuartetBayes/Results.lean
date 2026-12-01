module
public import QuartetBayes.Defs
public section

namespace QuartetBayes
open scoped BigOperators

/-- A binary tree induces one resolved quartet on each four-set. -/
theorem binaryCount {n : ℕ} (hn : 4 ≤ n) (a : Fin n) (S : Sides n)
    (hS : Binary a S) : (qs S).card = n.choose 4 := by
  sorry

/-- Proposition 1 for any candidate and possibly unresolved observations. -/
theorem riskIdentity {n m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (P : Fin m → Sides n) (S : Sides n) :
    risk w P S = (((qs S).card : ℝ) + ∑ i, w i * ((qs (P i)).card : ℝ))/2 -
      agree w P S := by
  sorry

/-- Exact affine conversion between the two binary optimization objectives. -/
theorem binaryIdentity {n m : ℕ} (hn : 4 ≤ n) (a : Fin n) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (P : Fin m → Sides n)
    (hP : ∀ i, Binary a (P i)) (S : Sides n) (hS : Binary a S) :
    risk w P S = (n.choose 4 : ℝ) - agree w P S := by
  rw [riskIdentity w hw hs P S, binaryCount hn a S hS]
  simp_rw [fun i => binaryCount hn a (P i) (hP i)]
  rw [← Finset.sum_mul, hs, one_mul]
  ring

/-- A four-leaf star against any resolved quartet costs half a unit. -/
theorem starOnFour (a : Fin 4) (S : Sides 4) (hS : Binary a S) :
    twoLoss ∅ S = 1/2 := by
  sorry

end QuartetBayes
