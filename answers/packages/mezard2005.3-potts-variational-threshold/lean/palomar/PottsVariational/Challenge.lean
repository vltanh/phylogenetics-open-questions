module

public import PottsVariational.Model

@[expose] public section

open scoped BigOperators

namespace PottsVariational

theorem scaling_preserves_negativity (T : Trial q n) (k : ℕ) (lam mu : ℝ)
    (hq : 2 ≤ q) (hT : consistent T) (hlam : 0 < lam) (hmu : lam < mu ∧ mu < 1)
    (hneg : complexity T k lam < 0) :
    consistent (scale T (lam / mu)) ∧ complexity (scale T (lam / mu)) k mu < 0 := by
  sorry

theorem rare_trial_valid {q : ℕ} (color : Fin q) (p t : ℝ) (hq : 2 ≤ q)
    (hp : 0 < p) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hsmall : p < 1 / (1 + ((q : ℝ)-1)*t)) :
    consistent (rareTrial color p t) ∧ positiveAtoms (rareTrial color p t) := by
  sorry

theorem negative_discriminant_curvature (q k : ℕ) (lam : ℝ) (hk : 2 ≤ k)
    (hlam : 0 < lam) (hd : curvatureDiscriminant q k lam < 0) (x : ℝ) :
    let a := (1-lam)/(q : ℝ)
    0 < (a + lam*x)*(1-(a+lam*x)) - (k : ℝ)*lam^2*x*(1-x) := by
  sorry

theorem negative_discriminant_contracts (q k : ℕ) (lam : ℝ) (hq : 2 ≤ q)
    (hk : 2 ≤ k) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hd : curvatureDiscriminant q k lam < 0) :
    entropyContracts q k lam := by
  sorry

theorem five_state_witness :
    let T : Trial 5 2 := rareTrial 0 (1 / 1000) (199 / 200)
    consistent T ∧ positiveAtoms T ∧
    complexity T 2 (2 / 3) ∈ Set.Ioo (-(30 : ℝ) / 10 ^ 9) (-(28 : ℝ) / 10 ^ 9) ∧
    (2 : ℝ) / 3 < 67 / 100 ∧ entropyContracts 5 2 (67 / 100) := by
  sorry

end PottsVariational
