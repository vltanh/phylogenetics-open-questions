import NJError.Main

/-! Proofs against the exact independent Challenge signatures. -/

namespace NJErrorChallenge
open NJError
open scoped BigOperators Matrix
noncomputable section

theorem nj_identity {α : Type} (d : α → α → ℝ) (a b c : NJError.Tree α) :
    reduced d (.node a b) c =
      (reduced d a c + reduced d b c - reduced d a b) / 2 := by
  exact @NJError.nj_identity α d a b c

theorem reduced_linear {α : Type} (r s : ℝ) (d e : α → α → ℝ) (a b : NJError.Tree α) :
    reduced (fun i j => r * d i j + s * e i j) a b =
      r * reduced d a b + s * reduced e a b := by
  exact @NJError.reduced_linear α r s d e a b

theorem reduced_expansion {α : Type} (d : α → α → ℝ) (a b : NJError.Tree α) :
    termValue (reducedTerms d a b) = reduced d a b ∧
    termCoefficients (reducedTerms d a b) = coefficients (erase a) (erase b) := by
  exact @NJError.reduced_expansion α d a b

theorem nj_uniform_bound {α : Type} (d : α → α → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ i j, |d i j| ≤ ε) (a b : NJError.Tree α) :
    |reduced d a b| ≤ 2 * ε := by
  exact @NJError.nj_uniform_bound α d ε hε h a b

theorem coefficient_mass (a b : Shape) :
    absoluteMass (coefficients a b) = 1 + composite a / 2 + composite b / 2 := by
  exact @NJError.coefficient_mass a b

theorem coefficient_energy (a b : Shape) :
    energy (coefficients a b) = variance a b := by
  exact @NJError.coefficient_energy a b

theorem infinity_sharp (a b : Shape) :
    (∀ i, |noiseSign (coefficients a b) i| ≤ 1) ∧
    dot (coefficients a b) (noiseSign (coefficients a b)) =
      1 + composite a / 2 + composite b / 2 := by
  exact @NJError.infinity_sharp a b

theorem variance_bound (a d : Shape) (h : a ≠ .leaf ∨ d ≠ .leaf) :
    variance a d ≤ 3 / 4 := by
  exact @NJError.variance_bound a d h

theorem singleton_variance : variance .leaf .leaf = 1 := by
  exact @NJError.singleton_variance

theorem cherry_leaf_variance : variance cherry .leaf = 3 / 4 := by
  exact @NJError.cherry_leaf_variance

theorem quadratic_bound (cs : List ℝ) (k : ℕ → ℕ → ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (h : CovarianceBound k ρ) : quadratic cs k ≤ budget ρ cs := by
  exact @NJError.quadratic_bound cs k ρ hρ h

theorem quadratic_identity (cs : List ℝ) :
    quadratic cs (fun i j => if i = j then 1 else 0) = energy cs := by
  exact @NJError.quadratic_identity cs

theorem budget_bound (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (a b : Shape) (h : a ≠ .leaf ∨ b ≠ .leaf) :
    budget ρ (coefficients a b) ≤ 3 / 4 + 13 * ρ / 4 := by
  exact @NJError.budget_bound ρ hρ hρ1 a b h

theorem cherry_exact (ρ : ℝ) :
    budget ρ (coefficients cherry cherry) = 3 / 4 + 13 * ρ / 4 := by
  exact @NJError.cherry_exact ρ

theorem correlation_threshold (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (∀ a b : Shape, a ≠ .leaf ∨ b ≠ .leaf →
      budget ρ (coefficients a b) ≤ 1) ↔ ρ ≤ 1 / 13 := by
  exact @NJError.correlation_threshold ρ hρ hρ1

theorem witness_psd (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x : Fin 6 → ℝ) :
    0 ≤ witnessVariance ρ x := by
  exact @NJError.witness_psd ρ hρ hρ1 x

theorem witness_attains (ρ : ℝ) :
    witnessVariance ρ cherryVector = 3 / 4 + 13 * ρ / 4 := by
  exact @NJError.witness_attains ρ

theorem witness_diagonal (ρ : ℝ) (i : Fin 6) : witnessKernel ρ i i = 1 := by
  exact @NJError.witness_diagonal ρ i

theorem witness_offdiagonal (ρ : ℝ) (hρ : 0 ≤ ρ) (i j : Fin 6) (hij : i ≠ j) :
    |witnessKernel ρ i j| = ρ := by
  exact @NJError.witness_offdiagonal ρ hρ i j hij

theorem witness_quadratic (ρ : ℝ) (x : Fin 6 → ℝ) :
    (∑ i : Fin 6, ∑ j : Fin 6, x i * x j * witnessKernel ρ i j) =
      witnessVariance ρ x := by
  exact @NJError.witness_quadratic ρ x

theorem balanced_q (n : ℕ) : q (balanced n) = (1 / 2 : ℝ) ^ n := by
  exact @NJError.balanced_q n

theorem balanced_v (n : ℕ) :
    v (balanced (n + 1)) = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n / 4 := by
  exact @NJError.balanced_v n

theorem balanced_pair_variance (n : ℕ) :
    variance (balanced (n + 1)) (balanced (n + 1)) =
      (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 := by
  exact @NJError.balanced_pair_variance n

theorem comb_q (n : ℕ) : q (comb n) = 1 / 3 + (2 / 3 : ℝ) * (1 / 4 : ℝ) ^ n := by
  exact @NJError.comb_q n

theorem comb_v (n : ℕ) :
    v (comb (n + 1)) = 1 / 12 + (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ n := by
  exact @NJError.comb_v n

theorem comb_persistent (n : ℕ) : 5 / 12 ≤ variance (comb (n + 1)) .leaf := by
  exact @NJError.comb_persistent n

theorem variance_change (a b d : Shape) :
    variance (.node a b) d - variance a d =
      ((q b - 3 * q a) * q d + q a * q b) / 4 - v a := by
  exact @NJError.variance_change a b d

theorem dissipation_iff (a b d : Shape) :
    variance (.node a b) d ≤ variance a d ↔
      (q b - 3 * q a) * q d + q a * q b ≤ 4 * v a := by
  exact @NJError.dissipation_iff a b d

theorem nonmonotone :
    variance (balanced 2) .leaf = 5 / 16 ∧
    variance (.node (balanced 2) .leaf) .leaf = 3 / 8 ∧
    variance (balanced 2) .leaf < variance (.node (balanced 2) .leaf) .leaf := by
  exact @NJError.nonmonotone

end

end NJErrorChallenge
