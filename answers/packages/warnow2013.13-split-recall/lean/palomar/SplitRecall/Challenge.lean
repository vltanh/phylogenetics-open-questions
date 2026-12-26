module

public import SplitRecall.Defs

open scoped Classical

@[expose] public section

namespace SplitRecallChallenge

open scoped BigOperators
open SplitRecall

/-- Lemma 1, label swaps give disjoint central split sets. -/
theorem central_split_family (r p h : ℕ) (hr : 0 < r) :
    (∀ bits : Fin r → Bool,
      centralSplits (p := p) (h := h) bits ⊆ fullSplits (p := p) (h := h) bits ∧
      (centralSplits (p := p) (h := h) bits).card = p + 1 ∧
      (fullSplits (p := p) (h := h) bits).card = splitBudget r p h) ∧
    (∀ x y : Fin r → Bool, x ≠ y →
      Disjoint (centralSplits (p := p) (h := h) x) (centralSplits (p := p) (h := h) y)) := by
  sorry

/-- Lemma 1, any output has high recall on few assignments. -/
theorem report_packing (r p h : ℕ) (hr : 0 < r) (rho : ℝ)
    (hρ : 0 < rho) (hρ' : rho ≤ 1)
    (hm : ((2 * r * 2 ^ h : ℕ) : ℝ) ≤ rho * splitBudget r p h / 2)
    (report : Finset (Finset (Leaf r p h))) (hreport : report.card ≤ splitBudget r p h) :
    ((Finset.univ.filter fun bits : Fin r → Bool =>
        rho * splitBudget r p h ≤ (report ∩ fullSplits bits).card).card : ℝ) ≤
      2 / rho := by
  classical
  sorry

/-- Lemma 2, the reversed binary symmetric channel contracts entropy by theta squared. -/
theorem cfn_entropy_contraction (theta : ℝ) (ht : 0 < theta) (ht' : theta < 1) :
    stationary uniformBit (cfn theta) ∧
    contractsEntropy uniformBit (cfn theta) (theta ^ 2) := by
  sorry

/-- Lemma 3, the common leaf law obtained by making the marker blocks independent. -/
theorem common_leaf_law {A : Type*} [Fintype A] (pi : A → ℝ) (P : A → A → ℝ)
    (eta : ℝ) (hP : stationary pi P) (hη : 0 ≤ eta)
    (hcontract : contractsEntropy pi P eta) (r p h : ℕ) (hr : 0 < r) :
    ∃ Q : (Leaf r p h → A) → ℝ, validLaw Q ∧
      ∀ bits : Fin r → Bool, supportedBy (leafLaw pi P bits) Q ∧
        relEntropy (leafLaw pi P bits) Q ≤ 2 * r * entropy pi * (2 * eta) ^ h := by
  sorry

/-- Theorem 4, finite admissible parameters for making polynomially close hard families. -/
theorem hard_family_parameters (rho : ℝ) (hρ : 0 < rho) (hρ' : rho ≤ 1) :
    ∃ r : ℕ, 0 < r ∧ 8 / rho ≤ (2 : ℝ) ^ r ∧
      ∀ n : ℕ, 16 * r / rho ≤ (n : ℝ) →
        ∃ p h : ℕ, n = p + 4 + 2 * r * 2 ^ h ∧
          ((2 * r * 2 ^ h : ℕ) : ℝ) ≤ rho * splitBudget r p h / 2 ∧
          rho * n / (32 * r) ≤ (2 : ℝ) ^ h := by
  sorry

/-- Theorem 4, the finite-sample lower bound on the actual homogeneous leaf laws. -/
theorem polynomial_recall_lower {A O : Type*} [Fintype A] [Fintype O]
    (pi : A → ℝ) (P : A → A → ℝ) (eta rho : ℝ) (hP : stationary pi P)
    (hη : 0 < 2 * eta) (hη' : 2 * eta < 1) (hπ : 0 < entropy pi)
    (hcontract : contractsEntropy pi P eta) (hρ : 0 < rho) (hρ' : rho ≤ 1)
    (r p h length : ℕ) (hr : 0 < r) (hlarge : 8 / rho ≤ (2 : ℝ) ^ r)
    (hm : ((2 * r * 2 ^ h : ℕ) : ℝ) ≤ rho * splitBudget r p h / 2)
    (hk : (length : ℝ) * r * entropy pi * (2 * eta) ^ h ≤ 1 / 16)
    (E : Estimator A r p h length O) :
    ∃ bits : Fin r → Bool, success pi P rho E bits ≤ 1 / 2 := by
  sorry

/-- The equal-input consequence following Theorem 4. -/
theorem equal_input_contraction {A : Type*} [Fintype A] [DecidableEq A] (pi : A → ℝ)
    (hpi : validLaw pi) (hpos : ∀ a, 0 < pi a) (theta : ℝ)
    (ht : 0 ≤ theta) (ht' : theta ≤ 1) :
    stationary pi (equalInput pi theta) ∧
    contractsEntropy pi (equalInput pi theta) theta := by
  sorry

/-- Proposition 5, the two moment estimates for the anchor--block statistic. -/
theorem marker_score_bounds (r p h : ℕ) (theta : ℝ)
    (ht : 0 < theta) (ht' : 2 * theta ^ 2 < 1) (j : Fin r) (bits : Fin r → Bool) :
    (∑ y : Leaf r p h → Bool, leafLaw uniformBit (cfn theta) bits y * markerScore j y) =
      (2 * theta) ^ h * theta ^ (j.val + 3 + if bits j then r + p else 0) ∧
    (∑ y : Leaf r p h → Bool, leafLaw uniformBit (cfn theta) bits y * markerScore j y ^ 2) ≤
      (2 : ℝ) ^ h * (1 + theta ^ 2 / (1 - 2 * theta ^ 2)) := by
  sorry

/-- Proposition 5, a matching exponent on the disclosed family. -/
theorem anchored_recovery (r p h length : ℕ) (hr : 0 < r) (theta delta : ℝ)
    (ht : 0 < theta) (ht' : 2 * theta ^ 2 < 1) (hδ : 0 < delta) (hδ' : delta < 1)
    (hk : 4 * r * (1 + theta ^ 2 / (1 - 2 * theta ^ 2)) ≤
      delta * length * (theta ^ (r + 2) * (1 - theta)) ^ 2 * (2 * theta ^ 2) ^ h) :
    ∃ E : Estimator Bool r p h length (Fin r → Bool),
      (∀ bits, E.report bits = fullSplits bits) ∧
      ∀ bits, 1 - delta ≤ success uniformBit (cfn theta) 1 E bits := by
  sorry

/-- Proposition 6, the binary split ball that controls the finite-alphabet lower bound. -/
theorem split_ball_count (n b : ℕ) (hn : 4 ≤ n) (hb : b ≤ n - 3)
    (anchor : Fin n) (report : Finset (Finset (Fin n))) (hreport : report.card ≤ n - 3) :
    (Finset.univ.filter fun splits : Finset (Finset (Fin n)) =>
      binarySplitEncoding n anchor splits ∧ b ≤ (splits ∩ report).card).card ≤
        2 ^ (n - 3) * oddProduct (n - 3 - b) := by
  classical
  sorry

end SplitRecallChallenge
