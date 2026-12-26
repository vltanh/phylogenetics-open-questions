module

public import SplitRecall.Anchor
public import SplitRecall.Profile

open scoped Classical

@[expose] public section

namespace SplitRecallResult

open SplitRecall

open Finset Real


theorem cfn_entropy_remainder (theta : ℝ) (ht : 0 < theta) (ht' : theta < 1)
    (w : Bool → ℝ) (hw : validLaw w) :
    relEntropy (fun y => ∑ x, w x * reversal uniformBit (cfn theta) x y) uniformBit ≤
      theta^2 * (relEntropy w uniformBit - ((1-theta^2)/12) * (relEntropy w uniformBit)^2) := by
  exact binary_sharp ht ht' w hw

theorem cfn_block_information (theta : ℝ) (ht : 0 < theta) (ht' : theta < 1)
    (h : ℕ) :
    (∑ x, uniformBit x *
        relEntropy (blockLaw (cfn theta) h x) (mix uniformBit (blockLaw (cfn theta) h))) *
      (1 + ((1-theta^2)/12) * ∑ i ∈ Finset.range h, (2*theta^2)^i) ≤ (2*theta^2)^h := by
  exact cfn_profile ht ht' h

theorem cfn_recall_lower {O : Type*} [Fintype O] (theta rho : ℝ)
    (ht : 0 < theta) (ht' : theta < 1) (hρ : 0 < rho) (hρ' : rho ≤ 1)
    (r p h length : ℕ) (hr : 0 < r) (hlarge : 8 / rho ≤ (2 : ℝ) ^ r)
    (hm : ((2 * r * 2 ^ h : ℕ) : ℝ) ≤ rho * splitBudget r p h / 2)
    (hk : 32 * (length : ℝ) * r * theta^2 * (2*theta^2)^h ≤
      1 + ((1-theta^2)/12) * ∑ i ∈ Finset.range h, (2*theta^2)^i)
    (E : Estimator Bool r p h length O) :
    ∃ bits : Fin r → Bool, success uniformBit (cfn theta) rho E bits ≤ 1 / 2 := by
  have st := cfn_stationary ht ht'
  obtain ⟨Q,v,k⟩ := stem_information uniformBit (cfn theta) r p h st
  apply bounded_success _ _ st rho hρ hρ' r p h length hr hlarge hm Q v _ k _ E
  let d := 1 + ((1-theta^2)/12) * ∑ i ∈ Finset.range h, (2*theta^2)^i
  have c : 0 < 1-theta^2 := by nlinarith
  have j : 0 < d := by unfold d; positivity
  have z := mul_le_mul_of_nonneg_right (step_info st (block_valid st h)
    (binary_contract ht ht')) j.le
  have a := mul_le_mul_of_nonneg_left (cfn_profile ht ht' h) (sq_nonneg theta)
  rw [mul_assoc] at z
  apply le_of_mul_le_mul_right _ j
  have w := mul_le_mul_of_nonneg_left (z.trans a)
    (by positivity : 0 ≤ 2 * (length : ℝ) * r)
  change _ ≤ d at hk
  linarith only [w,hk]

theorem critical_recall_lower {O : Type*} [Fintype O] (theta rho : ℝ)
    (ht : 0 < theta) (critical : 2*theta^2 = 1) (hρ : 0 < rho) (hρ' : rho ≤ 1)
    (r p h length : ℕ) (hr : 0 < r) (hlarge : 8 / rho ≤ (2 : ℝ) ^ r)
    (hm : ((2 * r * 2 ^ h : ℕ) : ℝ) ≤ rho * splitBudget r p h / 2)
    (hk : 16 * (length : ℝ) * r ≤ 1 + (h : ℝ)/24)
    (E : Estimator Bool r p h length O) :
    ∃ bits : Fin r → Bool, success uniformBit (cfn theta) rho E bits ≤ 1 / 2 := by
  apply cfn_recall_lower theta rho ht (by nlinarith) hρ hρ' r p h length hr hlarge hm _ E
  have e : theta^2 = 1/2 := by linarith
  simp only [critical,one_pow,mul_one,sum_const,card_range,nsmul_eq_mul]
  rw [e]
  linarith

theorem critical_recovery (r p h length : ℕ) (hr : 0 < r) (theta delta : ℝ)
    (ht : 0 < theta) (critical : 2*theta^2 = 1) (hδ : 0 < delta)
    (hk : 4 * r * (1 + (h : ℝ)/2) ≤ delta * length * (theta ^ (r + 2) * (1 - theta)) ^ 2) :
    ∃ E : Estimator Bool r p h length (Fin r → Bool),
      (∀ bits, E.report bits = fullSplits bits) ∧
      ∀ bits, 1 - delta ≤ success uniformBit (cfn theta) 1 E bits := by
  apply anchored_recovery_exact r p h length hr theta delta ht (by nlinarith) hδ
  have e : theta^2 = 1/2 := by linarith
  simp only [critical,one_pow,mul_one,sum_const,card_range,nsmul_eq_mul]
  rw [e]
  linarith

end SplitRecallResult
