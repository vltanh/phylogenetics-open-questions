module

public import SplitRecall.Binary

open scoped Classical

@[expose] public section

namespace SplitRecallResult

open SplitRecall

open Finset Real

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
variable {p q : A → ℝ} {K L : I → A → ℝ} {u v : I → ℝ} {pi : A → ℝ} {P : A → A → ℝ}

theorem cfn_entropy_contraction (theta : ℝ) (ht : 0 < theta) (ht' : theta < 1) :
    stationary uniformBit (cfn theta) ∧
    contractsEntropy uniformBit (cfn theta) (theta ^ 2) := by
  exact ⟨cfn_stationary ht ht',binary_contract ht ht'⟩

theorem equal_input_contraction {A : Type*} [Fintype A] [DecidableEq A] (pi : A → ℝ)
    (hpi : validLaw pi) (hpos : ∀ a, 0 < pi a) (theta : ℝ)
    (ht : 0 ≤ theta) (ht' : theta ≤ 1) :
    stationary pi (equalInput pi theta) ∧
    contractsEntropy pi (equalInput pi theta) theta := by
  have hq : 0 ≤ 1-theta := sub_nonneg.mpr ht'
  have row (x : A) : validLaw (equalInput pi theta x) := by
    refine ⟨fun y => add_nonneg ?_ (mul_nonneg hq (hpi.1 y)),?_⟩
    · split <;> simp [ht]
    simp [equalInput,sum_add_distrib,← mul_sum,hpi.2]
  have stationary' : stationary pi (equalInput pi theta) := by
    refine ⟨row,hpi,hpos,?_⟩
    intro y
    simp [equalInput,mul_add,sum_add_distrib,← sum_mul,hpi.2]
    ring
  refine ⟨stationary',?_⟩
  intro w hw
  have rev (x y : A) : reversal pi (equalInput pi theta) x y = equalInput pi theta x y := by
    have k := hpos x
    by_cases eq : x = y
    · subst y; rw [reversal,mul_div_cancel_left₀ _ k.ne']
    simp [reversal,equalInput,eq,Ne.symm eq]
    field_simp
  have formula (y : A) : (∑ x, w x * reversal pi (equalInput pi theta) x y) =
      theta * w y + (1-theta) * pi y := by
    simp [rev,equalInput,mul_add,sum_add_distrib,← sum_mul,hw.2,mul_comm]
  simp_rw [formula]
  unfold relEntropy
  rw [mul_sum]
  refine sum_le_sum ?_
  intro y _
  have e := convexOn_mul_log.2 (show w y ∈ Set.Ici 0 from hw.1 _)
    (show pi y ∈ Set.Ici 0 from hpi.1 _) ht hq (by ring)
  simp only [smul_eq_mul] at e
  have ident (a : ℝ) : a * log (a / pi y) = a*log a - a*log (pi y) := by
    by_cases eq : a=0
    · simp [eq]
    rw [log_div eq (hpos y).ne',mul_sub]
  dsimp only
  rw [ident,ident]
  linarith

end SplitRecallResult
