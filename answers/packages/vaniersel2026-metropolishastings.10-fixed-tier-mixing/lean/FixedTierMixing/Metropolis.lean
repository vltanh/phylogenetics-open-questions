module

public import FixedTierMixing.ChainDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : Kernel V} {μ : V → ℝ}

lemma accepted (pos : ∀ x, 0 < μ x) {x y : V} (h : x ≠ y) :
    μ x * metropolis Q μ x y = flow Q μ x y := by
  rw [metropolis,ite_eq_right h,mul_div_cancel₀ _ (pos x).ne']

lemma residual (x : V) :
    (∑ y, metropolis Q μ x y) = 1 := by
  rw [← add_sum_erase _ _ (mem_univ x)]
  have e : (∑ y ∈ univ.erase x, metropolis Q μ x y) =
      ∑ y ∈ univ.erase x, flow Q μ x y / μ x := by
    refine sum_congr rfl fun y hy => ?_
    rw [metropolis,ite_eq_right (mem_erase.mp hy).1.symm]
  rw [e,metropolis,ite_eq_left rfl,sub_add_cancel]

lemma holding (hq : Markov Q) (pos : ∀ x, 0 < μ x) (x : V) :
    Q x x ≤ metropolis Q μ x x := by
  rw [metropolis,ite_eq_left rfl,le_sub_iff_add_le]
  conv_rhs => rw [← hq.rows x,← add_sum_erase _ _ (mem_univ x)]
  apply add_le_add le_rfl
  refine sum_le_sum fun y _ => ?_
  rw [div_le_iff₀ (pos x),mul_comm]
  exact min_le_left _ _

/-- `lem:mh` -/
theorem metropolis_law {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Kernel V) (hq : Markov Q) (μ : V → ℝ) (pos : ∀ x, 0 < μ x) :
    Reversible (metropolis Q μ) μ ∧ (∀ x, Q x x ≤ metropolis Q μ x x) ∧
      ∀ x y, x ≠ y → μ x * metropolis Q μ x y = flow Q μ x y := by
  refine ⟨⟨⟨?_,residual⟩,pos,?_⟩,holding hq pos,fun _ _ h => accepted pos h⟩
  · intro x y
    by_cases h : x = y
    · subst y
      exact (hq.pos _ _).trans (holding hq pos _)
    rw [metropolis,ite_eq_right h]
    exact div_nonneg (le_min (mul_nonneg (pos _).le (hq.pos _ _))
      (mul_nonneg (pos _).le (hq.pos _ _))) (pos x).le
  intro x y
  by_cases h : x = y
  · subst y
    rfl
  rw [accepted pos h,accepted pos (Ne.symm h),flow,flow,min_comm]

/-- `lem:mh` -/
theorem flow_floor {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Kernel V) (μ : V → ℝ) (pos : ∀ x, 0 < μ x) (lo δ : ℝ)
    (low : ∀ x, lo ≤ μ x) (hd : 0 ≤ δ)
    (x y : V) (ne : x ≠ y) (a : δ ≤ Q x y) (b : δ ≤ Q y x) :
    lo * δ ≤ μ x * metropolis Q μ x y := by
  rw [accepted pos ne]
  exact le_min (mul_le_mul (low x) a hd (pos x).le)
    (mul_le_mul (low y) b hd (pos y).le)

end FixedTierMixing.Proof
