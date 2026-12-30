module

public import SweepTracts.SmallDefs
public import SweepTracts.Killed

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

/-- `prop:small` Generator of the lumped population of size two. -/
theorem small_lap (k : Fin 4) (r : Fin 3) (j : Bool) (f : SmallState → ℝ) :
    lap smallRate f (k,r,j) =
      k.val * (f (k,r,j) - f (k-1,r,j)) +
      (3-k.val:ℝ) * (f (k,r,j) - f (k+1,r,j)) +
      1/2 * (f (k,r,j) - f (k,0,j)) + (f (k,r,j) - f (k,1,j)) +
      1/2 * (f (k,r,j) - f (k,2,j)) +
      (if j then 2/3 else 1/3) * (f (k,r,j) - f (k,r,!j)) := by
  simp only [lap,smallRate,rateTo,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,one_mul]

private theorem rate_nonneg (s t : SmallState) (a : ℝ) (ha : 0 ≤ a) : 0 ≤ rateTo s t a := by
  unfold rateTo
  split <;> first | exact ha | exact le_rfl

theorem small_nonneg (x y : SmallState) : 0 ≤ smallRate x y := by
  unfold smallRate
  have h : (x.1.val:ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ x.1.isLt
  repeat' apply add_nonneg
  all_goals apply rate_nonneg
  all_goals positivity

theorem small_escape : escape smallRate smallGood := by
  rintro ⟨k,r,j⟩
  let R (x y : SmallState) := 0 < smallRate x y
  have hdown (i : Fin 4) (hi : 0 < i.val) : R (i,r,j) (i-1,r,j) := by
    have h : (i.val:ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    simp only [R,smallRate]
    repeat' apply add_pos_of_pos_of_nonneg _ (rate_nonneg _ _ _ _)
    all_goals first | linarith | (split <;> norm_num) | simp [rateTo,hi]
  have hzero : Relation.ReflTransGen R (k,r,j) (0,r,j) := by
    have h₁ : Relation.ReflTransGen R (1,r,j) (0,r,j) := .single (hdown 1 (by decide))
    have h₂ : Relation.ReflTransGen R (2,r,j) (0,r,j) := .head (hdown 2 (by decide)) h₁
    have h₃ : Relation.ReflTransGen R (3,r,j) (0,r,j) := .head (hdown 3 (by decide)) h₂
    fin_cases k
    · exact .refl
    · exact h₁
    · exact h₂
    · exact h₃
  refine ⟨(0,1,j),by simp [smallGood],hzero.tail ?_⟩
  fin_cases r <;> cases j <;> norm_num [R,smallRate,rateTo]

/-- `thm:reversal` Exact rational solution of the killed system. -/
theorem small_solution : killed smallRate smallGood 0 (score smallGood) smallReach := by
  rintro ⟨k,r,j⟩
  rw [small_lap]
  fin_cases k <;> fin_cases r <;> cases j <;>
    norm_num [smallGood,score,smallReach,smallNumerator]

/-- `thm:reversal` Conditional mean reaches and strict ordering. -/
theorem width_reversal (u : SmallState → ℝ) (hu : killed smallRate smallGood 0 (score smallGood) u) :
    mean slowLaw u = 119337371/36744504 ∧
    mean smallNeutral u = 122399413/33682462 ∧
    mean fastLaw u = 140771665/36744504 ∧
    mean slowLaw u < mean smallNeutral u ∧ mean smallNeutral u < mean fastLaw u := by
  have he := (killed_unique smallRate smallGood 0 small_nonneg le_rfl small_escape
    (score smallGood)).unique hu small_solution
  rw [he]
  norm_num [mean,SmallState,Fintype.sum_prod_type,Fin.sum_univ_succ,slowLaw,fastLaw,
    smallNeutral,conditioned,smallLaw,rootWeight,score,smallGood,smallReach,smallNumerator]

end SweepTracts
