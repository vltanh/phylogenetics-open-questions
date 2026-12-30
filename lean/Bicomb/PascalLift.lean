module

public import Bicomb.BranchClassification

@[expose] public noncomputable section

namespace Bicomb.Lift
open GroupElimination (fac fac_pos fac_succ)

def beta (i j : ℕ) : ℝ := fac i * fac j / fac (i+j+1)

theorem beta_pos (i j : ℕ) : 0 < beta i j :=
  div_pos (mul_pos (fac_pos i) (fac_pos j)) (fac_pos _)

theorem beta_flip (i j : ℕ) : beta i j = beta j i := by
  rw [beta, beta, Nat.add_comm i j, mul_comm]

theorem beta_pascal (i j : ℕ) :
    beta i j = beta (i+1) j + beta i (j+1) := by
  have h := fac_pos (i+j+1)
  rw [beta,beta,beta, show i+1+j = i+j+1 by omega, ← Nat.add_assoc i j 1,
    fac_succ (i+j+1),fac_succ i,fac_succ j]
  push_cast
  field_simp
  ring

theorem beta_bound (i j : ℕ) : beta i j ≤ 1 := by
  induction i with
  | zero =>
    rw [beta, Nat.zero_add, GroupElimination.fac_zero, one_mul, fac_succ,
      div_le_iff₀ (by have := fac_pos j; positivity)]
    nlinarith [fac_pos j, Nat.cast_nonneg (α := ℝ) j]
  | succ i ih => linarith [beta_pascal i j,beta_pos i (j+1)]

theorem beta_split {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    beta i j ≤ GroupElimination.split GroupElimination.yule i j := by
  have h : (1:ℝ) < (i:ℝ)+j := by exact_mod_cast (show 1 < i+j by omega)
  rw [beta,GroupElimination.yule_split hi hj,fac_succ]
  have := fac_pos (i+j)
  push_cast
  field_simp
  nlinarith [mul_pos (fac_pos i) (fac_pos j)]

/-- A signed allocation array bounded in absolute value by a constant
times the probabilities obtained from a uniform splitting parameter. -/
structure Allocation (w : ℕ → ℕ → ℝ) : Prop where
  down : ∀ i j, w i j = w (i+1) j + w i (j+1)
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ i j, |w i j| ≤ M * beta i j

variable {w v : ℕ → ℕ → ℝ}

theorem Allocation.linear (hw : Allocation w) (hv : Allocation v) (a b : ℝ) :
    Allocation (fun i j => a*w i j + b*v i j) := by
  obtain ⟨M,hM,h⟩ := hw.bound
  obtain ⟨N,hN,g⟩ := hv.bound
  constructor
  · intro i j
    rw [hw.down i j,hv.down i j]
    ring
  refine ⟨|a| * M + |b| * N,by positivity,fun i j => ?_⟩
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,add_mul,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (g _ _) (abs_nonneg _))

theorem beta_shift (a : ℕ) : Allocation (fun i j => beta (i+a) j) := by
  constructor
  · intro i j
    rw [show i+1+a = i+a+1 by omega]
    exact beta_pascal _ _
  refine ⟨1,zero_le_one,fun i j => ?_⟩
  rw [abs_of_pos (beta_pos _ _), one_mul]
  induction a with
  | zero => exact le_rfl
  | succ a ih =>
    rw [← Nat.add_assoc]
    linarith [beta_pascal (i+a) j,beta_pos (i+a) (j+1)]

private theorem interpolate (m : ℕ) (S : Finset ℕ) (a : ℕ) :
    ∃ w : ℕ → ℕ → ℝ, Allocation w ∧ ∀ i j, i+j=m →
      w i j = beta (i+a) j * ∏ r ∈ S, ((i:ℝ)-r) := by
  induction S using Finset.induction_on generalizing a with
  | empty => exact ⟨_,beta_shift a,by simp⟩
  | @insert r S hr ih =>
    obtain ⟨w,hw,h⟩ := ih (a+1)
    obtain ⟨v,hv,g⟩ := ih a
    refine ⟨_,hw.linear hv ((m:ℝ)+a+2) (-((a:ℝ)+1+r)),fun i j hij => ?_⟩
    rw [h i j hij,g i j hij,Finset.prod_insert hr,← Nat.add_assoc i a 1]
    subst m
    have e : ((↑(i+j : ℕ):ℝ)+a+2) * beta (i+a+1) j = ((i:ℝ)+a+1)*beta (i+a) j := by
      rw [beta,beta,show i+a+1+j = i+a+j+1 by omega,fac_succ (i+a+j+1),fac_succ (i+a)]
      have := fac_pos (i+a+j+1)
      push_cast
      field_simp
      ring
    linear_combination (∏ r ∈ S, ((i:ℝ)-r))*e

/-- A prescribed ordered split can be isolated at any fixed total size. -/
theorem selector (a b : ℕ) :
    ∃ w : ℕ → ℕ → ℝ, Allocation w ∧ ∀ i j, i+j=a+b →
      w i j = if i=a then 1 else 0 := by
  let S := (Finset.range (a+b+1)).erase a
  obtain ⟨w,hw,h⟩ := interpolate (a+b) S 0
  have ha : w a b ≠ 0 := by
    rw [h a b rfl]
    refine mul_ne_zero (beta_pos _ _).ne' (Finset.prod_ne_zero_iff.mpr ?_)
    intro r hr
    have he := (Finset.mem_erase.mp hr).1
    exact sub_ne_zero.mpr (by exact_mod_cast he.symm)
  refine ⟨_,hw.linear hw (w a b)⁻¹ 0,fun i j hij => ?_⟩
  rw [zero_mul,add_zero]
  split
  · rename_i e
    rw [e,show j=b by omega,inv_mul_cancel₀ ha]
  · rename_i ne
    have hi : i ∈ S := Finset.mem_erase.mpr ⟨ne,Finset.mem_range.mpr (by omega)⟩
    rw [h i j hij,Finset.prod_eq_zero hi (sub_self _),mul_zero,mul_zero]

end Bicomb.Lift
