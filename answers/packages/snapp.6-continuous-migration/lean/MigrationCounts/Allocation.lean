module

public import MigrationCounts.SnappDefs
public import MigrationCounts.ObservationDefs
public import MigrationCounts.Mutation

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

theorem ways_symm (g r : ℕ) : ways g r = ways r g := by
  rw [ways, ways, ← Nat.choose_symm_add, Nat.add_comm]

theorem ways_succ (g r : ℕ) :
    ways (g+1) r * (g+1 : ℝ) = (g+1+r : ℝ) * ways g r := by
  have h := Nat.choose_mul_succ_eq (g+r) r
  rw [show g+r+1-r = g+1 by omega, ← Nat.add_right_comm g 1 r, Nat.mul_comm] at h
  unfold ways
  exact_mod_cast h.symm

theorem ways_flip (g r : ℕ) :
    ways (g+1) r * (g+1 : ℝ) = (r+1 : ℝ) * ways g (r+1) := by
  rw [ways_succ, ways_symm g (r+1), mul_comm ((r:ℝ)+1), ways_succ r g, ways_symm r g]
  ring

theorem pairs_multiplicity (g r : ℕ) (f : Payoff Unit) :
    readout f (pairs g r) = alleleCounts f g r := by
  simp [readout, alleleCounts, multiplicity, ways, pairs]

theorem site_components (R : Rates Unit) (f : Payoff Unit) (g r : ℕ) :
    siteGenerator R f (pairs g r) =
    g * R.reset ((),false) * f (pairs (g-1) (r+1)) +
    r * R.reset ((),true) * f (pairs (g+1) (r-1)) +
    g * ((g-1 : ℕ) : ℝ) * R.coal () / 2 * f (pairs (g-1) r) +
    r * ((r-1 : ℕ) : ℝ) * R.coal () / 2 * f (pairs g (r-1)) -
    ((g+r : ℝ) * (g+r-1 : ℝ) * R.coal () / 2 +
     g * R.reset ((),true) + r * R.reset ((),false)) * f (pairs g r) := by
  have h₁ : lose (pairs g r) ((),false) = pairs (g-1) r := by
    funext ⟨_,b⟩
    cases b <;> simp [lose, pairs]
  have h₂ : lose (pairs g r) ((),true) = pairs g (r-1) := by
    funext ⟨_,b⟩
    cases b <;> simp [lose, pairs]
  have h₃ : flip (pairs g r) ((),false) = pairs (g-1) (r+1) := by
    funext ⟨_,b⟩
    cases b <;> simp [flip, lose, gain, other, pairs]
  have h₄ : flip (pairs g r) ((),true) = pairs (g+1) (r-1) := by
    funext ⟨_,b⟩
    cases b <;> simp [flip, lose, gain, other, pairs]
  have he (a : ℕ) : (a : ℝ) * ((a-1 : ℕ) : ℝ) = a * (a-1 : ℝ) := by
    cases a <;> simp
  simp only [siteGenerator, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool, siteRow]
  change (pairs g r ((),true) : ℝ) * _ + (pairs g r ((),false) : ℝ) * _ = _
  have hp : (default : Unit) = () := rfl
  simp only [hp, h₁, h₂, h₃, h₄, R.diagonal, zero_mul, add_zero]
  have hf : pairs g r ((),false) = g := rfl
  have ht : pairs g r ((),true) = r := rfl
  simp only [other, Bool.not_true, Bool.not_false, hf, ht]
  linear_combination - R.coal () / 2 * f (pairs g r) * (he g + he r)

theorem mutation_coeff (g r : ℕ) (u : ℝ) (b : ℝ) :
    ways g r * (g * u * b) =
      if g = 0 then 0 else (r+1 : ℝ) * u * (ways (g-1) (r+1) * b) := by
  cases g with
  | zero => simp
  | succ g =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    linear_combination u * b * ways_flip g r

theorem merger_coeff (g r : ℕ) (c : ℝ) (b : ℝ) :
    ways g r * (g * ((g-1 : ℕ) : ℝ) * c / 2 * b) =
    (g+r : ℝ) * ((g-1 : ℕ) : ℝ) * c / 2 * (ways (g-1) r * b) := by
  cases g with
  | zero => simp
  | succ g =>
    simp only [Nat.add_sub_cancel]
    push_cast
    linear_combination g * c / 2 * b * ways_succ g r

theorem snapp_branch (R : Rates Unit) (f : Payoff Unit) (g r : ℕ) :
    alleleCounts (siteGenerator R f) g r =
    branch (R.reset ((),false)) (R.reset ((),true)) (R.coal ()) (alleleCounts f) g r := by
  have hr := mutation_coeff r g (R.reset ((),true)) (f (pairs (g+1) (r-1)))
  rw [ways_symm r g, ways_symm (r-1) (g+1)] at hr
  have hc := merger_coeff r g (R.coal ()) (f (pairs g (r-1)))
  rw [ways_symm r g, ways_symm (r-1) g, add_comm (r:ℝ)] at hc
  rw [alleleCounts, site_components, branch]
  simp only [alleleCounts]
  rw [mul_sub, mul_add, mul_add, mul_add, mutation_coeff, hr, merger_coeff, hc]
  ring

theorem count_branch (R : Rates Unit) (f : Payoff Unit) (g r n : ℕ) (hf : Consistent n f)
    (h : g+r ≤ n) :
    readout (generator R f) (pairs g r) =
    branch (R.reset ((),false)) (R.reset ((),true)) (R.coal ()) (alleleCounts f) g r := by
  have hs : size (pairs g r) ≤ n := by
    simpa [size, Fintype.sum_prod_type, Fintype.sum_bool, pairs, add_comm] using h
  rw [readout, ← duality R f hf _ hs]
  exact (pairs_multiplicity g r _).trans (snapp_branch R f g r)

end MigrationCounts
