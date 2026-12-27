module
public import ParsimonyTies.Corners
@[expose] public noncomputable section
namespace ParsimonyTies
open scoped Classical
open Finset

variable {n r k : ℕ}

variable {I : Type} [Fintype I] {C : Finset (Graph n)} {D Z : Rule n r k}

theorem block_zero (tag : DataSet n r k → I) (depth : I → ℕ)
    (tri : triangular tag depth C) (chosen : ∀ x T, 0 < D x T → minimumScore C x T)
    (z : direction C D Z) (hD : stochastic C D)
    (safe : ∀ T ∈ C, ∀ p, legal r T p → 0 ≤ correct Z T p) (i : I) :
    ∀ T ∈ C, blockSum tag Z i T = 0 := by
  induction i using WellFounded.induction (measure depth).wf with
  | h i ih =>
    have nz (T) (ht : T ∈ C) : 0 ≤ blockSum tag Z i T := by
      by_cases some : ∃ x, tag x = i ∧ 0 < D x T
      · obtain ⟨x,rfl,used⟩ := some
        obtain ⟨S,hx,lt,b,hb,law⟩ := tri x T (chosen _ _ used)
        have pos := block_gain tag Z T S b hb law (safe T ht)
        rwa [sum_eq_single (tag x) (fun j hj ne => ih j (lt j hj ne) T ht)
          (fun bad => (bad hx).elim)] at pos
      apply sum_nonneg
      intro x hx
      apply z.2.2
      exact le_antisymm (le_of_not_gt fun p => some ⟨x,(mem_filter.mp hx).2,p⟩) (hD.1 x T)
    apply (sum_eq_zero_iff_of_nonneg nz).mp
    unfold blockSum
    rw [sum_comm]
    exact sum_eq_zero fun x _ => z.2.1 x

theorem boundary_admissible (C : Finset (Graph n)) (D : Rule n r k)
    (hD : stochastic C D) (chosen : ∀ x T, 0 < D x T → minimumScore C x T)
    (tag : DataSet n r k → I) (depth : I → ℕ)
    (flat : constantOn tag C) (tri : triangular tag depth C) : admissible C D := by
  by_contra fail
  obtain ⟨Z,z,safe,T,ht,p,hp,win⟩ := (criterion C D hD).mp fail
  have zero : correct Z T p = 0 := by
    unfold correct
    rw [← sum_fiberwise univ tag]
    refine sum_eq_zero fun i _ => ?_
    by_cases used : ∃ x, tag x = i
    · obtain ⟨x,hx⟩ := used
      apply Eq.trans (b := likelihood T p x * blockSum tag Z i T)
      · rw [blockSum,mul_sum]
        refine sum_congr rfl fun y hy => ?_
        exact congrArg (· * Z y T) (flat T ht p hp y x ((mem_filter.mp hy).2.trans hx.symm))
      rw [block_zero tag depth tri chosen z hD safe i T ht,mul_zero]
    exact sum_eq_zero fun y hy => (used ⟨y,(mem_filter.mp hy).2⟩).elim
  exact win.ne' zero

end ParsimonyTies
