module

public import LinkedConcordance.Resolvent

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {V : Type*} [Fintype V] [DecidableEq V] {p : Matrix V V ℝ}

/-- `thm:absorption` The unpaid tail is the surviving continuation value. -/
theorem root_remainder (hp : substochastic p) (ht : Transient p)
    (g : V → ℝ) (i : V) (b : ℕ) :
    solve p g i - ∑ j ∈ Finset.range b, (p ^ j).mulVec g i =
      (p ^ b).mulVec (solve p g) i := by
  have e : solve p g = g + p.mulVec (solve p g) :=
    funext (solve_spec hp ht g)
  induction b with
  | zero => simp
  | succ b ih =>
    have h := congrArg (fun w => (p ^ b).mulVec w i) e
    change (p ^ b).mulVec (solve p g) i = (p ^ b).mulVec (g + p.mulVec (solve p g)) i at h
    rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec] at h
    rw [Finset.sum_range_succ, ← sub_sub, ih, h, add_sub_cancel_left, pow_succ]

/-- `thm:absorption` Nonnegative payoffs sum over the possible absorption steps. -/
theorem absorption_series (hp : substochastic p) (ht : Transient p)
    (g : V → ℝ) (hg : ∀ i, 0 ≤ g i) (i : V) :
    HasSum (fun j : ℕ => (p ^ j).mulVec g i) (solve p g i) := by
  let x := fun u => ∑' j : ℕ, (p ^ j).mulVec g u
  have hx (u : V) : HasSum (fun j : ℕ => (p ^ j).mulVec g u) (x u) := by
    refine Summable.hasSum (summable_of_sum_range_le (c := solve p g u)
      (fun j => Finset.sum_nonneg fun v _ =>
        mul_nonneg ((substochastic_pow hp j).1 u v) (hg v)) (fun b => sub_nonneg.mp ?_))
    rw [root_remainder hp ht]
    exact Finset.sum_nonneg fun v _ =>
      mul_nonneg ((substochastic_pow hp b).1 u v) (solve_nonneg hp ht g hg v)
  have h : solve p g = x := by
    apply solve_eq hp ht
    intro u
    have hs := hasSum_sum (s := Finset.univ)
      (f := fun v j => p u v * (p ^ j).mulVec g v) fun v _ => (hx v).mul_left (p u v)
    have hs' : HasSum (fun j : ℕ => (p ^ (j + 1)).mulVec g u) (∑ v, p u v * x v) :=
      hs.congr_fun (fun j => by rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl)
    have e := ((hasSum_nat_add_iff' 1).mpr (hx u)).unique hs'
    simpa [add_comm] using sub_eq_iff_eq_add.mp e
  rw [h]
  exact hx i

end LinkedConcordance
