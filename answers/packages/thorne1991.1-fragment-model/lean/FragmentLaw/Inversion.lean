module
public import FragmentLaw.Symmetry
@[expose] public noncomputable section
namespace FragmentLaw
open Finset Real Filter Topology
open scoped Classical Matrix

variable {S : Type} [Fintype S]

theorem parityBounds (x : ℝ) (h : 0 ≤ x) : 0 ≤ parity x ∧ parity x < 1/2 := by
  unfold parity
  constructor
  · linarith [exp_le_one_iff.mpr (show -2*x ≤ 0 by linarith)]
  linarith [exp_pos (-2*x)]

theorem odd (x y : ℝ) :
    parity (x+y) = parity x * (1-parity y) + (1-parity x)*parity y := by
  unfold parity
  rw [mul_add,exp_add]
  ring

omit [Fintype S] in
theorem reflect (R : S → S) (invol : Function.Involutive R)
    (π : S → ℝ) (preserve : ∀ x, π (R x) = π x)
    (K : Matrix S S ℝ) (bal : balanced π K) (symm : invariant R K)
    (p : ℝ) : balanced π (flip R p K) ∧ invariant R (flip R p K) := by
  constructor
  · intro x y
    have u := bal x (R y)
    have v := symm y (R x)
    rw [invol] at v
    rw [preserve,v] at u
    simp only [flip,Matrix.of_apply]
    linear_combination (1-p)*bal x y + p*u
  intro x y
  simp only [flip,Matrix.of_apply,symm x y,symm x (R y)]

theorem stochastic (R : S → S) (invol : Function.Involutive R)
    (K : Matrix S S ℝ) (rows : ∀ i, (∑ j, K i j) = 1)
    (p : ℝ) (i : S) : (∑ j, flip R p K i j) = 1 := by
  have h : (∑ j, K i (R j)) = ∑ j, K i j :=
    Equiv.sum_comp (Equiv.ofBijective R invol.bijective) (K i)
  simp only [flip,Matrix.of_apply,sum_add_distrib,← mul_sum,h,rows]
  ring

theorem semigroup (R : S → S) (invol : Function.Involutive R)
    (K L : Matrix S S ℝ) (symm : invariant R L) (x y : ℝ) :
    flip R (parity x) K * flip R (parity y) L = flip R (parity (x+y)) (K*L) := by
  ext i j
  let p := parity x
  let q := parity y
  let f := fun k => p*K i (R k)*flip R q L k j
  have h : (∑ k, f k) = ∑ k, f (R k) :=
    (Equiv.sum_comp (Equiv.ofBijective R invol.bijective) f).symm
  have step : (flip R p K * flip R q L) i j =
      ∑ k, ((1-p)*K i k*flip R q L k j + f (R k)) := by
    rw [sum_add_distrib,← h,← sum_add_distrib,Matrix.mul_apply]
    exact sum_congr rfl fun k _ => add_mul _ _ _
  rw [step]
  simp only [flip,Matrix.of_apply,Matrix.mul_apply,odd, mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have v := symm k (R j)
  rw [invol] at v
  simp only [f,flip,Matrix.of_apply,invol k,symm k j,v,p,q]
  ring

end FragmentLaw
