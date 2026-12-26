module
public import FragmentLaw.Cuts
@[expose] public noncomputable section
namespace FragmentLaw
open Finset Real Filter Topology
open scoped Classical Matrix

variable {I : Type} [DecidableEq I] [Fintype I] (q : I → ℝ) (s : ℝ)

omit [Fintype I] in
theorem single (i : I) (D : Finset I) (outside : i ∉ D) (j : I) :
    (∑ x, localWeight q s i D j x) =
      (if j = i then q i*s else 1)*(if j ∈ D then 1-q j else 1) := by
  by_cases e : j = i
  · subst j
    simp [localWeight,coin,outside]
  by_cases d : j ∈ D <;> simp [localWeight,Fintype.sum_prod_type,coin,e,d] <;> ring

theorem flag (i : I) (D : Finset I) (f : I → Bool × Bool) :
    (if long i D f then bits q s f else 0) = ∏ j, localWeight q s i D j (f j) := by
  split
  next a =>
    apply prod_congr rfl
    intro j _
    have h : j = i → f j = (true,true) := fun e => e.symm ▸ a.1
    unfold localWeight
    rw [ite_eq_left ⟨h,a.2 j⟩]
  next a =>
    symm
    unfold long at a
    by_cases e : f i = (true,true)
    · obtain ⟨j,d,h⟩ := not_forall₂.mp (fun b => a ⟨e,b⟩)
      apply prod_eq_zero (mem_univ j)
      simp [localWeight,h,d]
    apply prod_eq_zero (mem_univ i)
    simp [localWeight,e]

theorem exactCost (i : I) (D : Finset I) (outside : i ∉ D)
    (a : ℝ) (same : ∀ j ∈ D, q j = a) :
    (∑ f, if long i D f then bits q s f else 0) =
      q i*s*(1-a)^D.card := by
  simp only [flag]
  rw [← Fintype.prod_sum (localWeight q s i D)]
  simp only [single q s i D outside,prod_mul_distrib]
  rw [Fintype.prod_ite_mem D (fun j => 1-q j)]
  have h : (∏ j ∈ D, (1-q j)) = ∏ _j ∈ D, (1-a) :=
    prod_congr rfl fun j hj => by rw [same j hj]
  rw [h,prod_const]
  simp

end FragmentLaw
