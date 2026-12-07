module

public import SuccessorPartitions.Recurrence

@[expose] public section

namespace SuccessorPartitions

open scoped BigOperators

private def pendantMask : Finset (Fin 5) := Finset.univ.erase 4

private theorem quartet_coefficient (shape : Fin 3) (mask : Finset (Fin 5)) :
    (if quartetAllowed shape mask 0 then (1 : ℤ) else 0) -
      (if quartetAllowed shape mask 1 then 1 else 0) -
      (if quartetAllowed shape mask 2 then 1 else 0) +
      (if quartetAllowed shape mask 3 then 1 else 0) =
      if shape = 0 ∧ mask = pendantMask then 1 else 0 := by
  have h : ∀ (s : Fin 3) (m : Finset (Fin 5)),
      (if quartetAllowed s m 0 then (1 : ℤ) else 0) -
        (if quartetAllowed s m 1 then 1 else 0) -
        (if quartetAllowed s m 2 then 1 else 0) +
        (if quartetAllowed s m 3 then 1 else 0) =
        if s = 0 ∧ m = pendantMask then 1 else 0 := by
    decide +kernel
  exact h shape mask

/-- The four normalized quartet configurations cancel on every forest except
    the matching two-component forest with every pendant edge retained. -/
theorem quartet_contrast (K : ℕ) (shape : Fin 3) (u : Fin 5 → ℝ) :
    quartetConfiguration K shape u 0 - quartetConfiguration K shape u 1 -
      quartetConfiguration K shape u 2 + quartetConfiguration K shape u 3 =
    if shape = 0 then quartetExpression K (u 0) (u 1) (u 2) (u 3) (u 4) else 0 := by
  classical
  let mass (mask : Finset (Fin 5)) := (K : ℝ) ^ (-(componentCount shape mask : ℤ)) * maskWeight mask u
  have hCast (mask : Finset (Fin 5)) :
      (if quartetAllowed shape mask 0 then (1 : ℝ) else 0) -
        (if quartetAllowed shape mask 1 then 1 else 0) -
        (if quartetAllowed shape mask 2 then 1 else 0) +
        (if quartetAllowed shape mask 3 then 1 else 0) =
        if shape = 0 ∧ mask = pendantMask then 1 else 0 := by
    exact_mod_cast quartet_coefficient shape mask
  have hSum : quartetConfiguration K shape u 0 - quartetConfiguration K shape u 1 -
      quartetConfiguration K shape u 2 + quartetConfiguration K shape u 3 =
      ∑ mask : Finset (Fin 5), if shape = 0 ∧ mask = pendantMask then mass mask else 0 := by
    unfold quartetConfiguration
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro mask _
    change (if quartetAllowed shape mask 0 then (1 : ℝ) else 0) * mass mask -
        (if quartetAllowed shape mask 1 then 1 else 0) * mass mask -
        (if quartetAllowed shape mask 2 then 1 else 0) * mass mask +
        (if quartetAllowed shape mask 3 then 1 else 0) * mass mask =
        if shape = 0 ∧ mask = pendantMask then mass mask else 0
    rw [← sub_mul,← sub_mul,← add_mul,hCast]
    split <;> simp
  rw [hSum]
  by_cases h : shape = 0
  · subst shape
    have hCount : componentCount 0 pendantMask = 2 := by decide +kernel
    simp only [true_and,ite_true]
    rw [Finset.sum_eq_single pendantMask]
    · rw [ite_eq_left rfl]
      dsimp only [mass]
      rw [hCount]
      simp [maskWeight,Fin.prod_univ_five,pendantMask,quartetExpression]
      ring
    · intro mask _ hMask
      exact ite_eq_right hMask
    · simp
  · simp [h]

/-- The Bell-minus-Fibonacci dimension at six leaves. -/
theorem six_leaf_count : Nat.bell 6 - Nat.fib (2 * 6 - 1) = 114 := by
  decide +kernel

end SuccessorPartitions
