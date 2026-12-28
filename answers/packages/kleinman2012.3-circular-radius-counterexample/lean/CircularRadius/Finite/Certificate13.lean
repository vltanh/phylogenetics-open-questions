module

public import CircularRadius.Finite.Certificate12

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

theorem pendant_neutrality : ∀ (i j : SystemId) (s : Fin 16),
    s.val ∈ trivialSplits → gap coefficients i j s.val = 0 := by
  intro i j s hs
  have hsi : s.val ∈ system i := Finset.mem_union_left _ hs
  have hsj : s.val ∈ system j := Finset.mem_union_left _ hs
  have hs0 : s.val ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num [trivialSplits] at hs
  have hi := (normalized_strict_consistency i s hs0).1 hsi
  have hj := (normalized_strict_consistency j s hs0).1 hsj
  unfold gap
  simp only [sub_mul, Finset.sum_sub_distrib]
  change integerScore coefficients j (cut s.val) - integerScore coefficients i (cut s.val) = 0
  rw [hi, hj]
  norm_num

end CircularRadius
