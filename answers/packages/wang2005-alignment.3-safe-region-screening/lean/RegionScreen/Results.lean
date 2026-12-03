import RegionScreen.Model

namespace RegionScreenChallenge
open RegionScreen

variable {R X : Type} [Fintype R] [DecidableEq R]

theorem rotation_gain_is_directed_cut [DecidableEq X] (L : Library R X)
    (symm : SymmetricLibrary L) (p : Positions R X)
    (permutation : Equiv.Perm ℤ) (S : Finset R) (lo hi shift : ℤ)
    (shape : UniformShift p permutation S lo hi shift) :
    numerator L (rotate p permutation S) - numerator L p =
      directedGain (coefficient L p lo hi shift) S := by
  sorry

theorem pair_reward_decomposition (a b : ℚ) (x y : Bool) :
    2 * reward a b x y = (a-b) * (bit x-bit y) + (a+b) * |bit x-bit y| := by
  sorry

theorem pair_submodular_iff (a b : ℚ) :
    -reward a b false false - reward a b true true ≤
      -reward a b false true - reward a b true false ↔ a+b ≤ 0 := by
  sorry

theorem recoding_iff_no_odd_closed_walk (b : R → R → ℚ)
    (symm : ∀ i j, b i j = b j i) :
    (∃ flip : R → Bool, ∀ i j, b i j ≠ 0 →
      Bool.xor (flip i) (flip j) = decide (0 < b i j)) ↔
    (∀ i, ¬ WalkParity b i i true) := by
  sorry

theorem complement_changes_disagreement (x y : Bool) :
    |bit (!x)-bit y| = 1 - |bit x-bit y| := by
  sorry

theorem capped_pair_is_upper_bound (a b : ℚ) (x y : Bool) :
    2 * reward a b x y ≤
      (a-b) * (bit x-bit y) +
        (if 0 < a+b then a+b else (a+b) * |bit x-bit y|) := by
  sorry

theorem breaks_matched_pair_iff_separated (p : Positions R X)
    (permutation : Equiv.Perm ℤ) (S : Finset R) (lo hi shift : ℤ)
    (nonzero : shift ≠ 0) (shape : UniformShift p permutation S lo hi shift)
    (i j : R) (x y : X) (matched : p i x = p j y) (inside : Body lo hi (p i x)) :
    rotate p permutation S i x ≠ rotate p permutation S j y ↔
      ((i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)) := by
  sorry

theorem exact_improvement_margin (P D W L ell : ℚ)
    (weightPositive : 0 < W) (oldPositive : 0 < L) (newPositive : 0 < ell) :
    P / (W*L) < (P+D) / (W*ell) ↔ 0 < L*D - P*(ell-L) := by
  sorry

theorem width_case_criterion (old new : R → ℕ) (S : Finset R) (ell : ℕ)
    (positive : 0 < ell) :
    endpointWidth old new S = ell ↔
      (∀ i, (if i ∈ S then new i else old i) ≤ ell) ∧
      ∃ i, (if i ∈ S then new i else old i) = ell := by
  sorry

theorem perfect_region_can_break (t : ℕ) (positive : 0 < t) :
    ((t-1,t-1) ∈ perfectPairs t) ∧
    rightShiftLastThree t (t-1) ≠ t-1 ∧
    matchingCount (perfectPairs t) id id = t ∧
    matchingCount (perfectPairs t) (rightShiftLastThree t) id = t+1 := by
  sorry

end RegionScreenChallenge
