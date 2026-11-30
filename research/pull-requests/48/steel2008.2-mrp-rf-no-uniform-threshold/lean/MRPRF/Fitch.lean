import MRPRF.Defs

namespace MRPRF

noncomputable section
open scoped BigOperators

/-- The complete 36-case local NNI table gives a change of at most one step. -/
theorem local_difference_bounds (s t : State) (a b : Bool) :
    -1 ≤ localDifference s t a b ∧ localDifference s t a b ≤ 1 := by
  fin_cases s <;> fin_cases t <;> cases a <;> cases b <;>
    norm_num [localDifference, mergeCost, mergeState, leafState]

/-- This ties the finite table to the two explicitly constructed labeled trees. -/
theorem actual_fitch_difference (h : ℕ) (χ : ℕ → Bool) :
    ((fitch χ (trueTree h)).2 : ℤ) - ((fitch χ (alternativeTree h)).2 : ℤ) =
      localDifference (fitch χ (caterpillar 0 h)).1
        (fitch χ (caterpillar (h + 1) h)).1 (χ (2 * h + 2)) (χ (2 * h + 3)) := by
  simp only [trueTree, alternativeTree, fitch, localDifference]
  push_cast
  ring

/-- Join probabilities are obtained by summing exactly the Fitch-state table. -/
theorem joinMass_table (a b : Mass) (u : State) :
    massAt (joinMass a b) u =
      ∑ s : State, ∑ t : State,
        if mergeState s t = u then massAt a s * massAt b t else 0 := by
  fin_cases u <;>
    simp [Fin.sum_univ_succ, joinMass, massAt, mergeState] <;> ring

/-- In particular, ambiguous states have not been silently discarded. -/
theorem nni_character_factor (a d : Mass) :
    nniCharacter a d = imbalance a * imbalance d := by
  simp [nniCharacter, Fin.sum_univ_succ, Fintype.sum_bool,
    localDifference, mergeCost, mergeState, leafState, leafWeight,
    massAt, imbalance]
  ring

theorem mass_total_join (a b : Mass) :
    massTotal (joinMass a b) = massTotal a * massTotal b := by
  simp only [massTotal, joinMass]
  ring

@[simp] theorem cater_mass_total (h : ℕ) :
    massTotal (caterMass h) = (x + y) ^ h := by
  induction h with
  | zero => simp [caterMass, massTotal]
  | succ h ih =>
      rw [caterMass, mass_total_join, ih]
      simp [massTotal, leafMass, pow_succ]

/-- The generating-polynomial recursion is the recursion of the actual side tree. -/
theorem tree_mass_caterpillar (start h : ℕ) :
    treeMass (caterpillar start h) = caterMass (h + 1) := by
  induction h with
  | zero =>
      simp [treeMass, caterpillar, caterMass, joinMass, leafMass]
  | succ h ih =>
      change joinMass (treeMass (caterpillar start h)) leafMass =
        joinMass (caterMass (h + 1)) leafMass
      rw [ih]

/-- Two caterpillar joins produce this polynomial identity before specializing
X+Y to one. -/
theorem imbalance_two_joins (a : Mass) :
    imbalance (joinMass (joinMass a leafMass) leafMass) =
      x * y * ((x - y) * massTotal a + imbalance a) := by
  simp only [imbalance, joinMass, leafMass, massTotal]
  ring

theorem cater_imbalance_two_steps (h : ℕ) :
    imbalance (caterMass (h + 2)) =
      x * y * ((x - y) * (x + y) ^ h + imbalance (caterMass h)) := by
  simpa only [caterMass, cater_mass_total] using imbalance_two_joins (caterMass h)

/-- The auxiliary factor is proved from the actual Fitch recurrence. -/
theorem even_cater_imbalance (r : ℕ) :
    imbalance (caterMass (2 * r)) = x * y * evenCore r := by
  induction r with
  | zero => simp [caterMass, imbalance, evenCore]
  | succ r ih =>
      rw [show 2 * (r + 1) = 2 * r + 2 by omega,
        cater_imbalance_two_steps, ih, evenCore]
      ring

/-- Exact NNI character polynomial, still in independent leaf-count variables. -/
theorem even_nni_character (r : ℕ) :
    nniCharacter (caterMass (2 * r)) (caterMass (2 * r)) =
      x ^ 2 * y ^ 2 * (evenCore r) ^ 2 := by
  rw [nni_character_factor, even_cater_imbalance]
  ring

end

end MRPRF
