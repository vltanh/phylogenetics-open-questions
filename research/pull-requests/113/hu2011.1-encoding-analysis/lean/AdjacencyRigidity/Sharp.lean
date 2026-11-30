import AdjacencyRigidity.Small

namespace AdjacencyRigidity

/- The two finite decisions below enumerate respectively all 6^6 maps and the
15^2 * 6^2 creation comparisons. They use the kernel-reducible `decide` tactic,
not native_decide, external computation, an axiom, or a sampled test. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem sharp_table_exhaust :
    ∀ f : Fin 6 → Fin 6, (∀ x, f (f x) = x) → (∀ x, f x ≠ x) →
      ∃ i : Fin 15, ∀ x, f x = sharpMate i x := by
  decide

theorem sharp_exhaust (M : Matching (Fin 6)) : ∃ i : Fin 15, M = sharp i := by
  obtain ⟨i, hi⟩ := sharp_table_exhaust M.mate M.involutive M.noFixed
  exact ⟨i, Matching.ext hi⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem sharp_level_comparison :
    ∀ (i j : Fin 15) (a b : Fin 6), a ≠ b →
      (sharp i).mate a ≠ b → (sharp j).mate a ≠ b →
      sharpLevel (sharp i) (force (sharp i) a b) ≤
        sharpLevel (sharp j) (force (sharp j) a b) + 1 := by
  decide

theorem sharp_gain_oscillation : GainOscillation sharpRate 1 := by
  intro a b hab M N hM hN
  obtain ⟨i, rfl⟩ := sharp_exhaust M
  obtain ⟨j, rfl⟩ := sharp_exhaust N
  rw [gain_eq sharpRate (sharp i) hab hM, gain_eq sharpRate (sharp j) hab hN]
  have hij : (sharpLevel (sharp i) (force (sharp i) a b) : ℝ) ≤
      (sharpLevel (sharp j) (force (sharp j) a b) : ℝ) + 1 := by
    exact_mod_cast sharp_level_comparison i j a b hab hM hN
  have hji : (sharpLevel (sharp j) (force (sharp j) a b) : ℝ) ≤
      (sharpLevel (sharp i) (force (sharp i) a b) : ℝ) + 1 := by
    exact_mod_cast sharp_level_comparison j i a b hab hN hM
  unfold sharpRate
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The universal constant three is attained by strictly positive event rates. -/
theorem quantitative_constant_sharp :
    (∀ M N : Matching (Fin 6), 0 < sharpRate M N) ∧
    GainOscillation sharpRate 1 ∧
    DCJ (sharp 3) (sharp 0) ∧ DCJ (sharp 0) (sharp 3) ∧
    |sharpRate (sharp 3) (sharp 0) - sharpRate (sharp 0) (sharp 3)| = 3 := by
  refine ⟨?_, sharp_gain_oscillation, ?_, ?_, ?_⟩
  · intro M N
    unfold sharpRate
    positivity
  · refine ⟨0, 1, by decide, by decide, ?_⟩
    apply Matching.ext
    intro x
    fin_cases x <;> decide
  · refine ⟨0, 2, by decide, by decide, ?_⟩
    apply Matching.ext
    intro x
    fin_cases x <;> decide
  · norm_num [sharpRate, sharpLevel, newlyCreated, sharp, sharpMate]

end AdjacencyRigidity
