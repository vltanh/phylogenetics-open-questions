import AdjacencyRigidity.Small

namespace AdjacencyRigidity

private theorem paired {f : Fin 6 → Fin 6} (hf : Function.Involutive f)
    {a b : Fin 6} (h : f a = b) : f b = a := by
  rw [← h]
  exact hf a

/-- Once two pairs are known, the last two vertices must be paired. -/
private theorem remaining_pair {f : Fin 6 → Fin 6} (hf : Function.Involutive f)
    (hn : ∀ x, f x ≠ x) {a b c d e g : Fin 6}
    (hab : f a = b) (hcd : f c = d)
    (unused : e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d)
    (covers : ∀ x : Fin 6, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = g) :
    f e = g := by
  rcases unused with ⟨hea, heb, hec, hed⟩
  rcases covers (f e) with h | h | h | h | h | h
  · exact (heb ((paired hf h).symm.trans hab)).elim
  · exact (hea ((paired hf h).symm.trans (paired hf hab))).elim
  · exact (hed ((paired hf h).symm.trans hcd)).elim
  · exact (hec ((paired hf h).symm.trans (paired hf hcd))).elim
  · exact (hn e h).elim
  · exact h

/-- Enumerate the partner of zero and the partner of the first unused vertex.
The last pair is forced, leaving exactly the fifteen table rows. -/
theorem sharp_table_exhaust :
    ∀ f : Fin 6 → Fin 6, (∀ x, f (f x) = x) → (∀ x, f x ≠ x) →
      ∃ i : Fin 15, ∀ x, f x = sharpMate i x := by
  intro f hf hn
  generalize h0 : f 0 = a
  fin_cases a
  · exact (hn 0 h0).elim
  · have h1 : f 1 = 0 := paired hf h0
    generalize h2 : f 2 = b
    fin_cases b
    · have impossible : (2 : Fin 6) = 1 := (paired hf h2).symm.trans h0
      exact (by decide : _ ≠ _) impossible |>.elim
    · have impossible : (2 : Fin 6) = 0 := (paired hf h2).symm.trans h1
      exact (by decide : _ ≠ _) impossible |>.elim
    · exact (hn 2 h2).elim
    · have h3 : f 3 = 2 := paired hf h2
      have h4 : f 4 = 5 := remaining_pair hf hn h0 h2 (by decide) (by decide)
      have h5 : f 5 = 4 := paired hf h4
      refine ⟨0, ?_⟩
      intro x
      fin_cases x <;> simp [sharpMate, h0, h1, h2, h3, h4, h5]
    · have h4 : f 4 = 2 := paired hf h2
      have h3 : f 3 = 5 := remaining_pair hf hn h0 h2 (by decide) (by decide)
      have h5 : f 5 = 3 := paired hf h3
      refine ⟨1, ?_⟩
      intro x
      fin_cases x <;> simp [sharpMate, h0, h1, h2, h3, h4, h5]
    · have h5 : f 5 = 2 := paired hf h2
      have h3 : f 3 = 4 := remaining_pair hf hn h0 h2 (by decide) (by decide)
      have h4 : f 4 = 3 := paired hf h3
      refine ⟨2, ?_⟩
      intro x
      fin_cases x <;> simp [sharpMate, h0, h1, h2, h3, h4, h5]
  · have h2 : f 2 = 0 := paired hf h0
    generalize h1 : f 1 = b
    fin_cases b
    · have impossible : (1 : Fin 6) = 2 := (paired hf h1).symm.trans h0
      exact (by decide : _ ≠ _) impossible |>.elim
    · exact (hn 1 h1).elim
    · have impossible : (1 : Fin 6) = 0 := (paired hf h1).symm.trans h2
      exact (by decide : _ ≠ _) impossible |>.elim
    · have h3 : f 3 = 1 := paired hf h1
      have h4 : f 4 = 5 := remaining_pair hf hn h0 h1 (by decide) (by decide)
      have h5 : f 5 = 4 := paired hf h4
      refine ⟨3, ?_⟩
      intro x
      fin_cases x <;> simp [sharpMate, h0, h1, h2, h3, h4, h5]
    · have h4 : f 4 = 1 := paired hf h1
      have h3 : f 3 = 5 := remaining_pair hf hn h0 h1 (by decide) (by decide)
      have h5 : f 5 = 3 := paired hf h3
      refine ⟨4, ?_⟩
      intro x
      fin_cases x <;> simp [sharpMate, h0, h1, h2, h3, h4, h5]
    · have h5 : f 5 = 1 := paired hf h1
      have h3 : f 3 = 4 := remaining_pair hf hn h0 h1 (by decide) (by decide)
      have h4 : f 4 = 3 := paired hf h3
      refine ⟨5, ?_⟩
      intro x
      fin_cases x <;> simp [sharpMate, h0, h1, h2, h3, h4, h5]
  · have h3 : f 3 = 0 := paired hf h0
    generalize h1 : f 1 = b
    fin_cases b
    · have impossible : (1 : Fin 6) = 3 := (paired hf h1).symm.trans h0
      exact (by decide : _ ≠ _) impossible |>.elim
    · exact (hn 1 h1).elim
    · have h2 : f 2 = 1 := paired hf h1
      have h4 : f 4 = 5 := remaining_pair hf hn h0 h1 (by decide) (by decide)
      have h5 : f 5 = 4 := paired hf h4
      refine ⟨6, ?_⟩
      intro x
      fin_cases x <;> simp [sharpMate, h0, h1, h2, h3, h4, h5]
    · have impossible : (1 : Fin 6) = 0 := (paired hf h1).symm.trans h3
      exact (by decide : _ ≠ _) impossible |>.elim
    · have h4 : f 4 = 1 := paired hf h1
      have h2 : f 2 = 5 := remaining_pair hf hn h0 h1 (by decide) (by decide)
      have h5 : f 5 = 2 := paired hf h2
      refine ⟨7, ?_⟩
      intro x
      fin_cases x <;> simp [sharpMate, h0, h1, h2, h3, h4, h5]
    · have h5 : f 5 = 1 := paired hf h1
      have h2 : f 2 = 4 := remaining_pair hf hn h0 h1 (by decide) (by decide)
      have h4 : f 4 = 2 := paired hf h2
      refine ⟨8, ?_⟩
      intro x
      fin_cases x <;> simp [sharpMate, h0, h1, h2, h3, h4, h5]
  · have h4 : f 4 = 0 := paired hf h0
    generalize h1 : f 1 = b
    fin_cases b
    · have impossible : (1 : Fin 6) = 4 := (paired hf h1).symm.trans h0
      exact (by decide : _ ≠ _) impossible |>.elim
    · exact (hn 1 h1).elim
    · have h2 : f 2 = 1 := paired hf h1
      have h3 : f 3 = 5 := remaining_pair hf hn h0 h1 (by decide) (by decide)
      have h5 : f 5 = 3 := paired hf h3
      refine ⟨9, ?_⟩
      intro x
      fin_cases x <;> simp [sharpMate, h0, h1, h2, h3, h4, h5]
    · have h3 : f 3 = 1 := paired hf h1
      have h2 : f 2 = 5 := remaining_pair hf hn h0 h1 (by decide) (by decide)
      have h5 : f 5 = 2 := paired hf h2
      refine ⟨10, ?_⟩
      intro x
      fin_cases x <;> simp [sharpMate, h0, h1, h2, h3, h4, h5]
    · have impossible : (1 : Fin 6) = 0 := (paired hf h1).symm.trans h4
      exact (by decide : _ ≠ _) impossible |>.elim
    · have h5 : f 5 = 1 := paired hf h1
      have h2 : f 2 = 3 := remaining_pair hf hn h0 h1 (by decide) (by decide)
      have h3 : f 3 = 2 := paired hf h2
      refine ⟨11, ?_⟩
      intro x
      fin_cases x <;> simp [sharpMate, h0, h1, h2, h3, h4, h5]
  · have h5 : f 5 = 0 := paired hf h0
    generalize h1 : f 1 = b
    fin_cases b
    · have impossible : (1 : Fin 6) = 5 := (paired hf h1).symm.trans h0
      exact (by decide : _ ≠ _) impossible |>.elim
    · exact (hn 1 h1).elim
    · have h2 : f 2 = 1 := paired hf h1
      have h3 : f 3 = 4 := remaining_pair hf hn h0 h1 (by decide) (by decide)
      have h4 : f 4 = 3 := paired hf h3
      refine ⟨12, ?_⟩
      intro x
      fin_cases x <;> simp [sharpMate, h0, h1, h2, h3, h4, h5]
    · have h3 : f 3 = 1 := paired hf h1
      have h2 : f 2 = 4 := remaining_pair hf hn h0 h1 (by decide) (by decide)
      have h4 : f 4 = 2 := paired hf h2
      refine ⟨13, ?_⟩
      intro x
      fin_cases x <;> simp [sharpMate, h0, h1, h2, h3, h4, h5]
    · have h4 : f 4 = 1 := paired hf h1
      have h2 : f 2 = 3 := remaining_pair hf hn h0 h1 (by decide) (by decide)
      have h3 : f 3 = 2 := paired hf h2
      refine ⟨14, ?_⟩
      intro x
      fin_cases x <;> simp [sharpMate, h0, h1, h2, h3, h4, h5]
    · have impossible : (1 : Fin 6) = 0 := (paired hf h1).symm.trans h5
      exact (by decide : _ ≠ _) impossible |>.elim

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
