import LabeledRF.Words

namespace LabeledRF

theorem step_run_bound {move : Move} {a b : Core} (h : Step move a b)
    (color : Bool) :
    runs color a.word ≤ runs color b.word + (if move = .flip then 1 else 0) ∧
    runs color b.word ≤ runs color a.word + (if move = .flip then 1 else 0) := by
  cases h with
  | contract «prefix» suffix x ha hb _ =>
      rw [ha, hb, runs_stutter]
      simp
  | expand «prefix» suffix x ha hb _ =>
      rw [ha, hb, runs_stutter]
      simp
  | flip «prefix» suffix x y ha hb _ =>
      rw [ha, hb]
      exact ⟨runs_change_le color x y «prefix» suffix,
        runs_change_le color y x «prefix» suffix⟩
  | outside move a => cases move <;> simp

theorem step_shape_barrier {move : Move} {a b : Core} (h : Step move a b) :
    a.shape = b.shape ∨ a.shape = none ∨ b.shape = none := by
  cases h with
  | contract _ _ _ _ _ hs => rcases hs with hs | hs; exact Or.inl hs; exact Or.inr (Or.inr hs)
  | expand _ _ _ _ _ hs => rcases hs with hs | hs; exact Or.inl hs; exact Or.inr (Or.inl hs)
  | flip _ _ _ _ _ _ hs => exact Or.inl hs
  | outside _ _ => exact Or.inl rfl

theorem trace_run_bound {a b : Core} {moves : List Move}
    (h : Trace a b moves) (color : Bool) :
    runs color a.word ≤ runs color b.word + tally .flip moves ∧
    runs color b.word ≤ runs color a.word + tally .flip moves := by
  induction h with
  | nil a => simp [tally]
  | @cons move a b c moves step tail ih =>
      rcases step_run_bound step color with ⟨h1, h2⟩
      simp only [tally]
      omega

/-- A different resolved quartet cannot be reached without paying the run
barrier. The proof derives the star obstruction from the local constructors;
it does not assume a star visit or a monotone edit sequence. -/
theorem quartet_flip_lower_bound {a b : Core} {moves : List Move}
    (h : Trace a b moves) (different : a.shape ≠ b.shape) :
    barrierCost a b ≤ tally .flip moves := by
  revert different
  induction h with
  | nil a => intro different; exact False.elim (different rfl)
  | @cons move a x b moves step tail ih =>
      intro different
      let k : Nat := if move = .flip then 1 else 0
      have hs0 := (step_run_bound step false).1
      have hs1 := (step_run_bound step true).1
      change barrierCost a b ≤ k + tally .flip moves
      by_cases same : a.shape = x.shape
      · have hx : x.shape ≠ b.shape := by simpa [← same] using different
        have hi := ih hx
        unfold barrierCost at hi ⊢
        by_cases hh : runs false x.word + runs false b.word ≤
            runs true x.word + runs true b.word
        · rw [min_eq_left hh] at hi
          have hm := min_le_left
            (runs false a.word + runs false b.word)
            (runs true a.word + runs true b.word)
          dsimp [k] at *
          omega
        · have hh' : runs true x.word + runs true b.word ≤
              runs false x.word + runs false b.word := by omega
          rw [min_eq_right hh'] at hi
          have hm := min_le_right
            (runs false a.word + runs false b.word)
            (runs true a.word + runs true b.word)
          dsimp [k] at *
          omega
      · rcases step_shape_barrier step with hs | ha | hx
        · exact False.elim (same hs)
        · obtain ⟨color, hz⟩ := star_zero_run ha
          have hb := (trace_run_bound (Trace.cons step tail) color).2
          have hm := barrier_le_color a b color
          simp only [tally] at hb
          dsimp [k] at *
          omega
        · obtain ⟨color, hz⟩ := star_zero_run hx
          have ha := (step_run_bound step color).1
          have hb := (trace_run_bound tail color).2
          have hm := barrier_le_color a b color
          dsimp [k] at *
          omega

end LabeledRF
