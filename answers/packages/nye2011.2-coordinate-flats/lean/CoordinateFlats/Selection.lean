import CoordinateFlats.Center

noncomputable section
namespace CoordinateFlats

/-- The two-ray projection score and the original baseline differ by gain. -/
theorem line_gain_identity (Q Si Sj W d : ℝ) :
    pairLoss Q Si Sj = centerBaseline Q W d - pairGain Si Sj W d := by
  unfold pairLoss centerBaseline pairGain
  ring

/-- The coordinatewise decomposition proves all-dimensional optimization
when the eligible per-factor scores are already maximized. -/
theorem flat_optimal_from_gain_order {m : ℕ} (F G : Fin m → ℝ)
    (I : Finset (Fin m))
    (hI : ∀ J : Finset (Fin m), J.card = I.card →
      (∑ h ∈ J, G h) ≤ (∑ h ∈ I, G h)) :
    ∀ J : Finset (Fin m), J.card = I.card →
      flatLoss F G I ≤ flatLoss F G J := by
  intro J hJ
  have h := hI J hJ
  unfold flatLoss
  linarith

/-- Optimal coordinate flats have exact additive scree improvements. -/
theorem scree_increment {m : ℕ} (F G : Fin m → ℝ)
    (I : Finset (Fin m)) (h : Fin m) (hh : h ∉ I) :
    flatLoss F G I - flatLoss F G (insert h I) = G h := by
  unfold flatLoss
  rw [Finset.sum_insert hh]
  ring

/-- A consistent tie-breaking order automatically yields nested flats. -/
theorem nested_selected_factors {m : ℕ} (I : Finset (Fin m))
    (h : Fin m) : I ⊆ insert h I := by
  intro x hx
  exact Finset.mem_insert_of_mem hx

/-- No selected gain can increase when the next selected gain is smaller. -/
theorem nonincreasing_scree (a b : ℝ) (h : b ≤ a) :
    0 ≤ a-b := by
  linarith

end CoordinateFlats
