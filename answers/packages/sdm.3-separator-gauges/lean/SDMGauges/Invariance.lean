import SDMGauges.Kernel

namespace SDMGauges

open scoped BigOperators

theorem raw_residual_invariant {r : ℕ} (hub spoke : CoreData r)
    (xy : Fin r → ℝ) (s : Parameters r) (t : Fin r → ℝ) (e : Comparison r) :
    rawResidual hub spoke xy (shift s t) e = rawResidual hub spoke xy s e := by
  rcases e with ⟨p, i, j⟩ | ⟨p, q⟩
  · rfl
  · dsimp [rawResidual, shift]
    ring

theorem raw_score_invariant {r : ℕ} (w : Comparison r → ℝ)
    (hub spoke : CoreData r) (xy : Fin r → ℝ)
    (s : Parameters r) (t : Fin r → ℝ) :
    rawScore w hub spoke xy (shift s t) = rawScore w hub spoke xy s := by
  simp only [rawScore, raw_residual_invariant]

theorem raw_satellite_value_invariant {r : ℕ} (xy : Fin r → ℝ)
    (s : Parameters r) (t : Fin r → ℝ) (p : Fin r) :
    rawSatelliteValue xy (shift s t) p = rawSatelliteValue xy s p := by
  dsimp [rawSatelliteValue, shift]
  ring

theorem raw_core_values_invariant {r : ℕ} (hub spoke : CoreData r)
    (s : Parameters r) (t : Fin r → ℝ) (p : Fin r) (i j : Fin 4) :
    rawCoreValues hub spoke (shift s t) p i j = rawCoreValues hub spoke s p i j := by
  rfl

theorem satellite_variance_invariant {r : ℕ} (w xy : Fin r → ℝ)
    (s : Parameters r) (t : Fin r → ℝ) :
    weightedVariance w (rawSatelliteValue xy (shift s t)) =
      weightedVariance w (rawSatelliteValue xy s) := by
  have he : rawSatelliteValue xy (shift s t) = rawSatelliteValue xy s :=
    funext (raw_satellite_value_invariant xy s t)
  rw [he]

theorem original_score_invariant {r : ℕ} (wHub : ℝ) (wSpoke : Fin r → ℝ)
    (hub spoke : CoreData r) (xy : Fin r → ℝ)
    (s : Parameters r) (t : Fin r → ℝ) :
    originalScore wHub wSpoke hub spoke xy (shift s t) =
      originalScore wHub wSpoke hub spoke xy s := by
  simp only [originalScore, raw_core_values_invariant, satellite_variance_invariant]

theorem shift_preserves_normalization {r : ℕ} (s : Parameters r)
    (t : Fin r → ℝ) (hn : Normalized s) (ht : (∑ p, t p) = 0) :
    Normalized (shift s t) := by
  refine ⟨hn.1, hn.2.1, ?_, ?_, ?_, hn.2.2.2.2.2⟩
  · simp only [shift, Finset.sum_add_distrib, ht, hn.2.2.1, add_zero]
  · simp only [shift, Finset.sum_sub_distrib, ht, hn.2.2.2.1, sub_zero]
  · intro p
    have h := hn.2.2.2.2.1 p
    dsimp [shift]
    linarith

theorem shift_nontrivial {r : ℕ} (s : Parameters r) (t : Fin r → ℝ)
    (ht : t ≠ fun _ => 0) : shift s t ≠ s := by
  intro he
  apply ht
  funext p
  have h := congrArg (fun z : Parameters r => z.xOffset p) he
  dsimp [shift] at h
  linarith

theorem positive_pendant_lengths (c t : ℝ) (h : |t| < c) :
    0 < c + t ∧ 0 < c - t := by
  have ht := abs_lt.mp h
  constructor <;> linarith

end SDMGauges
