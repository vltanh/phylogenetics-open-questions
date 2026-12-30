module

public import CubeHMM.Main

@[expose] public section

namespace CubeHMM

theorem delta_mass {J X Q : Type*} [Fintype J] [DecidableEq Q]
    (q : X → Q) (F : J → X → X) (w : J → ℚ) (x : X) (c : Q) :
    lazyMass q F w x c =
      indicator (q x) c + ∑ j, w j * (indicator (q (F j x)) c - indicator (q x) c) := by
  simp only [lazyMass, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Strictly positive probes suffice when every event weight can vary. -/
theorem positive_iff_events {J X Q : Type*} [Fintype J] [DecidableEq Q]
    (q : X → Q) (F : J → X → X) :
    (∀ (w : J → ℚ), (∀ j, 0 < w j) → (∑ j, w j) < 1 / 4 → ∀ x y,
      q x = q y → ∀ c, lazyMass q F w x c = lazyMass q F w y c) ↔ EventCompatible q F := by
  classical
  refine ⟨?_, fun h w _ _ x y hxy c => events_mass_eq q F h w x y hxy c⟩
  intro h j x y hxy
  let w : J → ℚ := fun _ => 1 / (8 * (Fintype.card J + 1 : ℚ))
  let v : J → ℚ := fun k => w k + if k = j then 1 / 8 else 0
  have hw₀ : ∀ k, 0 < w k := by intro k; unfold w; positivity
  have hv₀ : ∀ k, 0 < v k := by
    intro k
    exact add_pos_of_pos_of_nonneg (hw₀ k) (by split <;> norm_num)
  have hw : (∑ k, w k) < 1 / 8 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hv : (∑ k, v k) < 1 / 4 := by
    simp [v, Finset.sum_add_distrib]
    linarith
  let c := q (F j x)
  have hw' := h w hw₀ (by linarith) x y hxy c
  have hv' := h v hv₀ hv x y hxy c
  have bump (z : X) : lazyMass q F v z c = lazyMass q F w z c +
      (1 / 8) * (indicator (q (F j z)) c - indicator (q z) c) := by
    rw [delta_mass, delta_mass]
    simp [v, add_mul, Finset.sum_add_distrib, ite_mul, add_assoc]
  rw [bump, bump, hw', hxy] at hv'
  have he : indicator (q (F j x)) c = indicator (q (F j y)) c := by linarith
  by_contra hn
  simp [indicator, c, Ne.symm hn] at he

theorem source_row_mass {I Q : Type*} [Fintype I] [DecidableEq I] [DecidableEq Q]
    (q : Cube I → Q) (w : Cube I × I → ℚ) (x : Cube I) (c : Q) :
    lazyMass q sourceEvents w x c =
      (1 - ∑ i, w (x, i)) * indicator (q x) c +
        ∑ i, w (x, i) * indicator (q (flip i x)) c := by
  rw [delta_mass, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [sourceEvents, sourceMove, ite_true, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    ring
  · intro a _ h
    simp [sourceEvents, sourceMove, Ne.symm h]
  · simp

/-- Equal clades in the stacked example fail already at strictly positive rates. -/
theorem positive_stack (w : Fin 2 → ℚ) (h : 0 < w 1) :
    lazyMass stackedClades flip w (twoBits false true) (stackedClades (twoBits false false)) =
      w 1 ∧
    lazyMass stackedClades flip w (twoBits true true) (stackedClades (twoBits false false)) = 0 ∧
    0 <
      w 1 := by
  have e : flip 0 (twoBits false true) = twoBits true true := by decide
  have f : flip 1 (twoBits false true) = twoBits false false := by decide
  have g : flip 0 (twoBits true true) = twoBits false true := by decide
  have k : flip 1 (twoBits true true) = twoBits true false := by decide
  have ht : stackedClades (twoBits true true) ≠ stackedClades (twoBits false false) := by decide
  have hu : stackedClades (twoBits false true) ≠ stackedClades (twoBits false false) := by decide
  have hv : stackedClades (twoBits true false) ≠ stackedClades (twoBits false false) := by decide
  simp [lazyMass, indicator, Fin.sum_univ_two, e, f, g, k, ht, hu, hv, h]

end CubeHMM
