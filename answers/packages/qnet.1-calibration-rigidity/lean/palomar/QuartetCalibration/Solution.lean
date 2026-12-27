import QuartetCalibration.Main

open scoped NNReal

namespace QuartetCalibrationChallenge
open QuartetCalibration

theorem displays_corner_iff {n : ℕ} (s t : Split n) :
    displays t (corner s) ↔ t = s := by
  exact QuartetCalibration.displays_corner_iff s t

theorem profile_corner {n : ℕ} (w : Split n → ℝ≥0) (s : Split n) :
    profile w (corner s) = w s := by
  exact QuartetCalibration.profile_corner w s

theorem overlap_to_base {n : ℕ} (hn : 5 ≤ n) (s : Split n) :
    (∃ q : Quartet n, displays s q ∧ displays (baseSplit hn) q) ∨
    ∃ (t : Split n) (q r : Quartet n),
      displays s q ∧ displays t q ∧ displays t r ∧ displays (baseSplit hn) r := by
  exact QuartetCalibration.overlap_to_base hn s

theorem nnreal_additive_linear (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0)
    (ha : ∀ x y, f (x + y) = f x + f y) :
    ∀ x, f x = f 1 * x := by
  exact QuartetCalibration.nnreal_additive_linear f h0 ha

theorem preservation_identity {n : ℕ} (F : Quartet n → ℝ≥0 → ℝ≥0)
    (hF : Preserves F) (w : Split n → ℝ≥0) (q : Quartet n) :
    F q (profile w q) = profile (fun s => F (corner s) (w s)) q := by
  exact QuartetCalibration.preservation_identity F hF w q

theorem calibration_on_split {n : ℕ} (F : Quartet n → ℝ≥0 → ℝ≥0)
    (h0 : ZeroFixing F) (hF : Preserves F) (s : Split n) (q : Quartet n)
    (hd : displays s q) (x : ℝ≥0) : F q x = F (corner s) x := by
  exact QuartetCalibration.calibration_on_split F h0 hF s q hd x

theorem calibration_rigidity {n : ℕ} (hn : 5 ≤ n)
    (F : Quartet n → ℝ≥0 → ℝ≥0) (h0 : ZeroFixing F) :
    Preserves F ↔ ∃ c : ℝ≥0, ∀ q : Quartet n,
      (∃ s : Split n, displays s q) → ∀ x : ℝ≥0, F q x = c * x := by
  exact QuartetCalibration.calibration_rigidity hn F h0

theorem diagonal_rigidity {n : ℕ} (hn : 5 ≤ n) (d : Quartet n → ℝ≥0) :
    Preserves (fun q x => d q * x) ↔ ∃ c : ℝ≥0, ∀ q : Quartet n,
      (∃ s : Split n, displays s q) → d q = c := by
  exact QuartetCalibration.diagonal_rigidity hn d

theorem uniform_preserves_four (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) :
    Preserves (n := 4) (fun _ => f) := by
  exact QuartetCalibration.uniform_preserves_four f h0

theorem square_fails {n : ℕ} (hn : 5 ≤ n) :
    ¬Preserves (n := n) (fun _ x => x ^ 2) := by
  exact QuartetCalibration.square_fails hn

theorem saturation_fails {n : ℕ} (hn : 5 ≤ n) :
    ¬Preserves (n := n) (fun _ x => x / (1 + x)) := by
  exact QuartetCalibration.saturation_fails hn

theorem weighted_loss_identifies {n : ℕ} (β : Quartet n → ℝ)
    (hβ : ∀ q, 0 ≤ β q) (hcorner : ∀ s : Split n, 0 < β (corner s))
    (u w : Split n → ℝ≥0) : loss β (profile u) w = 0 ↔ w = u := by
  exact QuartetCalibration.weighted_loss_identifies β hβ hcorner u w

theorem loss_nonneg {n : ℕ} (β : Quartet n → ℝ) (hβ : ∀ q, 0 ≤ β q)
    (y : Quartet n → ℝ≥0) (w : Split n → ℝ≥0) : 0 ≤ loss β y w := by
  exact QuartetCalibration.loss_nonneg β hβ y w

theorem weighted_loss_minimizer {n : ℕ} (β : Quartet n → ℝ)
    (hβ : ∀ q, 0 ≤ β q) (hcorner : ∀ s : Split n, 0 < β (corner s))
    (u w : Split n → ℝ≥0) :
    (∀ v : Split n → ℝ≥0, loss β (profile u) w ≤ loss β (profile u) v) ↔ w = u := by
  exact QuartetCalibration.weighted_loss_minimizer β hβ hcorner u w

end QuartetCalibrationChallenge
