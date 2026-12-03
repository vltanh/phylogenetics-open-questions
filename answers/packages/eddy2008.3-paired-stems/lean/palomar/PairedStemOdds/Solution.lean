import PairedStemOdds.Defs

set_option autoImplicit false

namespace PairedStemOddsChallenge

open PairedStemOdds

open Filter
open scoped BigOperators Topology

theorem exact_scores (P : PairRow) {m L : ℕ} (hm : 1 ≤ m) (fit : 2*m+3 ≤ L)
    (x : Word L) :
    insideOdds P m x = fragmentSum P m x / (gamma L * normalizer m L) ∧
    Real.exp (cyk P m x) = fragmentMax P m x / (gamma L * normalizer m L) ∧
    uniformWord (fun _ : Word L => True) = 1 ∧
    (∑ w : Word L, fragmentSum P m w / 4^L) = gamma L * normalizer m L := by
  sorry

theorem independent_centers {m L b c j k : ℕ} (hbc : b ≠ c)
    (h₁ : feasible m L b j) (h₂ : feasible m L c k)
    (A : Word j → Prop) (B : Word k → Prop) :
    uniformWord (fun x : Word L => A (stemClasses x b j) ∧ B (stemClasses x c k)) =
      uniformWord A * uniformWord B := by
  sorry

theorem finite_calibration (P : PairRow) {m L : ℕ} (hm : 1 ≤ m)
    (fit : 2*m+3 ≤ L) (x : ℝ) :
    let n : ℝ := ((L-2*m-2 : ℕ) : ℝ)
    let h := centerExceedance P m L x
    |uniformWord (fun w : Word L => cyk P m w - scoreOffset m L ≤ x) -
        Real.exp (-(n*h))| ≤ min 1 (n*(8*m+9)*h^2 + (2*m+2)*h) := by
  sorry

theorem hitting_cutoff (P : PairRow) (hn : nonlattice P)
    {u : ℕ → ℝ} {k : ℕ → ℕ} {v : ℝ} (hu : Tendsto u atTop atTop)
    (hk : ∀ n, 1 ≤ k n) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (window : Tendsto (fun n => criticalWindow P (k n) (u n)) atTop (𝓝 v)) :
    0 < overshootConstant P ∧
    Tendsto (fun n => Real.exp (u n) * uniformWord (fun w : Word (k n) =>
      ∃ j ∈ depths (k n), u n < partialScore P w j))
      atTop (𝓝 (overshootConstant P * v)) := by
  sorry

theorem cyk_gumbel (P : PairRow) (hn : nonlattice P) {L m : ℕ → ℕ} {v : ℝ}
    (geo : Geometry L m) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (bounded : ∃ C > 0, ∀ᶠ n in atTop, (m n : ℝ) ≤ C * Real.log (L n))
    (window : Tendsto (fun n => criticalWindow P (m n) (Real.log (L n))) atTop (𝓝 v))
    (z : ℝ) :
    Tendsto (fun n => uniformWord (fun w : Word (L n) =>
      cyk P (m n) w - scoreOffset (m n) (L n) - Real.log (L n) ≤ z))
      atTop (𝓝 (Real.exp (-(overshootConstant P * v * Real.exp (-z))))) := by
  sorry

theorem one_center_rate (P : PairRow) {L m : ℕ → ℕ} {c x : ℝ}
    (geo : LogGeometry L m c) (hx : 0 < x) (ceiling : x < c * maxScore P) :
    Tendsto (fun n => -Real.log (uniformWord (fun w : Word (m n) =>
      ∃ j ∈ depths (m n), x * Real.log (L n) ≤ partialScore P w j)) /
        Real.log (L n)) atTop (𝓝 (rate P c x)) := by
  sorry

theorem cyk_growth (P : PairRow) {L m : ℕ → ℕ} {c : ℝ} (geo : LogGeometry L m c) :
    ConvergesInProbability L (fun n w =>
      (cyk P (m n) w - scoreOffset (m n) (L n)) / Real.log (L n)) (growth P c) ∧
    (1 ≤ c * tiltedMean P → growth P c = 1) ∧
    (c * (-Real.log (bestMass P)) < 1 →
      Tendsto (fun n => uniformWord (fun w : Word (L n) =>
        cyk P (m n) w - scoreOffset (m n) (L n) =
          m n * maxScore P - span (m n) * Real.log (p (L n)))) atTop (𝓝 1)) := by
  sorry

theorem inside_bulk (P : PairRow) {L m : ℕ → ℕ} {c : ℝ} (geo : LogGeometry L m c) :
    ConvergesInProbability L (fun n w => inside P (m n) w)
      (Real.log (2 * cap P c - cap P c ^ 2)) := by
  sorry

theorem inside_tail (P : PairRow) {L m : ℕ → ℕ} {c s : ℝ} (geo : LogGeometry L m c)
    (hs : 0 < s) (ceiling : 1+s < c * maxScore P) :
    Tendsto (fun n => -Real.log (uniformWord (fun w : Word (L n) =>
      s * Real.log (L n) ≤ inside P (m n) w)) / Real.log (L n))
      atTop (𝓝 (rate P c (1+s) - 1)) := by
  sorry

theorem inside_above_single_center (P : PairRow) {L m : ℕ → ℕ} {c s : ℝ}
    (geo : LogGeometry L m c) (hs : 0 < s) (ceiling : c * maxScore P < 1+s) :
    (∀ d > 0, Tendsto (fun n => Real.rpow (L n) d * uniformWord (fun w : Word (L n) =>
      s * Real.log (L n) ≤ inside P (m n) w)) atTop (𝓝 0)) ∧
    (c * maxScore P < s → ∀ᶠ n in atTop, ∀ w : Word (L n),
      inside P (m n) w < s * Real.log (L n)) := by
  sorry

theorem fixed_stem_laws (P : PairRow) {m : ℕ} (hm : 1 ≤ m) :
    (∀ L : ℕ, 2*m+3 ≤ L →
      uniformWord (fun w : Word L => cyk P m w - scoreOffset m L <
          m * maxScore P - span m * Real.log (p L)) ≤
        (1 - bestMass P ^ m) ^ (L / (2*m+3))) ∧
    0 < fixedVariance P m ∧
    (∀ z : ℝ, Tendsto (fun L : ℕ => uniformWord (fun w : Word L =>
      Real.sqrt L * inside P m w ≤ z)) atTop
        (𝓝 (normalCDF (z / Real.sqrt (fixedVariance P m))))) := by
  sorry

end PairedStemOddsChallenge
