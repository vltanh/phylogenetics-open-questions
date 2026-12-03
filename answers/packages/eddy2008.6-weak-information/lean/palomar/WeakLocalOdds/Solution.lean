import WeakLocalOdds.Defs

set_option autoImplicit false

namespace WeakLocalOddsChallenge

open WeakLocalOdds


open Filter MeasureTheory
open scoped BigOperators Topology

theorem lattice_normalization (q ρ : ℝ) (hq : Allowed q) {L N : ℕ → ℕ}
    (geo : Geometry L N ρ) :
    0 < K q ρ ∧
    Tendsto (fun n => KLattice q (N n) (L n)) atTop (𝓝 (K q ρ)) ∧
    Tendsto (fun n => lengthRatio q (N n) (L n)) atTop
      (𝓝 ((1-q) * a q ^ 2 * Real.exp (1-a q) * K q ρ)) := by
  sorry

theorem finite_scores {A : Type} [Fintype A] (E : Emissions A) {q ρ τ : ℝ}
    {L N : ℕ → ℕ} {e : ℕ → ℝ} (hq : Allowed q) (geo : Geometry L N ρ)
    (he : ∀ n, Admissible E (e n)) (ht : 0 ≤ τ)
    (cross : Tendsto (fun n => info (L n) (e n)) atTop (𝓝 τ))
    (μ : Measure Path) (brownian : standardBrownian μ) :
    jointLimit E L (fun n w =>
      (forward E q (e n) (N n) w, viterbi E q (e n) (N n) w - offset q (N n) (L n)))
      μ (fun z => (limitForward q ρ τ z, limitViterbi q ρ τ z)) := by
  sorry

theorem crossover_tails {q ρ τ : ℝ} (hq : Allowed q) (hρ : 0 < ρ) (ht : 0 < τ)
    (μ : Measure Path) (brownian : standardBrownian μ) :
    positiveTail μ (limitForward q ρ τ) ∧
    positiveTail μ (limitViterbi q ρ τ) ∧
    Tendsto (logTail μ (limitForward q ρ τ)) atTop (𝓝 (1 / (2*τ*forwardCap q ρ))) ∧
    Tendsto (logTail μ (limitViterbi q ρ τ)) atTop (𝓝 (1 / (2*τ*min 1 ρ))) := by
  sorry

theorem entropy_bounds {A : Type} [Fintype A] (E : Emissions A) {q e : ℝ}
    {N L : ℕ} (hq : Allowed q) (hN : 0 < N) (hL : 0 < L) (he : Admissible E e) :
    kl (altMass E q e N : Word A L → ℝ) (nullMass E) ≤ L * Real.log (1+e^2) ∧
    kl (nullMass E : Word A L → ℝ) (altMass E q e N) ≤ L * matchReverseKL E e := by
  sorry

theorem small_scores {A : Type} [Fintype A] (E : Emissions A) {q ρ : ℝ}
    {L N : ℕ → ℕ} {e : ℕ → ℝ} (hq : Allowed q) (geo : Geometry L N ρ)
    (he : ∀ n, Admissible E (e n)) (epos : ∀ n, 0 < e n)
    (small : Tendsto (fun n => info (L n) (e n)) atTop (𝓝 0))
    (μ : Measure Path) (brownian : standardBrownian μ) :
    jointLimit E L (fun n w =>
      (forward E q (e n) (N n) w / Real.sqrt (info (L n) (e n)),
        (viterbi E q (e n) (N n) w - offset q (N n) (L n) +
          min (N n) (L n) * Real.log (p q (L n))) / Real.sqrt (info (L n) (e n))))
      μ (fun z => (linearForward q ρ z, longest ρ z)) := by
  sorry

theorem small_limit_distributions {q ρ : ℝ} (hq : Allowed q) (hρ : 0 < ρ)
    (μ : Measure Path) (brownian : standardBrownian μ) :
    0 < variance q ρ ∧
    (∀ t : ℝ, (∫ z : Path, Complex.exp (Complex.I * ((t * linearForward q ρ z) : ℂ)) ∂μ)
        = (Real.exp (-(t^2) * variance q ρ / 2) : ℂ)) ∧
    (1 ≤ ρ → ∀ z : Path, longest ρ z = z 1 - z 0) ∧
    positiveTail μ (longest ρ) ∧
    Tendsto (logTail μ (longest ρ)) atTop (𝓝 (1 / (2*min 1 ρ))) := by
  sorry

theorem critical_information {A : Type} [Fintype A] (E : Emissions A) {q ρ τ : ℝ}
    {L N : ℕ → ℕ} {e : ℕ → ℝ} (hq : Allowed q) (geo : Geometry L N ρ)
    (he : ∀ n, Admissible E (e n)) (ht : 0 < τ)
    (cross : Tendsto (fun n => info (L n) (e n)) atTop (𝓝 τ))
    (μ : Measure Path) (brownian : standardBrownian μ) :
    let f := limitForward q ρ τ
    let forwardKL := ∫ z : Path, Real.exp (f z) * f z ∂μ
    let reverseKL := -(∫ z : Path, f z ∂μ)
    0 < forwardKL ∧ 0 < reverseKL ∧
    Tendsto (fun n => kl (altMass E q (e n) (N n) : Word A (L n) → ℝ) (nullMass E))
      atTop (𝓝 forwardKL) ∧
    Tendsto (fun n => kl (nullMass E : Word A (L n) → ℝ) (altMass E q (e n) (N n)))
      atTop (𝓝 reverseKL) := by
  sorry

theorem information_separation {A : Type} [Fintype A] (E : Emissions A) {q ρ : ℝ}
    {L N : ℕ → ℕ} {e : ℕ → ℝ} (hq : Allowed q) (geo : Geometry L N ρ)
    (he : ∀ n, Admissible E (e n)) (weak : Tendsto e atTop (𝓝 0))
    (large : Tendsto (fun n => info (L n) (e n)) atTop atTop) :
    Tendsto (fun n => tv (altMass E q (e n) (N n) : Word A (L n) → ℝ) (nullMass E))
      atTop (𝓝 1) ∧
    Tendsto (fun n => kl (altMass E q (e n) (N n) : Word A (L n) → ℝ) (nullMass E))
      atTop atTop ∧
    Tendsto (fun n => kl (nullMass E : Word A (L n) → ℝ) (altMass E q (e n) (N n)))
      atTop atTop := by
  sorry

theorem vanishing_information_iff {A : Type} [Fintype A] (E : Emissions A) {q ρ : ℝ}
    {L N : ℕ → ℕ} {e : ℕ → ℝ} (hq : Allowed q) (geo : Geometry L N ρ)
    (he : ∀ n, Admissible E (e n)) (weak : Tendsto e atTop (𝓝 0))
    (μ : Measure Path) (brownian : standardBrownian μ) :
    let small := Tendsto (fun n => info (L n) (e n)) atTop (𝓝 0)
    (Tendsto (fun n => kl (altMass E q (e n) (N n) : Word A (L n) → ℝ) (nullMass E))
      atTop (𝓝 0) ↔ small) ∧
    (Tendsto (fun n => kl (nullMass E : Word A (L n) → ℝ) (altMass E q (e n) (N n)))
      atTop (𝓝 0) ↔ small) := by
  sorry

end WeakLocalOddsChallenge
