module

public import CalibratedAges.Core

public section

open scoped BigOperators Topology Matrix.Norms.Operator
open Filter NormedSpace CalibratedAges

namespace CalibratedAgesChallenge

variable {n : Type} [Fintype n] [DecidableEq n]

theorem determinant_exponential (Q : Matrix n n ℝ) (t : ℝ) :
    (exp (t • Q)).det = Real.exp (t * Q.trace) := by
  exact CalibratedAges.determinant_exponential Q t

theorem pair_determinant (π : n → ℝ) (P : Matrix n n ℝ) :
    (pairJoint π P).det = (∏ i, π i) * P.det ^ 2 := by
  exact CalibratedAges.pair_determinant π P

theorem pair_marginals (π : n → ℝ) (P : Matrix n n ℝ) (h : stationaryKernel π P) :
    (∀ i, rowMass (pairJoint π P) i = π i) ∧
      (∀ i, colMass (pairJoint π P) i = π i) := by
  exact CalibratedAges.pair_marginals π P h

theorem distance_margin_ratio (J : Matrix n n ℝ)
    (hd : 0 < J.det) (hr : ∀ i, 0 < rowMass J i) (hc : ∀ j, 0 < colMass J j) :
    pairDistance J =
      Real.log (((∏ i, rowMass J i) * ∏ j, colMass J j) / J.det ^ 2) / 8 := by
  exact CalibratedAges.distance_margin_ratio J hd hr hc

theorem clock_distance_formula (π : n → ℝ) (Q : Matrix n n ℝ) (age : ℝ)
    (hπ : ∀ i, 0 < π i) (stationary : stationaryKernel π (substitutionKernel Q age)) :
    clockDistance π Q age = -(age * Q.trace) / 2 := by
  exact CalibratedAges.clock_distance_formula π Q age hπ stationary

theorem mean_equal_distance {P : Type} (pairs : Finset P) (hpair : pairs.Nonempty)
    (D : P → ℝ) (d : ℝ) (h : ∀ p ∈ pairs, D p = d) : meanDistance pairs D = d := by
  exact CalibratedAges.mean_equal_distance pairs hpair D d h

theorem calibrated_clock_age (π : n → ℝ) (Q : Matrix n n ℝ) (age referenceAge : ℝ)
    (hπ : ∀ i, 0 < π i) (hq : Q.trace < 0) (h₀ : 0 < referenceAge)
    (h : stationaryKernel π (substitutionKernel Q age))
    (hRef : stationaryKernel π (substitutionKernel Q referenceAge)) :
    0 < clockDistance π Q referenceAge ∧
      datedAge referenceAge (clockDistance π Q age) (clockDistance π Q referenceAge) = age := by
  exact CalibratedAges.calibrated_clock_age π Q age referenceAge hπ hq h₀ h hRef

theorem common_exit_distance (π : Fin 4 → ℝ) (rate age : ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (zeroDiagonal : ∀ i, R i i = 0)
    (hπ : ∀ i, 0 < π i)
    (stationary : stationaryKernel π (substitutionKernel (rate • (R - 1)) age)) :
    clockDistance π (rate • (R - 1)) age = 2 * rate * age := by
  exact CalibratedAges.common_exit_distance π rate age R zeroDiagonal hπ stationary

theorem directional_log_distance (J H : Matrix n n ℝ)
    (hd : 0 < J.det) (hr : ∀ i, 0 < rowMass J i) (hc : ∀ j, 0 < colMass J j) :
    HasDerivAt (fun t : ℝ => pairDistance (J + t • H))
      (-(J⁻¹ * H).trace / 4 + ((∑ i, rowMass H i / rowMass J i) +
        ∑ j, colMass H j / colMass J j) / 8) 0 := by
  exact CalibratedAges.directional_log_distance J H hd hr hc

theorem cell_log_distance (J : Matrix n n ℝ) (a b : n)
    (hd : 0 < J.det) (hr : ∀ i, 0 < rowMass J i) (hc : ∀ j, 0 < colMass J j) :
    HasDerivAt (fun t : ℝ => pairDistance (J + t • Matrix.single a b 1))
      (-(J⁻¹ b a) / 4 + (1 / rowMass J a + 1 / colMass J b) / 8) 0 := by
  exact CalibratedAges.cell_log_distance J a b hd hr hc

theorem date_ratio_derivative (referenceAge : ℝ) {f g : ℝ → ℝ} {df dg x : ℝ}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) (h : g x ≠ 0) :
    HasDerivAt (fun t : ℝ => datedAge referenceAge (f t) (g t))
      (referenceAge * ((df - f x / g x * dg) / g x)) x := by
  exact CalibratedAges.date_ratio_derivative referenceAge hf hg h

theorem calibrated_clock_tendsto {ι : Type} {l : Filter ι}
    (π : n → ℝ) (Q : Matrix n n ℝ) (age referenceAge : ℝ)
    (hπ : ∀ i, 0 < π i) (hq : Q.trace < 0) (h₀ : 0 < referenceAge)
    (stationary : stationaryKernel π (substitutionKernel Q age))
    (stationaryRef : stationaryKernel π (substitutionKernel Q referenceAge))
    (f g : ι → Matrix n n ℝ)
    (hf : Tendsto f l (𝓝 (pairJoint π (substitutionKernel Q age))))
    (hg : Tendsto g l (𝓝 (pairJoint π (substitutionKernel Q referenceAge)))) :
    Tendsto (fun i => datedAge referenceAge (pairDistance (f i)) (pairDistance (g i))) l (𝓝 age) := by
  exact CalibratedAges.calibrated_clock_tendsto π Q age referenceAge hπ hq h₀ stationary stationaryRef f g hf hg

end CalibratedAgesChallenge
