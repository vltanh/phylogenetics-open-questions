module

public import ReversibleTriples.Main

@[expose] public section

noncomputable section
namespace ReversibleTriplesChallenge
open ReversibleTriples MeasureTheory
open scoped BigOperators

/-- Lemma 2.1(a). Same statement as the independent Challenge. -/
theorem integral_laplaceWindow (z h : ℝ) :
    (∫ u in (0 : ℝ)..h, Real.exp (-z * u)) = laplaceWindow z h := by
  exact ReversibleTriples.integral_laplaceWindow z h

/-- Lemma 2.1(b). Same statement as the independent Challenge. -/
theorem continuous_laplaceWindow :
    Continuous (fun p : ℝ × ℝ => laplaceWindow p.1 p.2) := by
  exact ReversibleTriples.continuous_laplaceWindow

/-- Lemma 2.1(c). Same statement as the independent Challenge. -/
theorem laplaceWindow_nonneg {z h : ℝ} (hh : 0 ≤ h) :
    0 ≤ laplaceWindow z h := by
  exact ReversibleTriples.laplaceWindow_nonneg hh

/-- Lemma 2.1(d). Same statement as the independent Challenge. -/
theorem decayBridge_eq (u v h : ℝ) :
    decayBridge u v h = Real.exp (-v * h) * laplaceWindow (u - v) h := by
  exact ReversibleTriples.decayBridge_eq u v h

/-- Lemma 2.1(e). Same statement as the independent Challenge. -/
theorem decayBridge_symm (u v h : ℝ) : decayBridge u v h = decayBridge v u h := by
  exact ReversibleTriples.decayBridge_symm u v h

/-- Lemma 2.1(f). Same statement as the independent Challenge. -/
theorem decayBridge_nonneg (u v : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ decayBridge u v h := by
  exact ReversibleTriples.decayBridge_nonneg u v hh

/-- Lemma 2.2 (finite-kernel identity). Same statement as the independent Challenge. -/
theorem geneMoment_factor {S : Type*} [Fintype S]
    (π f g k : S → ℝ) (K A B C : S → S → ℝ) (ea eb ec ee : ℝ)
    (balance : ∀ u v, π u * K u v = π v * K v u)
    (hA : ∀ u, kernelAction A f u = ea * f u)
    (hB : ∀ u, kernelAction B g u = eb * g u)
    (hC : ∀ u, kernelAction C k u = ec * k u)
    (hK : ∀ u, kernelAction K k u = ee * k u) :
    geneMoment π K A B C f g k =
      ea * eb * ec * ee * tripleCoefficient π f g k := by
  exact ReversibleTriples.geneMoment_factor π f g k K A B C ea eb ec ee balance hA hB hC hK

/-- Lemma 2.2 (spectral specialization). Same statement as the independent Challenge. -/
theorem geneMoment_spectral {S : Type*} [Fintype S]
    (π f g k : S → ℝ) (K A B C : S → S → ℝ) (α β γ ε x y z : ℝ)
    (balance : ∀ u v, π u * K u v = π v * K v u)
    (hA : ∀ u, kernelAction A f u = Real.exp (-x * α) * f u)
    (hB : ∀ u, kernelAction B g u = Real.exp (-y * β) * g u)
    (hC : ∀ u, kernelAction C k u = Real.exp (-z * γ) * k u)
    (hK : ∀ u, kernelAction K k u = Real.exp (-z * ε) * k u) :
    geneMoment π K A B C f g k =
      tripleCoefficient π f g k * Real.exp (-(x * α + y * β + z * (γ + ε))) := by
  exact ReversibleTriples.geneMoment_spectral π f g k K A B C α β γ ε x y z balance hA hB hC hK

/-- Theorem 3.1. Same statement as the independent Challenge. -/
theorem historyMoment_closed (c a b h r t A B C x y z : ℝ)
    (hx : 0 < b + 2 * t * x) (hy : 0 < b + 2 * t * y)
    (hz : 0 < b + 2 * t * z) (hL : 0 < 3 * b + t * (x + y + z)) :
    historyMoment c a b h r t A B C x y z =
      closedMoment c a b h r t A B C x y z := by
  exact ReversibleTriples.historyMoment_closed c a b h r t A B C x y z hx hy hz hL

/-- Theorem 3.1 (physical-domain corollary). Same statement as the independent Challenge. -/
theorem historyMoment_closed_nonneg (c a h r A B C : ℝ) {b t x y z : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    historyMoment c a b h r t A B C x y z =
      closedMoment c a b h r t A B C x y z := by
  exact ReversibleTriples.historyMoment_closed_nonneg c a h r A B C hb ht hx hy hz

/-- Theorem 3.2. Same statement as the independent Challenge. -/
theorem triple_inversion {S I : Type*} [Fintype S] [Fintype I] [DecidableEq S]
    (φ ψ : I → S → ℝ)
    (complete : ∀ x y, (∑ i, ψ i x * φ i y) = if x = y then 1 else 0)
    (p : S → S → S → ℝ) (a b c : S) :
    synthesiseTriple ψ (analyseTriple φ p) a b c = p a b c := by
  exact ReversibleTriples.triple_inversion φ ψ complete p a b c

/-- Corollary 3.3. Same statement as the independent Challenge. -/
theorem clock_formula (c a b s h x y z : ℝ) :
    closedMoment c a b h 1 1 s s (s + h) x y z =
      c * Real.exp (-(x + y + z) * s) *
        (a * rootResponse b 1 z * Real.exp (-2 * z * h) *
            laplaceWindow (a + x + y - z) h +
          Real.exp (-(a + x + y + z) * h) *
            (b / (3 * b + x + y + z)) *
            (rootResponse b 1 x + rootResponse b 1 y + rootResponse b 1 z)) := by
  exact ReversibleTriples.clock_formula c a b s h x y z

/-- Corollary 3.4. Same statement as the independent Challenge. -/
theorem zero_mode (a b h r t A B C : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    closedMoment 1 a b h r t A B C 0 0 0 = 1 := by
  exact ReversibleTriples.zero_mode a b h r t A B C ha hb

/-- Corollary 3.5. Same statement as the independent Challenge. -/
theorem cherry_symmetry (c a b h r t A B C x y z : ℝ) :
    closedMoment c a b h r t A B C x y z =
      closedMoment c a b h r t B A C y x z := by
  exact ReversibleTriples.cherry_symmetry c a b h r t A B C x y z

/-- Corollary 3.6. Same statement as the independent Challenge. -/
theorem finite_mixture_closed {I : Type*} [Fintype I]
    (w c a b h r t A B C x y z : I → ℝ)
    (hx : ∀ i, 0 < b i + 2 * t i * x i)
    (hy : ∀ i, 0 < b i + 2 * t i * y i)
    (hz : ∀ i, 0 < b i + 2 * t i * z i)
    (hL : ∀ i, 0 < 3 * b i + t i * (x i + y i + z i)) :
    (∑ i, w i * historyMoment (c i) (a i) (b i) (h i) (r i) (t i)
      (A i) (B i) (C i) (x i) (y i) (z i)) =
    ∑ i, w i * closedMoment (c i) (a i) (b i) (h i) (r i) (t i)
      (A i) (B i) (C i) (x i) (y i) (z i) := by
  exact ReversibleTriples.finite_mixture_closed w c a b h r t A B C x y z hx hy hz hL

end ReversibleTriplesChallenge
end
