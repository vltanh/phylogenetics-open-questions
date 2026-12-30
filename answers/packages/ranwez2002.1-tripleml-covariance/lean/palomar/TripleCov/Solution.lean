import TripleCov.Core

open scoped BigOperators Topology
open Filter
open TripleCov

namespace TripleCovChallenge

/-- The local implicit solution and its derivative on the ambient frequency space.
The paper restricts directions to total mass zero for the probability simplex. -/
theorem local_fit_derivative {X ι : Type*} [Fintype X] [Fintype ι]
    (s : X → (ι → ℝ) → (ι → ℝ)) (p : X → ℝ) (θ : ι → ℝ)
    (A Ainv : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (hSmooth : ∀ x, ContDiffAt ℝ 1 (s x) θ)
    (hRoot : meanScore s p θ = 0)
    (hDeriv : HasFDerivAt (meanScore s p) (-A) θ)
    (hLeft : ∀ u, Ainv (A u) = u) (hRight : ∀ u, A (Ainv u) = u) :
    ∃ (fit : (X → ℝ) → (ι → ℝ)) (D : (X → ℝ) →L[ℝ] (ι → ℝ)),
      fit p = θ ∧
      (∀ᶠ q in 𝓝 p, meanScore s q (fit q) = 0) ∧
      HasFDerivAt fit D p ∧
      ∀ a, D a = Ainv (weightedMean a (fun x => s x θ)) := by
  apply TripleCov.local_fit_derivative <;> assumption

/-- Block inversion gives the response recurrence. The block dimensions may differ. -/
theorem forward_response {X G : Type*} (K : G → Type*) [Fintype G] [LinearOrder G]
    [∀ g, Fintype (K g)] [∀ g, DecidableEq (K g)]
    (A Ainv : (g : G) → Matrix (K g) (K g) ℝ)
    (B : (g h : G) → Matrix (K g) (K h) ℝ)
    (s φ : X → (g : G) → K g → ℝ)
    (hLeft : ∀ g, Ainv g * A g = 1) (hRight : ∀ g, A g * Ainv g = 1) :
    (∀ x g, (A g).mulVec (φ x g) = forwardRhs K B s φ x g) ↔
      (∀ x g, φ x g = (Ainv g).mulVec (forwardRhs K B s φ x g)) := by
  apply TripleCov.forward_response <;> assumption

/-- The response is unique because each block only reads at smaller indices. -/
theorem forward_solution {X G : Type*} (K : G → Type*) [Fintype G] [LinearOrder G]
    [∀ g, Fintype (K g)]
    (Ainv : (g : G) → Matrix (K g) (K g) ℝ)
    (B : (g h : G) → Matrix (K g) (K h) ℝ)
    (s : X → (g : G) → K g → ℝ) :
    ∃! φ : X → (g : G) → K g → ℝ,
      ∀ x g, φ x g = (Ainv g).mulVec (forwardRhs K B s φ x g) := by
  apply TripleCov.forward_solution <;> assumption

/-- The chain rule converts the parameter response into a distance response. -/
theorem distance_derivative {X ι κ : Type*} [Fintype X] [Fintype ι] [Fintype κ]
    (fit : (X → ℝ) → (ι → ℝ)) (H : (ι → ℝ) → (κ → ℝ)) (p : X → ℝ)
    (D : (X → ℝ) →L[ℝ] (ι → ℝ)) (J : (ι → ℝ) →L[ℝ] (κ → ℝ))
    (φ : X → ι → ℝ) (hFit : HasFDerivAt fit D p)
    (hH : HasFDerivAt H J (fit p))
    (hResponse : ∀ a, D a = weightedMean a φ) :
    HasFDerivAt (H ∘ fit) (J.comp D) p ∧
      ∀ a, (J.comp D) a = weightedMean a (fun x => J (φ x)) := by
  apply TripleCov.distance_derivative <;> assumption

/-- Covariance can be computed after applying the desired distance contrasts. -/
theorem covariance_projection {X ι κ : Type*} [Fintype X] [Fintype ι]
    (p : X → ℝ) (ψ : X → ι → ℝ) (C : Matrix κ ι ℝ) :
    weightedCov p (fun x => C.mulVec (ψ x)) =
      C * weightedCov p ψ * C.transpose := by
  apply TripleCov.covariance_projection <;> assumption

/-- The Add quadratic is unchanged by an invertible change of contrast basis.
The inverses are explicit, with the transformed inverse written by congruence. -/
theorem add_basis_invariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Vinv R Rinv : Matrix ι ι ℝ) (z : ι → ℝ)
    (hLeft : Rinv * R = 1) :
    quad (Rinv.transpose * Vinv * Rinv) (R.mulVec z) = quad Vinv z := by
  apply TripleCov.add_basis_invariance <;> assumption

/-- The positivity combination is the unique minimum-variance unit-sum weight. -/
theorem positivity_optimal (V Vinv : Matrix (Fin 2) (Fin 2) ℝ)
    (hPos : posDef V) (hInv : V * Vinv = 1) :
    (∑ i, positiveWeight Vinv i) = 1 ∧
      quad V (positiveWeight Vinv) = (∑ i, (Vinv.mulVec ones) i)⁻¹ ∧
      ∀ u : Fin 2 → ℝ, (∑ i, u i) = 1 →
        quad V (positiveWeight Vinv) ≤ quad V u ∧
          (quad V (positiveWeight Vinv) = quad V u ↔ u = positiveWeight Vinv) := by
  apply TripleCov.positivity_optimal <;> assumption

end TripleCovChallenge
