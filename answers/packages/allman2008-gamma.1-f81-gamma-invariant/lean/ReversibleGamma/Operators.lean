module

public import ReversibleGamma.Spectra

@[expose] public noncomputable section

namespace ReversibleGamma

/-- A complete real orthonormal basis for the stationary inner product.
The application uses an eigenbasis containing the constant mode. -/
structure Modes {Ω I : Type*} [Fintype Ω] [Fintype I]
    (π : Ω → ℝ) (U : I → Ω → ℝ) : Prop where
  unit : ∀ i, weight π (U i) (U i) = 1
  perp : ∀ i j, i ≠ j → weight π (U i) (U j) = 0
  expand : ∀ (f : Ω → ℝ) (x : Ω), ∑ i, weight π (U i) f * U i x = f x

/-- Spectral action on functions at the states. With decay eigenvalues this is
the negative generator, and with their exponentials it is the transition operator. -/
def action {Ω I : Type*} [Fintype Ω] [Fintype I]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ) (f : Ω → ℝ) (x : Ω) :=
  ∑ i, v i * weight π (U i) f * U i x

def meanDiagonal {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (π : Ω → ℝ) (G : (Ω → ℝ) → Ω → ℝ) :=
  ∑ x, π x * G (fun y => if y = x then 1 else 0) x

def pairTransition {Ω I : Type*} [Fintype Ω] [Fintype I]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ) (r : Rates) (d : ℝ) :=
  action π U (fun i => survival r.p r.shape (d * v i))

/-- Condition at one end of the internal edge and propagate functions from the leaves. -/
def prune {Ω I : Type*} [Fintype Ω] [Fintype I]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ) (g : Geometry)
    (f₁ f₂ f₃ f₄ : Ω → ℝ) (z : ℝ) :=
  let P := fun t => action π U (fun i => Real.exp (-(t*v i*z)))
  weight π (P g.a f₁ * P g.b f₂) (P g.e (P g.c f₃ * P g.d f₄))

open MeasureTheory ProbabilityTheory Set

def average (r : Rates) (f : ℝ → ℝ) :=
  r.p * f 0 + (1-r.p) * (∫ z : ℝ in Ioi 0, gammaPDFReal r.shape 1 z * f z)

end ReversibleGamma
