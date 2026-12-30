module

public import Mathlib

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace RateThreshold

abbrev Base := Fin 4

/-- JC transition kernel, parameterized by its nontrivial eigenvalue. -/
def kernel (x : ℝ) (a b : Base) : ℝ :=
  if a = b then (1 + 3 * x) / 4 else (1 - x) / 4

/-- Literal quartet `01|23`, uniform root at the left internal vertex. -/
def joint (x₀ x₁ x₂ x₃ y : ℝ) (a b c d : Base) : ℝ :=
  ∑ u : Base, ∑ v : Base,
    (1 / 4 : ℝ) * kernel x₀ u a * kernel x₁ u b * kernel y u v *
      kernel x₂ v c * kernel x₃ v d

def rawTrue (x y : ℝ) : ℝ :=
  ∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x x x y a a b b

def rawFalse (x y : ℝ) : ℝ :=
  ∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x x x y a b a b

def rawFalseOther (x y : ℝ) : ℝ :=
  ∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x x x y a b b a

/-- The triplet event `X₀ ≠ X₂ = X₃`; the unobserved pendant is marginalized. -/
def tripletSame (x y : ℝ) : ℝ :=
  ∑ a : Base, ∑ b : Base, if a = b then 0 else
    ∑ u : Base, ∑ v : Base,
      (1 / 4 : ℝ) * kernel x u a * kernel y u v * kernel x v b * kernel x v b

/-- The triplet event `X₀ ≠ X₁ = X₂`. -/
def tripletCross (x y : ℝ) : ℝ :=
  ∑ a : Base, ∑ b : Base, if a = b then 0 else
    ∑ u : Base, ∑ v : Base,
      (1 / 4 : ℝ) * kernel x u a * kernel x u b * kernel y u v * kernel x v b

def trueWeight (x y : ℝ) : ℝ :=
  3 * (1 + 6*x^2 + 9*x^4 - 4*x^2*y - 8*x^3*y - 4*x^4*y) / 64

def falseWeight (x y : ℝ) : ℝ :=
  3 * (1-x)^2 * (4*x^2*y + (x+1)^2) / 64

def pendantWeight (x y : ℝ) : ℝ :=
  3 * (1-x^2) * ((4*y+1)*x^2 + 3) / 64

/-- The source's unfiltered trivial full-split weight. Both cross pairs agree. -/
def rawPendant (x y : ℝ) : ℝ :=
  min (tripletSame x y - rawTrue x y) (tripletCross x y - rawFalse x y)

/-- Relabel the quartet so the first position is a prescribed original leaf.
The four rows use automorphisms of `01|23`. -/
def relabeledJoint (i : Fin 4) (x y : ℝ) (a b c d : Base) : ℝ :=
  ![joint x x x x y a b c d, joint x x x x y b a c d,
    joint x x x x y c d a b, joint x x x x y c d b a] i

def actualPendant (i : Fin 4) (x y : ℝ) : ℝ :=
  let same := ∑ a : Base, ∑ b : Base, if a = b then 0 else
    (∑ d : Base, relabeledJoint i x y a d b b) - relabeledJoint i x y a a b b
  let cross₁ := ∑ a : Base, ∑ b : Base, if a = b then 0 else
    (∑ d : Base, relabeledJoint i x y a b b d) - relabeledJoint i x y a b b a
  let cross₂ := ∑ a : Base, ∑ b : Base, if a = b then 0 else
    (∑ d : Base, relabeledJoint i x y a b d b) - relabeledJoint i x y a b a b
  min same (min cross₁ cross₂)

def actualMeanPendant (x y : ℝ) : ℝ := (∑ i : Fin 4, actualPendant i x y)/4

/-- Retaining equality is the convention in Yang et al.: only smaller weights are removed. -/
def Correct (p f d θ : ℝ) : Prop := f < θ*d ∧ θ*d ≤ p

/-- The common rate absorbs the usual JC factor `4/3`. -/
def fidelity (r t : ℝ) : ℝ := Real.exp (-(r*t))

def RateUniform (t s θ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r →
    Correct (trueWeight (fidelity r t) (fidelity r s))
      (falseWeight (fidelity r t) (fidelity r s))
      (pendantWeight (fidelity r t) (fidelity r s)) θ



/-- Literal JC quartet with two equal pendants in each true cherry. -/
def balancedTrue (x z y : ℝ) : ℝ :=
  3*(1+3*x^2+3*z^2+9*x^2*z^2-4*x*z*y*(x+1)*(z+1))/64

def balancedFalse (x z y : ℝ) : ℝ :=
  3*(1-x)*(1-z)*(4*x*z*y+(x+1)*(z+1))/64

/-- A cross-pair trivial-weight candidate at a leaf of the x cherry. -/
def balancedCross (x z y : ℝ) : ℝ :=
  3*(1-x)*(4*x*z*y*(z+1)+(x+1)*(z^2+3))/64

/-- Its same-cherry competitor, before taking the actual minimum. -/
def balancedSame (x z y : ℝ) : ℝ :=
  balancedCross x z y + 3*z*(1-x)*(z*(x+1)-x*y*(z+1))/8

def balancedPendant (x z y : ℝ) : ℝ :=
  min (balancedCross x z y) (balancedSame x z y)

def balancedMean (x z y : ℝ) : ℝ :=
  (balancedPendant x z y + balancedPendant z x y)/2

def balancedCrossMean (x z y : ℝ) : ℝ :=
  (balancedCross x z y + balancedCross z x y)/2

def balancedRelabeledJoint (i : Fin 4) (x z y : ℝ) (a b c d : Base) : ℝ :=
  ![joint x x z z y a b c d, joint x x z z y b a c d,
    joint x x z z y c d a b, joint x x z z y c d b a] i

def balancedActualPendant (i : Fin 4) (x z y : ℝ) : ℝ :=
  let same := ∑ a : Base, ∑ b : Base, if a = b then 0 else
    (∑ d : Base, balancedRelabeledJoint i x z y a d b b) -
      balancedRelabeledJoint i x z y a a b b
  let cross₁ := ∑ a : Base, ∑ b : Base, if a = b then 0 else
    (∑ d : Base, balancedRelabeledJoint i x z y a b b d) -
      balancedRelabeledJoint i x z y a b b a
  let cross₂ := ∑ a : Base, ∑ b : Base, if a = b then 0 else
    (∑ d : Base, balancedRelabeledJoint i x z y a b d b) -
      balancedRelabeledJoint i x z y a b a b
  min same (min cross₁ cross₂)

def balancedActualMean (x z y : ℝ) : ℝ :=
  (∑ i : Fin 4, balancedActualPendant i x z y)/4

def BalancedRateUniform (a b s θ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r →
    Correct (balancedTrue (fidelity r a) (fidelity r b) (fidelity r s))
      (balancedFalse (fidelity r a) (fidelity r b) (fidelity r s))
      (balancedMean (fidelity r a) (fidelity r b) (fidelity r s)) θ


/-- The source normalizer after mixing the candidate weights, before taking minima. -/
def balancedMixtureMean {ι : Type*} (I : Finset ι) (w x z y : ι → ℝ) : ℝ :=
  (min (∑ i ∈ I, w i * balancedCross (x i) (z i) (y i))
      (∑ i ∈ I, w i * balancedSame (x i) (z i) (y i)) +
    min (∑ i ∈ I, w i * balancedCross (z i) (x i) (y i))
      (∑ i ∈ I, w i * balancedSame (z i) (x i) (y i)))/2

end RateThreshold
