module

public import PairedMarkers.KernelDefs

@[expose] public section
noncomputable section
namespace PairedMarkers

def hit {A : Type} [Fintype A] (P : Matrix A A ℝ) (T : A → Prop) (b : ℝ) :
    ℕ → A → ℝ
  | 0, _ => 0
  | k+1, x => by
    classical
    exact if T x then b else ∑ y, P x y * hit P T b k y

def separateMoment (c a b : ℝ) := c^2 / ((c+a)*(c+b))

def effectiveRate (c a b r : ℝ) :=
  3*c+a+b + r * ((2*c+a+b)/(6*c+a+b))

def attenuation (c a b r : ℝ) :=
  c+a+b + 2*r*(1 - c / effectiveRate c a b r)

def agreementCov (c a b r : ℝ) :=
  (c*a*b / ((c+a)*(c+b))) / (4 * attenuation c a b r)

def JointMoments (c a b r x y z : ℝ) : Prop :=
  (c + 2*r + a + b)*x = c + 2*r*y ∧
  (3*c + r + a + b)*y = c*(x + c/(c+a) + c/(c+b)) + r*z ∧
  (6*c + a + b)*z = c*(4*y + c/(c+a) + c/(c+b))

end PairedMarkers
