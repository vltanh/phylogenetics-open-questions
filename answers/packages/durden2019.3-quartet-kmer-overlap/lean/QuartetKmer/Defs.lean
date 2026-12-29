module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

@[expose] public section

noncomputable section
namespace QuartetKmer

abbrev E := Fin 6 → ℝ
abbrev Mat := Matrix (Fin 6) (Fin 6) ℝ

def signal (s x : ℝ) : ℝ := 6*x/(1+s) + 9*x^2/(1+2*s)

def path12 (p : E) : E :=
  ![p 0*p 1, p 0*p 2*(1-p 4), p 0*p 3*(1-p 4),
    p 1*p 2*(1-p 4), p 1*p 3*(1-p 4), p 2*p 3]

def path14 (p : E) : E :=
  ![p 0*p 1*(1-p 4), p 0*p 2*(1-p 4), p 0*p 3,
    p 1*p 2, p 1*p 3*(1-p 4), p 2*p 3*(1-p 4)]

def chart12 (p : E) : E := fun i => signal (p 5) (path12 p i)
def chart14 (p : E) : E := fun i => signal (p 5) (path14 p i)

def star : E := ![1/5, 2/5, 3/5, 4/5, 0, 1]

def outerDomain : Set E := {p |
  0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1 ∧
  0 < p 2 ∧ p 2 < 1 ∧ 0 < p 3 ∧ p 3 < 1 ∧
  p 4 < 1 ∧ 0 < p 5}

def positiveDomain : Set E := outerDomain ∩ {p | 0 < p 4}

def normalizedDistance (z : E) : E := fun i => (15-z i)/16

def jac12 : Mat := ![![(174/125), (87/125), 0, 0, 0, (-83/625)],
  ![(279/125), 0, (93/125), 0, (-279/625), (-261/1250)],
  ![(396/125), 0, 0, (99/125), (-396/625), (-182/625)],
  ![0, (333/125), (222/125), 0, (-666/625), (-297/625)],
  ![0, (492/125), 0, (246/125), (-984/625), (-428/625)],
  ![0, 0, (588/125), (441/125), 0, (-738/625)]]

def jac14 : Mat := ![![(174/125), (87/125), 0, 0, (-174/625), (-83/625)],
  ![(279/125), 0, (93/125), 0, (-279/625), (-261/1250)],
  ![(396/125), 0, 0, (99/125), 0, (-182/625)],
  ![0, (333/125), (222/125), 0, 0, (-297/625)],
  ![0, (492/125), 0, (246/125), (-984/625), (-428/625)],
  ![0, 0, (588/125), (441/125), (-1764/625), (-738/625)]]

def inv12 : Mat := ![![(125/348), (21848315/552276), (-20407955/736368), (-18305345/1104552), (5475305/490912), 0],
  ![(125/174), (19702315/276138), (-18624455/368184), (-16507345/552276), (4996805/245456), 0],
  ![0, (10532005/103684), (-29681105/414736), (-26297195/622104), (23731615/829472), (125/1176)],
  ![0, (9993005/77763), (-28162105/311052), (-25292695/466578), (22825115/622104), (125/882)],
  ![(625/348), (-51250/12789), (23125/11368), (6875/5684), (-19375/17052), (625/3528)],
  ![0, (417175/529), (-1175675/2116), (-349525/1058), (946275/4232), 0]]

def inv14 : Mat := ![![(31381195/1256904), (-28934255/1885356), (125/792), 0, (-22196455/5027616), (18305345/7541424)],
  ![(31975105/704628), (-29912195/1056942), 0, (125/666), (-22258495/2818512), (18624455/4227768)],
  ![(29681105/469752), (-27766195/704628), 0, (125/444), (-21351995/1879008), (17865955/2818512)],
  ![(25292695/314226), (-24083255/471339), (125/198), 0, (-17889955/1256904), (15236345/1885356)],
  ![(30625/43956), (-51250/32967), (625/792), (625/1332), (-19375/43956), (18125/263736)],
  ![(1556975/3174), (-1456525/4761), 0, 0, (-1101275/12696), (921475/19044)]]

def inward12 : E := ![0, 0, 0, 0, 1, 0]

def observationDirection : E := ![0, (-279/625), (-396/625), (-666/625), (-984/625), 0]

def inward14 : E := ![(179392381/13092750), (182519659/7339875), (172150409/4893250), (293395262/6546375), (1421/3663), (3612182/13225)]

end QuartetKmer

end

noncomputable section
open scoped BigOperators
namespace QuartetKmer

def merCoefficient (k j : ℕ) : ℝ := (k.choose (j+1) : ℝ) * 3^(j+1)

def merSignal (k : ℕ) (s x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, merCoefficient k j * x^(j+1) / (1 + (j+1 : ℝ)*s)

def merChart12 (k : ℕ) (p : E) : E := fun i => merSignal k (p 5) (path12 p i)
def merChart14 (k : ℕ) (p : E) : E := fun i => merSignal k (p 5) (path14 p i)

def merNormalizedDistance (k : ℕ) (z : E) : E :=
  fun i => ((4 : ℝ)^k - 1 - z i) / (4 : ℝ)^k

def starAt (e : ℝ) : E := ![e, 2*e, 3*e, 4*e, 0, 1]
def starProducts (e : ℝ) : E := ![2*e^2, 3*e^2, 4*e^2, 6*e^2, 8*e^2, 12*e^2]

/-- The x derivative of the signal at population coordinate s=1. -/
def slopeX (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (merCoefficient k j * (j+1 : ℝ) / (j+2 : ℝ)) * x^j

/-- The s derivative at s=1 after cancelling its common factor x. -/
def slopeS (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k,
    (-(merCoefficient k j * (j+1 : ℝ)) / (j+2 : ℝ)^2) * x^j

/-- Removable extension at x=0 of (partial_s F)/(x partial_x F). -/
def populationRatio (k : ℕ) (x : ℝ) : ℝ := slopeS k x / slopeX k x

def populationVector (k : ℕ) (e : ℝ) : E :=
  fun i => populationRatio k (starProducts e i)

def quotientA (y : E) : ℝ := y 0 + y 5 - y 1 - y 4
def quotientB (y : E) : ℝ := y 0 + y 5 - y 2 - y 3

def normalMatrix12 (w : E) : Mat :=
  ![![1,1,0,0,0,w 0], ![1,0,1,0,-1,w 1], ![1,0,0,1,-1,w 2],
    ![0,1,1,0,-1,w 3], ![0,1,0,1,-1,w 4], ![0,0,1,1,0,w 5]]

def normalMatrix14 (w : E) : Mat :=
  ![![1,1,0,0,-1,w 0], ![1,0,1,0,-1,w 1], ![1,0,0,1,0,w 2],
    ![0,1,1,0,0,w 3], ![0,1,0,1,-1,w 4], ![0,0,1,1,-1,w 5]]

def normal12 (w : E) : E →ₗ[ℝ] E := Matrix.toLin' (normalMatrix12 w)
def normal14 (w : E) : E →ₗ[ℝ] E := Matrix.toLin' (normalMatrix14 w)

def normalInward : E := ![0,-1,-1,-1,-1,0]

/-- Conversion from fidelity-coordinate tangents to relative pendant tangents. -/
def relativeScale (e : ℝ) : E →ₗ[ℝ] E :=
  Matrix.toLin' (Matrix.diagonal ![e⁻¹, (2*e)⁻¹, (3*e)⁻¹, (4*e)⁻¹, 1, 1])

/-- Positive row scaling in the observation Jacobian. -/
def observationScale (k : ℕ) (e : ℝ) : E →ₗ[ℝ] E :=
  Matrix.toLin' (Matrix.diagonal (fun i =>
    starProducts e i * slopeX k (starProducts e i)))

def merJacobian12 (k : ℕ) (e : ℝ) : E →ₗ[ℝ] E :=
  (observationScale k e).comp ((normal12 (populationVector k e)).comp (relativeScale e))

def merJacobian14 (k : ℕ) (e : ℝ) : E →ₗ[ℝ] E :=
  (observationScale k e).comp ((normal14 (populationVector k e)).comp (relativeScale e))

def starPoint (s e : ℝ) : E := ![e, 2*e, 3*e, 4*e, 0, s]

/-- The x derivative of the signal at population coordinate s. -/
def slopeXAt (s : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (merCoefficient k j * (j+1 : ℝ) / (1 + (j+1 : ℝ)*s)) * x^j

/-- The s derivative at population s after cancelling its common factor x. -/
def slopeSAt (s : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k,
    (-(merCoefficient k j * (j+1 : ℝ)) / (1 + (j+1 : ℝ)*s)^2) * x^j

/-- Removable extension at x=0 of (partial_s F)/(x partial_x F). -/
def populationRatioAt (s : ℝ) (k : ℕ) (x : ℝ) : ℝ := slopeSAt s k x / slopeXAt s k x

def populationVectorAt (s : ℝ) (k : ℕ) (e : ℝ) : E :=
  fun i => populationRatioAt s k (starProducts e i)

/-- Positive row scaling in the observation Jacobian. -/
def observationScaleAt (s : ℝ) (k : ℕ) (e : ℝ) : E →ₗ[ℝ] E :=
  Matrix.toLin' (Matrix.diagonal (fun i =>
    starProducts e i * slopeXAt s k (starProducts e i)))

def merJacobian12At (s : ℝ) (k : ℕ) (e : ℝ) : E →ₗ[ℝ] E :=
  (observationScaleAt s k e).comp ((normal12 (populationVectorAt s k e)).comp (relativeScale e))

def merJacobian14At (s : ℝ) (k : ℕ) (e : ℝ) : E →ₗ[ℝ] E :=
  (observationScaleAt s k e).comp ((normal14 (populationVectorAt s k e)).comp (relativeScale e))

/-- Small pendant fidelities and internal defect near the population cut s. -/
def thinBox (s δ η : ℝ) : Set E :=
  {p | p 0 < η ∧ p 1 < η ∧ p 2 < η ∧ p 3 < η ∧ p 4 < η ∧ |p 5 - s| < δ}

def narrowDomain (s δ η : ℝ) (up : Bool) : Set E :=
  {p | p ∈ positiveDomain ∧ p ∈ thinBox s δ η ∧
    (if up then s < p 5 else p 5 < s)}

def expectedDistance (k m : ℕ) (z : E) : E :=
  (2 * ((m : ℝ) - k + 1)) • merNormalizedDistance k z

/-- Source coordinates are the five branch fidelities and θ. -/
def sourceDomain : Set E :=
  {a | 0 < a 0 ∧ a 0 ≤ 1 ∧ 0 < a 1 ∧ a 1 ≤ 1 ∧
    0 < a 2 ∧ a 2 ≤ 1 ∧ 0 < a 3 ∧ a 3 ≤ 1 ∧
    0 < a 4 ∧ a 4 ≤ 1 ∧ 0 < a 5}

def sourcePath12 (a : E) : E :=
  ![a 0*a 1, a 0*a 2*a 4, a 0*a 3*a 4, a 1*a 2*a 4, a 1*a 3*a 4, a 2*a 3]

def sourcePath14 (a : E) : E :=
  ![a 0*a 1*a 4, a 0*a 2*a 4, a 0*a 3, a 1*a 2, a 1*a 3*a 4, a 2*a 3*a 4]

def sourceDistances (k m : ℕ) (path : E → E) (a : E) : E :=
  fun i => 2 * ((m : ℝ) - k + 1) * (1 - 1 / (4 : ℝ)^k *
    ∑ j ∈ Finset.range (k+1),
      (k.choose j : ℝ) * 3^j * (path a i)^j / (1 + 8*(j : ℝ)*a 5/3))

def sourceImage (k m : ℕ) (path : E → E) : Set E :=
  sourceDistances k m path '' sourceDomain

/-- Dimension by coordinate projections with nonempty interior. -/
def coordinateDimension (X : Set E) : ℕ :=
  sSup {d : ℕ | ∃ f : Fin d → Fin 6, Function.Injective f ∧
    (interior ((fun y : E => fun i => y (f i)) '' X)).Nonempty}

end QuartetKmer

end
