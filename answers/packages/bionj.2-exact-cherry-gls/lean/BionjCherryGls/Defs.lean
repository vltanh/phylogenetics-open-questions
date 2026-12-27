module

public import Mathlib

@[expose] public section

noncomputable section

open scoped BigOperators

namespace BionjCherryGlsChallenge

def overlap {Obs Edge : Type} [DecidableEq Edge] (paths : Obs → Finset Edge)
    (rho : Edge → ℝ) : Matrix Obs Obs ℝ :=
  fun x y => (∏ e ∈ paths x ∩ paths y, rho e) - 1

def pathDesign {Obs Edge : Type} [DecidableEq Edge] (paths : Obs → Finset Edge) :
    Matrix Obs Edge ℝ :=
  fun p e => if e ∈ paths p then 1 else 0

def distinguishes {Obs Edge : Type} [DecidableEq Edge] (paths : Obs → Finset Edge) : Prop :=
  ∀ p, ∃ support : Finset Edge, support.Nonempty ∧ support ⊆ paths p ∧
    ∀ q, q ≠ p → ¬ support ⊆ paths q

def bilinear {Obs : Type} [Fintype Obs] (C : Matrix Obs Obs ℝ)
    (left right : Obs → ℝ) : ℝ :=
  ∑ p, ∑ q, left p * C p q * right q

def psd {Obs : Type} [Fintype Obs] (C : Matrix Obs Obs ℝ) : Prop :=
  ∀ v : Obs → ℝ, 0 ≤ bilinear C v v

def pd {Obs : Type} [Fintype Obs] (C : Matrix Obs Obs ℝ) : Prop :=
  ∀ v : Obs → ℝ, v ≠ 0 → 0 < bilinear C v v

def weightsBlue {Obs : Type} [Fintype Obs] (C : Matrix Obs Obs ℝ)
    (w : Obs → ℝ) : Prop :=
  (∑ p, w p) = 1 ∧
    ∀ v : Obs → ℝ, (∑ p, v p) = 1 → bilinear C w w ≤ bilinear C v v

def isBlue {Obs Param : Type} [Fintype Obs] [Fintype Param] [DecidableEq Param]
    (X : Matrix Obs Param ℝ) (C : Matrix Obs Obs ℝ) (F : Matrix Param Obs ℝ) : Prop :=
  F * X = 1 ∧ ∀ G : Matrix Param Obs ℝ, G * X = 1 →
    psd (G * C * G.transpose - F * C * F.transpose)

inductive CherryPair (OtherLeaf RemotePair : Type) where
  | between
  | onLeft (k : OtherLeaf)
  | onRight (k : OtherLeaf)
  | outside (p : RemotePair)
  deriving DecidableEq, Fintype

inductive CherryEdge (E : Type) where
  | left
  | right
  | outside (e : E)
  deriving DecidableEq

def cherryPath {K P E : Type} [DecidableEq E] (toward : K → Finset E)
    (remote : P → Finset E) : CherryPair K P → Finset (CherryEdge E)
  | .between => {CherryEdge.left, CherryEdge.right}
  | .onLeft k => insert .left ((toward k).image CherryEdge.outside)
  | .onRight k => insert .right ((toward k).image CherryEdge.outside)
  | .outside p => (remote p).image CherryEdge.outside

def cherryRho {E : Type} (qLeft qRight : ℝ) (rho : E → ℝ) : CherryEdge E → ℝ
  | .left => 1 + qLeft
  | .right => 1 + qRight
  | .outside e => rho e

def mix (qLeft qRight : ℝ) : ℝ := qRight / (qLeft + qRight)

def addedVariance (qLeft qRight : ℝ) : ℝ := qLeft * qRight / (qLeft + qRight)

def pointWeights {Obs : Type} [DecidableEq Obs] (p : Obs) : Obs → ℝ :=
  fun q => if q = p then 1 else 0

def pairSumWeights {K P : Type} [DecidableEq K] [DecidableEq P] : CherryPair K P → ℝ :=
  pointWeights .between

def contrastWeights {K P : Type} [DecidableEq K] [DecidableEq P]
    (k : K) : CherryPair K P → ℝ :=
  pointWeights (.onLeft k) - pointWeights (.onRight k)

def mergedWeights {K P : Type} [DecidableEq K] [DecidableEq P]
    (a : ℝ) (k : K) : CherryPair K P → ℝ :=
  fun p => a * pointWeights (.onLeft k : CherryPair K P) p +
    (1 - a) * pointWeights (.onRight k : CherryPair K P) p

def rootCovariance {K E : Type} [DecidableEq E] (toward : K → Finset E)
    (rho : E → ℝ) : Matrix K K ℝ :=
  fun k l => ∏ e ∈ toward k ∩ toward l, rho e

def mixingLoss (qLeft qRight a : ℝ) : ℝ := a^2 * qLeft + (1 - a)^2 * qRight

def backtrack (a pairSum contrast fittedStem : ℝ) : ℝ × ℝ × ℝ :=
  ((pairSum + contrast) / 2, (pairSum - contrast) / 2,
    fittedStem - (pairSum + (2 * a - 1) * contrast) / 2)

def backtrackVariances (a sumVariance contrastVariance sumContrastCov stemVariance
    sumStemCov : ℝ) : ℝ × ℝ × ℝ :=
  ((sumVariance + contrastVariance + 2 * sumContrastCov) / 4,
    (sumVariance + contrastVariance - 2 * sumContrastCov) / 4,
    stemVariance + (sumVariance + (2 * a - 1)^2 * contrastVariance +
      2 * (2 * a - 1) * sumContrastCov) / 4 - sumStemCov)

def exponentialRho {E : Type} (length : E → ℝ) : E → ℝ :=
  fun e => Real.exp (4 * length e)

def diagBlocks {P Q E F : Type} (A : Matrix P E ℝ) (B : Matrix Q F ℝ) :
    Matrix (P ⊕ Q) (E ⊕ F) ℝ
  | .inl p, .inl e => A p e
  | .inr q, .inr f => B q f
  | _, _ => 0

def reverseChart (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/2, 1/2, 0; 1/2, -(1/2), 0; -(1/2), -(2*a-1)/2, 1]

end BionjCherryGlsChallenge
