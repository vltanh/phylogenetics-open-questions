module

public import Mathlib

set_option autoImplicit false

@[expose] public section

section KernelInput

noncomputable section
open scoped BigOperators

namespace SpectralRecovery
namespace Kernel

variable {E : Type*} [Fintype E] [DecidableEq E]

abbrev PairState (E : Type*) := E → E → ℝ
abbrev PairKernel (E : Type*) := E → E → E → E → ℝ

def Nonnegative (P : PairState E) : Prop := ∀ i j, 0 ≤ P i j

def Supported (S : Finset E) (P : PairState E) : Prop :=
  ∀ i j, i ∉ S ∨ j ∉ S → P i j = 0

def DiagonalPositive (S : Finset E) (P : PairState E) : Prop :=
  ∀ i ∈ S, 0 < P i i

def initial (h : E) : PairState E :=
  fun i j => if i = h ∧ j = h then 1 else 0

def mask (S : Finset E) (P : PairState E) : PairState E :=
  fun i j => if i ∈ S ∧ j ∈ S then P i j else 0

def survive (κ : E → ℝ) (t : ℝ) (P : PairState E) : PairState E :=
  fun i j => P i j * if i = j then Real.exp (-κ i * t) else 1

def push (P : PairState E) (K : PairKernel E) : PairState E :=
  fun u v => ∑ i : E, ∑ j : E, P i j * K i j u v

def epochDensity (κ : E → ℝ) (P : PairState E) (t : ℝ) : ℝ :=
  ∑ e : E, κ e * P e e * Real.exp (-κ e * t)

def leftMass (γ ρ : ℝ) : ℝ := γ ^ 2 + ρ * γ * (1 - γ)
def rightMass (γ ρ : ℝ) : ℝ := (1 - γ) ^ 2 + ρ * γ * (1 - γ)
def crossMass (γ ρ : ℝ) : ℝ := (1 - ρ) * γ * (1 - γ)

def splitJoint (l r : E) (γ ρ : ℝ) (u v : E) : ℝ :=
  if u = l ∧ v = l then leftMass γ ρ
  else if u = r ∧ v = r then rightMass γ ρ
  else if (u = l ∧ v = r) ∨ (u = r ∧ v = l) then crossMass γ ρ
  else 0

def splitRoute (c l r : E) (γ : ℝ) (i u : E) : ℝ :=
  if i = c then
    if u = l then γ else if u = r then 1 - γ else 0
  else if u = i then 1 else 0

def splitKernel (c l r : E) (γ ρ : ℝ) : PairKernel E :=
  fun i j u v => if i = c ∧ j = c then splitJoint l r γ ρ u v
    else splitRoute c l r γ i u * splitRoute c l r γ j v

def mergeRoute (C : Finset E) (p : E) (i u : E) : ℝ :=
  if i ∈ C then if u = p then 1 else 0
  else if u = i then 1 else 0

def mergeKernel (C : Finset E) (p : E) : PairKernel E :=
  fun i j u v => mergeRoute C p i u * mergeRoute C p j v

/-- Reachable ordered pair states along literal event sequences. -/
inductive Evolved (κ : E → ℝ) (h : E) : Finset E → PairState E → Prop
  | seed : Evolved κ h {h} (initial h)
  | flow (S : Finset E) (P : PairState E) (t : ℝ)
      (prev : Evolved κ h S P) (ht : 0 < t) :
      Evolved κ h S (survive κ t P)
  | join (S C : Finset E) (P : PairState E) (p : E)
      (prev : Evolved κ h S P) (hC : C.Nonempty) (hCS : C ⊆ S)
      (hp : p ∉ S) :
      Evolved κ h ((S \ C) ∪ {p})
        (mask ((S \ C) ∪ {p}) (push P (mergeKernel C p)))
  | branch (S : Finset E) (P : PairState E) (c l r : E) (γ ρ : ℝ)
      (prev : Evolved κ h S P) (hc : c ∈ S) (hl : l ∉ S) (hr : r ∉ S)
      (hlr : l ≠ r) (hγ : 0 < γ) (hγ' : γ < 1)
      (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
      Evolved κ h ((S \ {c}) ∪ {l, r})
        (mask ((S \ {c}) ∪ {l, r}) (push P (splitKernel c l r γ ρ)))

end Kernel
end SpectralRecovery

end

end KernelInput

section RecoveryInput

noncomputable section

open scoped BigOperators

namespace SpectralRecovery

@[ext]
structure ExpEdge where
  rate : ℝ
  birth : ℝ
  death : Option ℝ
  amplitude : ℝ

def ExpEdge.Active (e : ExpEdge) (t : ℝ) : Prop :=
  e.birth < t ∧ match e.death with
    | none => True
    | some d => t < d

def ExpEdge.Valid (e : ExpEdge) : Prop :=
  0 < e.rate ∧ 0 < e.amplitude ∧
    ∀ d, e.death = some d → e.birth < d

def ExpEdge.coeff (e : ExpEdge) (t : ℝ) : ℝ :=
  by
    classical
    exact if e.Active t then e.amplitude else 0

def profileDensity {ι : Type*} [Fintype ι] (E : ι → ExpEdge) (t : ℝ) : ℝ :=
  ∑ i, (E i).coeff t * Real.exp (-(E i).rate * t)

def rateCoefficient {ι : Type*} [Fintype ι] (E : ι → ExpEdge) (r t : ℝ) : ℝ :=
  ∑ i, if (E i).rate = r then (E i).coeff t else 0

def profileRates {ι : Type*} [Fintype ι] (E : ι → ExpEdge) : Finset ℝ :=
  Finset.univ.image (fun i => (E i).rate)

def profileEndpoints {ι : Type*} [Fintype ι] (E : ι → ExpEdge) : Finset ℝ :=
  Finset.univ.image (fun i => (E i).birth) ∪
    Finset.univ.biUnion (fun i => match (E i).death with
      | none => ∅
      | some d => {d})

/-- With vertices indexed by their distinct ages, edge incidence is determined
by the recovered lifetime endpoints. -/
def ExpEdge.Follows (e f : ExpEdge) : Prop := e.death = some f.birth

end SpectralRecovery

end

end RecoveryInput

section HistoryInput

noncomputable section
open scoped BigOperators

namespace SpectralRecovery
namespace History

open Kernel
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The complete finite evolution while a fixed population edge is alive.
Split/merge constructors require the tracked edge to be untouched. Hence a
retired label cannot be restarted inside one such edge lifetime. -/
inductive Persists (κ : E → ℝ) (e : E) (b : ℝ) (B : PairState E) :
    ℝ → PairState E → Prop
  | born : Persists κ e b B b B
  | flow (t s : ℝ) (P : PairState E) (prev : Persists κ e b B t P)
      (hs : 0 ≤ s) : Persists κ e b B (t + s) (survive κ s P)
  | split (t : ℝ) (P : PairState E) (c l r : E) (γ ρ : ℝ)
      (prev : Persists κ e b B t P) (hec : e ≠ c) (hel : e ≠ l) (her : e ≠ r) :
      Persists κ e b B t (push P (splitKernel c l r γ ρ))
  | merge (t : ℝ) (P : PairState E) (C : Finset E) (p : E)
      (prev : Persists κ e b B t P) (heC : e ∉ C) (hep : e ≠ p) :
      Persists κ e b B t (push P (mergeKernel C p))

def edgeFromBirth (κ : E → ℝ) (birth : E → ℝ) (death : E → Option ℝ)
    (B : E → PairState E) (e : E) : ExpEdge where
  rate := κ e
  birth := birth e
  death := death e
  amplitude := κ e * B e e e * Real.exp (κ e * birth e)

end History
end SpectralRecovery

end

end HistoryInput

section HybridInput

noncomputable section
namespace SpectralRecovery
namespace Hybrid

open Kernel

def decodeGamma (u v : ℝ) : ℝ := (1 + u - v) / 2

def decodeRho (u v : ℝ) : ℝ :=
  1 - (1 - u - v) / (2 * decodeGamma u v * (1 - decodeGamma u v))

def massAt (A κ t : ℝ) : ℝ := A / κ * Real.exp (-κ * t)

end Hybrid
end SpectralRecovery

end

end HybridInput

section AssemblyInput

noncomputable section
open scoped BigOperators
namespace SpectralRecovery

/-- Geometry omits leaf-dependent amplitudes. -/
abbrev EdgeGeometry := ℝ × ℝ × Option ℝ

def ExpEdge.geometry (e : ExpEdge) : EdgeGeometry := (e.rate, e.birth, e.death)

end SpectralRecovery

end

end AssemblyInput

section SequenceRecurrenceInput

noncomputable section

namespace SpectralRecovery.Sequence

set_option linter.dupNamespace false in
abbrev Sequence := ℕ → ℝ

/-- One monic forward filter, with characteristic factor `X - x`. -/
def delta (x : ℝ) (f : Sequence) : Sequence :=
  fun k => f (k + 1) - x * f k

/-- A literal product of monic forward filters. -/
def applyFactors : List ℝ → Sequence → Sequence
  | [], f => f
  | x :: xs, f => delta x (applyFactors xs f)

def deltaPower (x : ℝ) (n : ℕ) (f : Sequence) : Sequence :=
  applyFactors (List.replicate n x) f

def affineMul (a b : ℝ) (f : Sequence) : Sequence :=
  fun k => (a + b * (k : ℝ)) * f k

/-- A geometric sequence multiplied by the listed affine factors. -/
def factorProduct (x : ℝ) : List (ℝ × ℝ) → Sequence
  | [] => fun k => x ^ k
  | (a, b) :: fs => affineMul a b (factorProduct x fs)

structure ExpTerm where
  node : ℝ
  coeff : ℝ
  factors : List (ℝ × ℝ)

def ExpTerm.value (t : ExpTerm) : Sequence :=
  fun k => t.coeff * t.node ^ k *
    (t.factors.map (fun p => p.1 + p.2 * (k : ℝ))).prod

def ExpTerm.annihilator (t : ExpTerm) : List ℝ :=
  List.replicate (t.factors.length + 1) t.node

def termSum : List ExpTerm → Sequence
  | [] => 0
  | t :: ts => fun k => t.value k + termSum ts k

def totalFactors : List ExpTerm → List ℝ
  | [] => []
  | t :: ts => t.annihilator ++ totalFactors ts

end SpectralRecovery.Sequence

end

end SequenceRecurrenceInput

section SequenceObservationInput

noncomputable section
open scoped BigOperators

namespace SpectralRecovery.Sequence

def jcPairProbability (z : ℝ) (a b : Fin 4) : ℝ :=
  if a = b then (1 + 3*z)/16 else (1-z)/16

def matchProbability (z : ℝ) (b : Bool) : ℝ :=
  if b then (1 + 3*z)/4 else 3*(1-z)/4

def matchScore (b : Bool) : ℝ := if b then 1 else -(1/3)

def binaryWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (binaryWords n).map (false :: ·) ++ (binaryWords n).map (true :: ·)

def patternProbability (z : ℝ) : List Bool → ℝ
  | [] => 1
  | b :: w => matchProbability z b * patternProbability z w

def patternScore : List Bool → ℝ
  | [] => 1
  | b :: w => matchScore b * patternScore w

def conditionalMoment (z : ℝ) (n : ℕ) : ℝ :=
  ((binaryWords n).map fun w => patternProbability z w * patternScore w).sum

end SpectralRecovery.Sequence

end

end SequenceObservationInput

section SequenceLaplaceInput

noncomputable section
namespace SpectralRecovery.Sequence

structure LaplacePiece where
  rate : ℝ
  leftCoeff : ℝ
  leftNode : ℝ
  rightCoeff : ℝ
  rightNode : ℝ

def LaplacePiece.sample (p : LaplacePiece) (k : ℕ) : ℝ :=
  (p.leftCoeff * p.leftNode^k - p.rightCoeff * p.rightNode^k) /
    ((k:ℝ) + p.rate)

def sampleSum : List LaplacePiece → Sequence
  | [] => 0
  | p :: ps => fun k => p.sample k + sampleSum ps k

def commonDenominator : List LaplacePiece → Sequence
  | [] => fun _ => 1
  | p :: ps => fun k => ((k:ℝ) + p.rate) * commonDenominator ps k

def endpointFactors : List LaplacePiece → List (ℝ × ℝ)
  | [] => []
  | p :: ps => (p.rate,1) :: endpointFactors ps

def prependFactor (r : ℝ) (t : ExpTerm) : ExpTerm :=
  { t with factors := (r,1) :: t.factors }

def clearedTerms : List LaplacePiece → List ExpTerm
  | [] => []
  | p :: ps =>
      ⟨p.leftNode, p.leftCoeff, endpointFactors ps⟩ ::
      ⟨p.rightNode, -p.rightCoeff, endpointFactors ps⟩ ::
      (clearedTerms ps).map (prependFactor p.rate)

def negatePiece (p : LaplacePiece) : LaplacePiece :=
  { p with leftCoeff := -p.leftCoeff, rightCoeff := -p.rightCoeff }

def pieceFromEdge (ν : ℝ) (e : ExpEdge) : LaplacePiece where
  rate := e.rate / ν
  leftCoeff := (e.amplitude/ν) * Real.exp (-e.rate*e.birth)
  leftNode := Real.exp (-ν*e.birth)
  rightCoeff := e.death.elim 0 (fun d => (e.amplitude/ν) * Real.exp (-e.rate*d))
  rightNode := e.death.elim 1 (fun d => Real.exp (-ν*d))

def edgeLaplaceIntegralFormula (ν : ℝ) (e : ExpEdge) (k : ℕ) : ℝ :=
  e.amplitude / (e.rate + ν*(k:ℝ)) *
    (Real.exp (-(e.rate+ν*(k:ℝ))*e.birth) -
      e.death.elim 0 (fun d => Real.exp (-(e.rate+ν*(k:ℝ))*d)))

def profileSamples (ν : ℝ) (es : List ExpEdge) : Sequence :=
  sampleSum (es.map (pieceFromEdge ν))

/-- Express an actual edge in mutation-time units U = νT. -/
def rescaledEdge (ν : ℝ) (e : ExpEdge) : ExpEdge where
  rate := e.rate / ν
  birth := ν * e.birth
  death := e.death.map (fun d => ν*d)
  amplitude := e.amplitude / ν

end SpectralRecovery.Sequence

end

end SequenceLaplaceInput
