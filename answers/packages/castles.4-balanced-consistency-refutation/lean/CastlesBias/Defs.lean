import Mathlib

/-! Literal real-arithmetic CASTLES quartet rule and the published balanced MSC means.
The stochastic MSC derivation of the one-gene means is background; no asymptotic
conclusion is assumed. The sampling module applies the actual strong law. -/

-- BEGIN SHARED DEFINITIONS
namespace CastlesBias

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

noncomputable section

inductive Edge where
  | inner | a | b | c | d
  deriving DecidableEq, Fintype

structure Parameters where
  s : ℝ
  t : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  la : ℝ
  lb : ℝ
  lc : ℝ
  ld : ℝ

def Valid (p : Parameters) : Prop :=
  0 < p.s ∧ 0 < p.t ∧ 0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧
  0 < p.la ∧ 0 < p.lb ∧ 0 < p.lc ∧ 0 < p.ld

def survival (s : ℝ) : ℝ := Real.exp (-s)
def H (s : ℝ) : ℝ := s - 1 + survival s
def x (p : Parameters) : ℝ := survival p.s
def y (p : Parameters) : ℝ := survival p.t
def q (p : Parameters) : ℝ := x p * y p
def D (p : Parameters) : ℝ := 3 - 2 * q p
def depth (p : Parameters) : ℝ := p.s + p.t
def trueInternal (p : Parameters) : ℝ := p.a * p.s + p.b * p.t
def U (p : Parameters) : ℝ :=
  p.a * H p.s + p.b * H p.t + p.c * (1 - x p) * (1 - y p)
def deltaInner (p : Parameters) : ℝ := 3 * U p / D p
def deltaLeft (p : Parameters) : ℝ :=
  (-3 * p.a * H p.s + p.c * (3 * x p - q p - 2)) / D p
def deltaRight (p : Parameters) : ℝ :=
  (-3 * p.b * H p.t + p.c * (3 * y p - q p - 2)) / D p
def matchProbability (p : Parameters) : ℝ := 1 - 2 * q p / 3

def trueLengths (p : Parameters) : Edge → ℝ
  | .inner => trueInternal p
  | .a => p.la
  | .b => p.lb
  | .c => p.lc
  | .d => p.ld

def nonmatchMean (p : Parameters) : Edge → ℝ
  | .inner => p.c
  | .a => p.la + p.a * p.s + 2 * p.c / 3
  | .b => p.lb + p.a * p.s + 2 * p.c / 3
  | .c => p.lc + p.b * p.t + 2 * p.c / 3
  | .d => p.ld + p.b * p.t + 2 * p.c / 3

def meanDifference (p : Parameters) : Edge → ℝ
  | .inner => deltaInner p
  | .a | .b => deltaLeft p
  | .c | .d => deltaRight p

def matchMean (p : Parameters) (e : Edge) : ℝ :=
  nonmatchMean p e + meanDifference p e

/-- Same positive root as the author's Taylor expression, in unnormalized units. -/
def taylor (c Δ : ℝ) : ℝ := (Δ + Real.sqrt (Δ ^ 2 + 4 * c * Δ / 3)) / 2

/-- The exact scalar expression in the 2023 author code, including its fallback. -/
def codeInternal (M N : ℝ) : ℝ :=
  let δ := if N < M then (M - N) / N else 1 / 1000
  (3 * δ + Real.sqrt (3 * δ * (4 + 3 * δ))) * N / 6

def populationInternal (p : Parameters) : ℝ := taylor p.c (deltaInner p)
def leftBias (p : Parameters) : ℝ :=
  p.a * (1 - x p) + p.c * (x p - q p / 3) -
    (1 - q p / 3) * populationInternal p / depth p
def rightBias (p : Parameters) : ℝ :=
  p.b * (1 - y p) + p.c * (y p - q p / 3) -
    (1 - q p / 3) * populationInternal p / depth p

def populationLengths (p : Parameters) : Edge → ℝ
  | .inner => populationInternal p
  | .a => p.la + leftBias p
  | .b => p.lb + leftBias p
  | .c => p.lc + rightBias p
  | .d => p.ld + rightBias p

def clipTips (floor : ℝ) (v : Edge → ℝ) (e : Edge) : ℝ :=
  if e = .inner then v e else max floor (v e)

def biasPolynomial (p : Parameters) : ℝ :=
  U p * (3 * trueInternal p + p.c) - D p * trueInternal p ^ 2

/-- Terminal calculation common to the four balanced tips in the source code. -/
def codeTerminal (M N F pHat : ℝ) : ℝ :=
  N - (2 + pHat) * F / (3 * (-Real.log (1 - pHat))) +
    (1 + 2 * pHat) * (M - N) / 3

def codeLengths (M N : Edge → ℝ) (pHat : ℝ) (e : Edge) : ℝ :=
  if e = .inner then codeInternal (M .inner) (N .inner)
  else codeTerminal (M e) (N e) (codeInternal (M .inner) (N .inner)) pHat

def scaledRates (p : Parameters) (rateScale : ℝ) : Parameters :=
  { p with a := rateScale * p.a, b := rateScale * p.b }
def rayJ (p : Parameters) : ℝ := trueInternal p
def rayK (p : Parameters) : ℝ := p.a * H p.s + p.b * H p.t
def rayR (p : Parameters) : ℝ := (1 - x p) * (1 - y p)
def rayA (p : Parameters) : ℝ := rayJ p * (D p * rayJ p - 3 * rayK p)
def rayB (p : Parameters) : ℝ := p.c * (rayK p + 3 * rayJ p * rayR p)
def rayC (p : Parameters) : ℝ := p.c ^ 2 * rayR p
def positiveRoot (A B C : ℝ) : ℝ :=
  (B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)
def threshold (p : Parameters) : ℝ := positiveRoot (rayA p) (rayB p) (rayC p)

def witness (r : ℝ) : Parameters :=
  ⟨Real.log 2, Real.log 2, r, r, 1, 30, 30, 30, 30⟩

/-- One observed metric gene quartet: matching flag and its five unrooted edges. -/
abbrev Gene := Bool × (Edge → ℝ)
/-- Eleven sufficient-sum channels: count; five matching and five nonmatching sums. -/
abbrev Channel := Option (Bool × Edge)

def channel (j : Channel) (g : Gene) : ℝ :=
  match j with
  | none => if g.1 = true then 1 else 0
  | some (b, e) => if g.1 = b then g.2 e else 0

def expectedChannel (p : Parameters) : Channel → ℝ
  | none => matchProbability p
  | some (true, e) => matchProbability p * matchMean p e
  | some (false, e) => (1 - matchProbability p) * nonmatchMean p e

def average {Ω : Type*} (G : ℕ → Ω → Gene) (j : Channel) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, channel j (G i ω)) / n
def empiricalMatch {Ω : Type*} (G : ℕ → Ω → Gene) (n : ℕ) (ω : Ω) (e : Edge) : ℝ :=
  average G (some (true, e)) n ω / average G none n ω
def empiricalNonmatch {Ω : Type*} (G : ℕ → Ω → Gene) (n : ℕ) (ω : Ω) (e : Edge) : ℝ :=
  average G (some (false, e)) n ω / (1 - average G none n ω)
def empiricalPHat {Ω : Type*} (G : ℕ → Ω → Gene) (n : ℕ) (ω : Ω) : ℝ :=
  (3 * average G none n ω - 1 - (n : ℝ)⁻¹) / (2 * (1 + (n : ℝ)⁻¹))
def empiricalLengths {Ω : Type*} (G : ℕ → Ω → Gene) (n : ℕ) (ω : Ω) : Edge → ℝ :=
  codeLengths (empiricalMatch G n ω) (empiricalNonmatch G n ω) (empiricalPHat G n ω)

def matchingCount {Ω : Type*} (G : ℕ → Ω → Gene) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, if (G i ω).1 = true then 1 else 0
def nonmatchingCount {Ω : Type*} (G : ℕ → Ω → Gene) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, if (G i ω).1 = false then 1 else 0
def authorMatch {Ω : Type*} (G : ℕ → Ω → Gene) (n : ℕ) (ω : Ω) (e : Edge) : ℝ :=
  (∑ i ∈ Finset.range n, channel (some (true, e)) (G i ω)) / matchingCount G n ω
def authorNonmatch {Ω : Type*} (G : ℕ → Ω → Gene) (n : ℕ) (ω : Ω) (e : Edge) : ℝ :=
  (∑ i ∈ Finset.range n, channel (some (false, e)) (G i ω)) / nonmatchingCount G n ω
def authorPHat {Ω : Type*} (G : ℕ → Ω → Gene) (n : ℕ) (ω : Ω) : ℝ :=
  (matchingCount G n ω - (1 + nonmatchingCount G n ω) / 2) /
    (nonmatchingCount G n ω + matchingCount G n ω + 1)

end
end CastlesBias
-- END SHARED DEFINITIONS
