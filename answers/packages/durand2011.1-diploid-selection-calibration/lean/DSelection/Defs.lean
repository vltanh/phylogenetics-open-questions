module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact algebra of diploid viability selection and ABBA and BABA contrasts. -/

noncomputable section
namespace DSelection

def ancestral (a h x : ℝ) : ℝ := a * (1 - x) + h * x
def derived (h b x : ℝ) : ℝ := h * (1 - x) + b * x
def meanFitness (a h b x : ℝ) : ℝ :=
  a * (1 - x)^2 + 2 * h * x * (1 - x) + b * x^2
def selected (a h b x : ℝ) : ℝ :=
  (h * x * (1 - x) + b * x^2) / meanFitness a h b x
def abba (a h b x z : ℝ) : ℝ := z * (1 - x) * selected a h b x
def baba (a h b x z : ℝ) : ℝ := z * x * (1 - selected a h b x)
def exposure (a h b x z : ℝ) : ℝ := z * x * (1 - x) / meanFitness a h b x
def contrast (A B : ℝ) : ℝ := (A - B) / (A + B)
def localD (a h b x : ℝ) : ℝ :=
  (derived h b x - ancestral a h x) / (derived h b x + ancestral a h x)
def leftEnd (a h : ℝ) : ℝ := (h - a) / (h + a)
def rightEnd (h b : ℝ) : ℝ := (b - h) / (b + h)
def momentD (a h b U V : ℝ) : ℝ :=
  ((h - a) * U + (b - h) * V) / ((h + a) * U + (b + h) * V)

def oddsTilt (r x : ℝ) : ℝ := r * x / (1 - x + r * x)
def cumulativeSelection : List ℝ → ℝ → ℝ
  | [], x => x
  | r :: rs, x => oddsTilt r (cumulativeSelection rs x)
def doseD (r : ℝ) : ℝ := (r - 1) / (r + 1)
def tiltAbba (r x z : ℝ) : ℝ := z * (1 - x) * oddsTilt r x
def tiltBaba (r x z : ℝ) : ℝ := z * x * (1 - oddsTilt r x)
def twoSidedAbba (r s x z : ℝ) : ℝ := z * (1 - oddsTilt r x) * oddsTilt s x
def twoSidedBaba (r s x z : ℝ) : ℝ := z * oddsTilt r x * (1 - oddsTilt s x)
def pairAbba (a b c d x z : ℝ) : ℝ :=
  z * (1 - selected a 1 b x) * selected c 1 d x
def pairBaba (a b c d x z : ℝ) : ℝ :=
  z * selected a 1 b x * (1 - selected c 1 d x)
def pairPolynomial (a b c d K x : ℝ) : ℝ :=
  ((1 - x) + d * x) * (a * (1 - x) + x) -
    K * ((1 - x) + b * x) * (c * (1 - x) + x)
def pairExposure (a b c d x z : ℝ) : ℝ :=
  z * x * (1 - x) / (meanFitness a 1 b x * meanFitness c 1 d x)

/-- Exact mass of an ordered sequence of independent informative outcomes.
`true` means ABBA and `false` means BABA. -/
def wordMass (p : ℝ) : List Bool → ℝ
  | [] => 1
  | true :: xs => p * wordMass p xs
  | false :: xs => (1 - p) * wordMass p xs

/-- A locus is specified by its ABBA and BABA probabilities. -/
abbrev Trial := ℝ × ℝ
def trialInfo (p : Trial) : ℝ := p.1 + p.2
def trialDelta (p : Trial) : ℝ := p.1 - p.2
def trialNull (p : Trial) : ℝ := 1 - p.1 - p.2
def validTrial (p : Trial) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1
abbrev PatternCounts := ℕ × ℕ
def countA (c : PatternCounts) : PatternCounts := (c.1 + 1, c.2)
def countB (c : PatternCounts) : PatternCounts := (c.1, c.2 + 1)

/-- Sum of payoff times probability over the complete independent ternary experiment.
The third outcome is uninformative. It leaves both counts unchanged. -/
def countEval : List Trial → (PatternCounts → ℝ) → ℝ
  | [], f => f (0, 0)
  | p :: ps, f => trialNull p * countEval ps f +
      p.1 * countEval ps (fun c => f (countA c)) +
      p.2 * countEval ps (fun c => f (countB c))

/-- The corresponding finite count table, with equal count states merged. -/
noncomputable def countPMF : List Trial → PatternCounts →₀ ℝ
  | [] => Finsupp.single (0, 0) 1
  | p :: ps => trialNull p • countPMF ps +
      p.1 • (countPMF ps).mapDomain countA +
      p.2 • (countPMF ps).mapDomain countB

/-- Independent Bernoulli count expectation, including the empty outcome. -/
def bernEval : List ℝ → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | p :: ps, f => (1 - p) * bernEval ps f +
      p * bernEval ps (fun m => f (m + 1))
def reciprocalCount (ps : List ℝ) (k : ℕ) : ℝ :=
  bernEval ps (fun m => 1 / ((k : ℝ) + (m : ℝ)))
def reciprocalGap (ps : List ℝ) : ℝ :=
  bernEval ps (fun m => 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)))

/-- Every positional deletion, including repeated loci as distinct occurrences. -/
def leaveOne {α : Type} : List α → List (α × List α)
  | [] => []
  | p :: ps => (p, ps) :: (leaveOne ps).map (fun q => (q.1, p :: q.2))
def influenceSum (ps : List Trial) (r s : ℝ) (f : ℕ → ℝ) : ℝ :=
  ((leaveOne ps).map (fun q => (r * q.1.1 + s * q.1.2) *
    bernEval (q.2.map trialInfo) (fun m => f (m + 1)))).sum
def noData (ps : List Trial) : ℝ := (ps.map trialNull).prod
def ratioPayoff (c : PatternCounts) : ℝ :=
  ((c.1 : ℝ) - (c.2 : ℝ)) / ((c.1 : ℝ) + (c.2 : ℝ))
/-- The ratio is assigned zero only to define an unconditional sum at (0,0).
The reported mean divides by P(M>0), so it excludes that outcome. -/
def sampledMean (ps : List Trial) : ℝ := countEval ps ratioPayoff / (1 - noData ps)
def expectedCountContrast (ps : List Trial) : ℝ :=
  contrast ((ps.map Prod.fst).sum) ((ps.map Prod.snd).sum)
def conditionalTail (ps : List Trial) (d : ℝ) : ℝ :=
  countEval ps (fun c => if c.1 + c.2 = 0 then 0
    else if d ≤ ratioPayoff c then 1 else 0) / (1 - noData ps)
def overdominantPair (x z : ℝ) : List Trial :=
  [(abba 1 2 1 (1/10) z, baba 1 2 1 (1/10) z),
   (abba 1 2 1 x z, baba 1 2 1 x z)]

end DSelection
