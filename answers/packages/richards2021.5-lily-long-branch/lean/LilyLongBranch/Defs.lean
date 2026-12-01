import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace LilyLongBranch

noncomputable section

abbrev Letter := Fin 4
abbrev Word := Fin 4 → Letter
abbrev FourierIndex := Letter × Letter × Letter

def xor4 (a b : Letter) : Letter := ⟨Nat.xor a.val b.val % 4, Nat.mod_lt _ (by decide)⟩

def fourth (g : FourierIndex) : Letter := xor4 (xor4 g.1 g.2.1) g.2.2

def zeroIndex : FourierIndex := (0, 0, 0)

def firstCherry (g : FourierIndex) : Prop :=
  g.1 = 0 ∧ g.2.1 = 0 ∧ g.2.2 ≠ 0

instance (g : FourierIndex) : Decidable (firstCherry g) := by
  unfold firstCherry
  infer_instance

def walshInt (g x : Letter) : ℤ :=
  if ((g.val / 2) * (x.val / 2) + (g.val % 2) * (x.val % 2)) % 2 = 0 then 1 else -1

def signInt (g : FourierIndex) (x : Word) : ℤ :=
  walshInt g.1 (x 0) * walshInt g.2.1 (x 1) *
    walshInt g.2.2 (x 2) * walshInt (fourth g) (x 3)

def sign (g : FourierIndex) (x : Word) : ℝ := signInt g x

def pairStatistic (x y : Letter) : ℝ := if x = y then 3 else -1

def jc (r : ℝ) (x y : Letter) : ℝ :=
  if x = y then (1 + 3 * r) / 4 else (1 - r) / 4

def density (c : FourierIndex → ℝ) (x : Word) : ℝ :=
  ∑ g, sign g x * c g

def firstOrder (a β : ℝ) (g : FourierIndex) : ℝ :=
  if g = zeroIndex then 1 else if firstCherry g then a * β else 0

def retention (rate ν : ℝ) : ℝ := rate / (rate + 2 * ν)

def coefficientScale (rate ν : ℝ) : ℝ := 2 * retention rate ν / ν

def cherryCoefficient (rate ν β : ℝ) : ℝ :=
  retention rate ν * (4 * β / (4 * β + 2 * ν))

def laplaceFactor (r s : ℝ) : ℝ := r / (r + s)

/-- Continuation through one population containing the first cherry. The only
possible coalescent merger has rate rate; r is the next speciation rate. -/
def raceValue (r rate ν w₄ w₃ u v : ℝ) : ℝ :=
  (r * u + rate * (r * v / (r + ν * w₃))) / (r + rate + ν * w₄)

def twoPhaseCoefficient (β rate ν w₄ w₃ u v : ℝ) : ℝ :=
  (4 * β / (4 * β + ν * w₄)) * raceValue (3 * β) rate ν w₄ w₃ u v

def chargedFour (g : FourierIndex) : ℕ :=
  (if g.1 = 0 then 0 else 1) + (if g.2.1 = 0 then 0 else 1) +
    (if g.2.2 = 0 then 0 else 1) + (if fourth g = 0 then 0 else 1)

def chargedThree (g : FourierIndex) : ℕ :=
  (if g.1 = 0 then 0 else 1) + (if g.2.1 = 0 then 0 else 1) +
    (if xor4 g.2.2 (fourth g) = 0 then 0 else 1)

/-- Discounted future-character expectations after the second speciation,
according to whether the first cherry has merged. Actual MSC interpretation
of these expectations is the explicitly documented stochastic boundary. -/
structure ContinuationData where
  unmerged : FourierIndex → ℝ
  merged : FourierIndex → ℝ
  unmerged_nonneg : ∀ g, 0 ≤ unmerged g
  unmerged_le_one : ∀ g, unmerged g ≤ 1
  merged_nonneg : ∀ g, 0 ≤ merged g
  merged_le_one : ∀ g, merged g ≤ 1

/-- Literal first-two-phase constructor. Later genealogy details enter only
through bounded continuations; the early competing-clock calculation is
performed here, rather than supplied as an already finished Fourier bound. -/
def continuationTable (rate ν β : ℝ) (c : ContinuationData) (g : FourierIndex) : ℝ :=
  if g = zeroIndex then 1 else if firstCherry g then cherryCoefficient rate ν β
  else twoPhaseCoefficient β rate ν (chargedFour g) (chargedThree g)
    (c.unmerged g) (c.merged g)

def finiteMean (p : Word → ℝ) (f : Word → ℝ) : ℝ := ∑ x, p x * f x

/-- Centered per-site score; subtracting log 256 from every score does not
affect any ranking. -/
def score (p q : Word → ℝ) : ℝ := finiteMean p (fun x => Real.log (256 * q x))

def symDenominator (d : Fin 6 → ℝ) : ℝ :=
  d 0 + d 1 + (d 2 + d 3 + d 4 + d 5) / 2

def asymDenominator (d : Fin 6 → ℝ) : ℝ :=
  d 0 + (d 1 + d 2) / 2 + 2 * (d 3 + d 4 + d 5) / 3

/-- The displayed source formula repeats the third ordered distance in its
last sum. Both conventions are covered, rather than silently correcting it. -/
def printedAsymDenominator (d : Fin 6 → ℝ) : ℝ :=
  d 0 + (d 1 + d 2) / 2 + 2 * (d 2 + d 3 + d 4 + d 5) / 3

def betaSym (d : Fin 6 → ℝ) : ℝ := 3 / symDenominator d
def betaAsym (d : Fin 6 → ℝ) : ℝ := 3 / asymDenominator d
def betaAsymPrinted (d : Fin 6 → ℝ) : ℝ := 3 / printedAsymDenominator d

def rootWeight {ι : Type*} (prior : ι → ℝ) (s : ι → ℝ) (n : ℝ) (i : ι) : ℝ :=
  prior i * Real.exp (n * s i)

def posteriorMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prior : ι → ℝ) (s : ι → ℝ) (n : ℝ) (A : Finset ι) : ℝ :=
  (∑ i ∈ A, rootWeight prior s n i) / ∑ i, rootWeight prior s n i

end
end LilyLongBranch
-- END SHARED DEFINITIONS
