module
public import GuideDuration.Bounds

@[expose] public noncomputable section
namespace GuideDuration
open scoped BigOperators
open Choice

def meanVisit (q : ℚ) : Law
  | .worst => 1/10 + 9/10*q
  | .guide => 3/10*(1-q)
  | .best => 3/5*(1-q)

def leastRisk (q : ℚ) := max (-3/10) (-11/20 + 3/4*q)
def mostRisk (q : ℚ) := min (1/5) (min (3/5*q) (-1/50 + 18/25*q))

def Mix {I : Type} [Fintype I] (q : ℚ) (m : I → ℚ) (f : I → Law)
    (win : I → Choice) : Prop :=
  (∀ i, 0 ≤ m i) ∧ (∑ i, m i) = 1 ∧
  (∀ i, IsLaw (f i)) ∧ (∀ i j, f i j ≤ f i (win i)) ∧
  ∀ j, (∑ i, m i * f i j) = meanVisit q j

def excess {I : Type} [Fintype I] (m : I → ℚ) (win : I → Choice) :=
  ∑ i, m i * (exampleLaw guide - exampleLaw (win i))

def Attained (q y : ℚ) : Prop :=
  ∃ (m : Fin 3 → ℚ) (f : Fin 3 → Law) (win : Fin 3 → Choice),
    Mix q m f win ∧ excess m win = y

/-- Probability of a label in a uniformly selected block from a random prediction. -/
def meanChoice {I : Type} [Fintype I] (blocks : ℕ) (m : I → ℚ)
    (predict : I → Alignment blocks) : Law :=
  fun i => (∑ x, m x * ∑ j, if predict x j = i then (1 : ℚ) else 0) / blocks

/-- Every supported choice can be concatenated with any other block's choice. -/
def ScoreOptimal {blocks : ℕ} (f : Law) (a : Alignment blocks) : Prop :=
  (∀ j, 0 < f (a j)) ∧ ∀ b : Alignment blocks, (∀ j, 0 < f (b j)) →
    ∑ j, scoreBlock f (b j) ≤ ∑ j, scoreBlock f (a j)

def centeredGap (p : Law) (i x : Choice) : ℚ :=
  (if x = i then 1 else 0) - (if x = best then 1 else 0) + (p best - p i)

def momentScore (p : Law) (x : Choice) : ℚ :=
  (centeredGap p worst x)^2 / (p best - p worst) +
    (centeredGap p guide x)^2 / (p best - p guide)

def momentBound (p : Law) : ℚ :=
  max (momentScore p worst) (∑ x, p x * momentScore p x)

/-- Risk of the best fixed prediction under the given posterior ordering. -/
def bestRisk (common blocks : ℕ) (p : Law) : ℚ :=
  realizedRisk common blocks p (uniformAlignment blocks best)

def empirical (burn samples : ℕ) (path : Fin (burn + samples) → Choice) : Law :=
  fun x => (frequency (burn := burn) (samples := samples) path x : ℚ) / samples

def ContrastLaw {I : Type} [Fintype I] (m x : I → ℚ) : Prop :=
  (∀ i, 0 ≤ m i) ∧ (∑ i, m i) = 1 ∧ ∀ i, |x i| ≤ 1

def meanContrast {I : Type} [Fintype I] (m x : I → ℚ) : ℚ :=
  ∑ i, m i * x i

def bandMass {I : Type} [Fintype I] (m x : I → ℚ) (v e : ℚ) : ℚ :=
  ∑ i, if |x i - v| ≤ e then m i else 0

/-- Probability of all reported bands under independent condition draws. -/
def recordProbability {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (m x : I → ℚ) (u y : J → ℚ) (v z : K → ℚ) (e : ℚ) : ℚ :=
  bandMass m x (430/1000) e * bandMass u y (78/1000) e * bandMass v z (-33/1000) e

def nullMaximum (e : ℚ) : ℚ :=
  (2033/1000 + e)^2 / (4 * (1430/1000 - e) * (1078/1000 - e))

end GuideDuration
