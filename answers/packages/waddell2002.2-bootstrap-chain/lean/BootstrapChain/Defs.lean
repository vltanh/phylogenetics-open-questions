import Mathlib

noncomputable section
open scoped BigOperators Classical
open Filter Topology

namespace BootstrapChainChallenge

abbrev Resample (n m : ℕ) := Fin m → Fin n

def uniformMass (n m : ℕ) : ℝ := 1 / (n : ℝ) ^ m

def differingSlots {n m : ℕ} (w v : Resample n m) : ℕ :=
  (Finset.univ.filter fun i : Fin m => w i ≠ v i).card

/-- Replace a uniform subset of r positions by new uniform site indices. -/
def refresh {n m : ℕ} (r : ℕ) (w v : Resample n m) : ℝ :=
  let d := differingSlots w v
  if d ≤ r then
    (Nat.choose (m - d) (r - d) : ℝ) / ((Nat.choose m r : ℝ) * (n : ℝ) ^ r)
  else 0

def score {n m k : ℕ} (table : Fin k → Fin n → ℝ) (offset : Fin k → ℝ)
    (w : Resample n m) (j : Fin k) : ℝ :=
  offset j + ∑ h : Fin m, table j (w h)

def winner {n m k : ℕ} (scores : Resample n m → Fin k → ℝ)
    (w : Resample n m) (j : Fin k) : Prop :=
  ∀ l : Fin k, scores w l ≤ scores w j

def mass {n m k : ℕ} (scores : Resample n m → Fin k → ℝ) (weights : Fin k → ℝ)
    (beta : Option ℝ) (w : Resample n m) (j : Fin k) : ℝ :=
  match beta with
  | some b => weights j * Real.exp (b * scores w j)
  | none => if winner scores w j then weights j else 0

def conditional {n m k : ℕ} (scores : Resample n m → Fin k → ℝ) (weights : Fin k → ℝ)
    (beta : Option ℝ) (w : Resample n m) (j : Fin k) : ℝ :=
  mass scores weights beta w j / ∑ l : Fin k, mass scores weights beta w l

def joint {n m k : ℕ} (law : Resample n m → Fin k → ℝ)
    (x : Resample n m × Fin k) : ℝ :=
  uniformMass n m * law x.1 x.2

def jointKernel {n m k : ℕ} (r : ℕ) (law : Resample n m → Fin k → ℝ)
    (x y : Resample n m × Fin k) : ℝ :=
  refresh r x.1 y.1 * law y.1 y.2

def kernelPower {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → ι → ℝ) :
    ℕ → ι → ι → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y => ∑ z : ι, kernelPower P t x z * P z y

def totalVariation {ι : Type} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  (∑ i : ι, |p i - q i|) / 2

def bagged {n m k : ℕ} (law : Resample n m → Fin k → ℝ) (j : Fin k) : ℝ :=
  uniformMass n m * ∑ w : Resample n m, law w j

def normalizer {n m k : ℕ} (scores : Resample n m → Fin k → ℝ)
    (weights : Fin k → ℝ) (beta : ℝ) (w : Resample n m) : ℝ :=
  ∑ j : Fin k, mass scores weights (some beta) w j

def conditionalAverage {n m : ℕ} (g : Resample n m → ℝ) (B : Finset (Fin m))
    (w : Resample n m) : ℝ :=
  (∑ v : Resample n m, if ∀ i ∈ B, w i = v i then g v else 0) /
    (n : ℝ) ^ (m - B.card)

def component {n m : ℕ} (g : Resample n m → ℝ) (A : Finset (Fin m))
    (w : Resample n m) : ℝ :=
  A.powerset.sum fun B =>
    (-1 : ℝ) ^ (A.card - B.card) * conditionalAverage g B w

def eigenvalue (m r d : ℕ) : ℝ := (Nat.choose (m - d) r : ℝ) / (Nat.choose m r : ℝ)

def mean {n m : ℕ} (g : Resample n m → ℝ) : ℝ :=
  uniformMass n m * ∑ w : Resample n m, g w

def covarianceAt {n m : ℕ} (r t : ℕ) (g : Resample n m → ℝ) : ℝ :=
  mean (fun w => ∑ v : Resample n m, kernelPower (refresh r) t w v *
    (g w - mean g) * (g v - mean g))

def sampleMeanVariance {n m : ℕ} (r L : ℕ) (g : Resample n m → ℝ) : ℝ :=
  (∑ i : Fin L, ∑ j : Fin L, covarianceAt r (max i.val j.val - min i.val j.val) g) /
    (L : ℝ) ^ 2

def smallGapMass {n m k : ℕ} (scores : Resample n m → Fin k → ℝ) (delta : ℝ) : ℝ :=
  mean (fun w => if ∃ j l, winner scores w j ∧ ¬ winner scores w l ∧
    scores w j - scores w l < delta then 1 else 0)

/-- Sum over the two internal states with the specified order of pendant edges. -/
def cfnQuartet (pattern : Fin 4 → Fin 2) (split : Fin 4 → Fin 4) (f : Fin 5 → ℝ) : ℝ :=
  let edge := fun (i : Fin 5) (x y : Fin 2) => (1 + (if x = y then f i else -f i)) / 2
  (∑ x : Fin 2, ∑ y : Fin 2,
    edge 4 x y * edge 0 x (pattern (split 0)) * edge 1 x (pattern (split 1)) *
      edge 2 y (pattern (split 2)) * edge 3 y (pattern (split 3))) / 2

def quartetPattern : Fin 2 → Fin 4 → Fin 2 := ![![0, 0, 0, 1], ![0, 0, 1, 0]]

def quartetSplit : Fin 3 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 1, 2]]

def quartetFidelity : Fin 3 → Fin 5 → ℝ :=
  ![![1/5, 4/5, 1/5, 1/10, 4/5], ![1/5, 9/10, 7/10, 3/10, 1/2],
    ![4/5, 4/5, 3/5, 2/5, 7/10]]

def quartetLikelihood : Fin 3 → Fin 2 → ℝ :=
  ![![1521/20000, 1321/20000], ![5761/80000, 3211/80000], ![279/10000, 919/10000]]

def quartetScore : Resample 2 2 → Fin 3 → ℝ :=
  score (fun j i => Real.log (quartetLikelihood j i)) (fun _ => 0)

def quartetWinner : Fin 3 → ℝ := ![3/4, 0, 1/4]

def pairAcceptance : Fin 3 → Fin 3 → ℝ :=
  ![![7/8, 0, 1/8], ![1/2, 3/8, 1/8], ![1/2, 1/2, 0]]

def pairInvariant : Fin 3 → ℝ := ![4/5, 4/45, 1/9]

def worseWinChance (x y : Fin 3) : ℝ :=
  mean (fun w : Resample 2 2 => if quartetScore w x < quartetScore w y then 1 else 0)

def offDiagonalStep (x y : Fin 3) : ℝ :=
  let observed : Resample 2 2 := fun i => i
  if quartetScore observed x < quartetScore observed y then 1/2
  else worseWinChance x y / 2

def pairRule (x y : Fin 3) : ℝ :=
  if x = y then 1 - (Finset.univ.erase x).sum (offDiagonalStep x)
  else offDiagonalStep x y

end BootstrapChainChallenge
