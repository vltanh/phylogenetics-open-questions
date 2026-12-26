import Mathlib

set_option autoImplicit false

namespace PairedStemOdds

open Filter MeasureTheory
open scoped BigOperators Topology

abbrev Letter := Fin 2 × Fin 2
abbrev Word (L : ℕ) := Fin L → Letter

structure PairRow where
  π : Letter → ℝ
  positive : ∀ g, 0 < π g
  normalized : ∑ g, π g = 1
  informative : ∃ g, π g ≠ 1 / 4

noncomputable def paired (P : PairRow) (a b : Letter) : ℝ :=
  P.π (a + b) / 4

noncomputable def y (P : PairRow) (g : Letter) : ℝ :=
  Real.log (4 * P.π g)

noncomputable def uniformWord {L : ℕ} (event : Word L → Prop) : ℝ := by
  classical
  exact (∑ x : Word L, if event x then (1 : ℝ) else 0) / 4 ^ L

def wordAt {L : ℕ} (x : Word L) (i : ℕ) : Letter :=
  if h : i < L then x ⟨i, h⟩ else (0, 0)

def stemClasses {L : ℕ} (x : Word L) (b j : ℕ) : Word j :=
  fun i => wordAt x (b - 2 - i.val) + wordAt x (b + 2 + i.val)

def feasible (m L b j : ℕ) : Prop := 1 ≤ j ∧ j ≤ m ∧ j+1 ≤ b ∧ b+j+1 < L

def depths (m : ℕ) : Finset ℕ := Finset.Icc 1 m

noncomputable def candidates (m L : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range L).product (depths m)).filter (fun bj => feasible m L bj.1 bj.2)

def span (j : ℕ) : ℕ := 2*j+3

noncomputable def p (L : ℕ) : ℝ := (L : ℝ) / (L+2)

noncomputable def r (L : ℕ) : ℝ := (L : ℝ) / (L+1)

noncomputable def gamma (L : ℕ) : ℝ :=
  (1-p L)^2 * p L ^ L / ((1-r L) * r L ^ L)

noncomputable def fragment (m : ℕ) : ℝ := 2 / ((m : ℝ) * (m+1))

noncomputable def depthWeight (m j : ℕ) : ℝ :=
  fragment m * ((m-j+1 : ℕ) : ℝ)

noncomputable def normalizer (m L : ℕ) : ℝ :=
  ∑ j ∈ depths m, ((L-2*j-2 : ℕ) : ℝ) * depthWeight m j / p L ^ span j

noncomputable def scoreOffset (m L : ℕ) : ℝ :=
  Real.log (fragment m / normalizer m L)

noncomputable def partialScore (P : PairRow) {m : ℕ} (g : Word m) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, y P (wordAt g i)

noncomputable def centerScore (P : PairRow) {L : ℕ} (x : Word L)
    (b j : ℕ) : ℝ :=
  partialScore P (stemClasses x b j) j

noncomputable def insideOdds (P : PairRow) (m : ℕ) {L : ℕ} (x : Word L) : ℝ :=
  (∑ bj ∈ candidates m L,
    depthWeight m bj.2 * Real.exp (centerScore P x bj.1 bj.2) /
      p L ^ span bj.2) / normalizer m L

noncomputable def inside (P : PairRow) (m : ℕ) {L : ℕ} (x : Word L) : ℝ :=
  Real.log (insideOdds P m x)

noncomputable def cyk (P : PairRow) (m : ℕ) {L : ℕ} (x : Word L) : ℝ :=
  scoreOffset m L + sSup ((fun bj : ℕ × ℕ => centerScore P x bj.1 bj.2 -
    span bj.2 * Real.log (p L)) '' (candidates m L : Set (ℕ × ℕ)))

noncomputable def uncollapsedOdds (P : PairRow) (m : ℕ) {L : ℕ}
    (x : Word L) (bj : ℕ × ℕ) : ℝ :=
  gamma L * fragment m * Real.exp (centerScore P x bj.1 bj.2) / p L ^ span bj.2

noncomputable def fragmentSum (P : PairRow) (m : ℕ) {L : ℕ} (x : Word L) : ℝ :=
  ∑ bj ∈ candidates m L, ∑ _ ∈ Finset.range (m - bj.2 + 1), uncollapsedOdds P m x bj

noncomputable def fragmentMax (P : PairRow) (m : ℕ) {L : ℕ} (x : Word L) : ℝ :=
  sSup ((uncollapsedOdds P m x) '' (candidates m L : Set (ℕ × ℕ)))

noncomputable def centerExceedance (P : PairRow) (m L : ℕ) (x : ℝ) : ℝ :=
  uniformWord (fun g : Word m => ∃ j ∈ depths m,
    x < partialScore P g j - span j * Real.log (p L))

noncomputable def cumulant (P : PairRow) (t : ℝ) : ℝ :=
  Real.log ((∑ g, Real.exp (t * y P g)) / 4)

noncomputable def tiltedMean (P : PairRow) : ℝ :=
  ∑ g, P.π g * y P g

noncomputable def tiltedVariance (P : PairRow) : ℝ :=
  ∑ g, P.π g * (y P g - tiltedMean P)^2

noncomputable def maxScore (P : PairRow) : ℝ := sSup (Set.range (y P))

noncomputable def bestMass (P : PairRow) : ℝ := by
  classical
  exact (∑ g : Letter, if y P g = maxScore P then (1 : ℝ) else 0) / 4

def nonlattice (P : PairRow) : Prop :=
  ¬ ∃ a d : ℝ, 0 < d ∧ ∀ g, ∃ k : ℤ, y P g = a + d * k

noncomputable def action (P : PairRow) (x : ℝ) : ℝ :=
  sSup (Set.range (fun t : ℝ => t*x - cumulant P t))

noncomputable def rate (P : PairRow) (c x : ℝ) : ℝ :=
  if x ≤ c * tiltedMean P then x else c * action P (x/c)

noncomputable def growth (P : PairRow) (c : ℝ) : ℝ :=
  sSup {x | 0 < x ∧ x < c * maxScore P ∧ rate P c x < 1}

noncomputable def cap (P : PairRow) (c : ℝ) : ℝ :=
  min 1 (1 / (c * tiltedMean P))

noncomputable def tiltedMass (P : PairRow) {n : ℕ} (xs : Word n) : ℝ :=
  ∏ i : Fin n, P.π (xs i)

noncomputable def ladderAverage (P : PairRow) (f : ℝ → ℝ) : ℝ := by
  classical
  exact ∑' k : ℕ, ∑ xs : Word (k+1),
    if (∀ j ∈ depths k, partialScore P xs j ≤ 0) ∧ 0 < partialScore P xs (k+1)
    then tiltedMass P xs * f (partialScore P xs (k+1)) else 0

noncomputable def overshootConstant (P : PairRow) : ℝ :=
  (1 - ladderAverage P (fun h => Real.exp (-h))) / ladderAverage P id

noncomputable def normalCDF (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, Real.exp (-(t^2) / 2) / Real.sqrt (2 * Real.pi)

noncomputable def criticalWindow (P : PairRow) (m : ℕ) (u : ℝ) : ℝ :=
  normalCDF (((m : ℝ) - u / tiltedMean P) /
    (Real.sqrt (tiltedVariance P) * Real.rpow (tiltedMean P) (-3/2) * Real.sqrt u))

noncomputable def fixedVariance (P : PairRow) (m : ℕ) : ℝ :=
  let moment := (∑ g, Real.exp (2 * y P g)) / 4
  ∑ i ∈ depths m, ∑ j ∈ depths m,
    depthWeight m i * depthWeight m j * (moment ^ min i j - 1)

def Geometry (L m : ℕ → ℕ) : Prop :=
  Tendsto L atTop atTop ∧ (∀ n, 1 ≤ m n ∧ 2*m n+3 ≤ L n)

def LogGeometry (L m : ℕ → ℕ) (c : ℝ) : Prop :=
  Geometry L m ∧ 0 < c ∧
    Tendsto (fun n => (m n : ℝ) / Real.log (L n)) atTop (𝓝 c)

def ConvergesInProbability (L : ℕ → ℕ) (value : ∀ n, Word (L n) → ℝ) (x : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n => uniformWord (fun w => ε < |value n w - x|)) atTop (𝓝 0)

/-- Root labels and edge sums in a forest ordered with parents before their children. -/
def forestEncode {n : ℕ} (root : Fin n → Bool) (parent : Fin n → Fin n)
    (x : Word n) : Word n :=
  fun i => if root i then x i else x (parent i) + x i

end PairedStemOdds
