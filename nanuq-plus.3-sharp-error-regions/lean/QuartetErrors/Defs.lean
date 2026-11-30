import Mathlib

/-! Pure definitions shared by the paper, proof library, and Palomar statements. -/
namespace QuartetErrors

abbrev Vec := Fin 3 → ℝ
abbrev Channel := Fin 3 → Fin 3 → ℝ

def total (p : Vec) : ℝ := p 0 + p 1 + p 2

def Prob (p : Vec) : Prop := (∀ i, 0 ≤ p i) ∧ total p = 1

def Stochastic (M : Channel) : Prop := ∀ i, Prob (M i)

def ErrorBound (e : ℝ) (M : Channel) : Prop := ∀ i, 1 - e ≤ M i i

def applyChannel (M : Channel) (p : Vec) : Vec :=
  fun j => p 0 * M 0 j + p 1 * M 1 j + p 2 * M 2 j

def Reachable (e : ℝ) (p q : Vec) : Prop :=
  ∃ M, Stochastic M ∧ ErrorBound e M ∧ applyChannel M p = q

def reset (e : ℝ) (r : Vec) : Channel :=
  fun i j => (if i = j then 1 - e else 0) + e * r j

def spoke (t : ℝ) : Vec := ![1 - 2 * t, t, t]

def IntervalFeasible (e L U : ℝ) (q : Vec) : Prop :=
  ∃ t, L ≤ t ∧ t ≤ U ∧ Reachable e (spoke t) q

/-- The two minor topologies agree; the major topology is coordinate zero. -/
def TreeFeasible (e : ℝ) (q : Vec) : Prop := IntervalFeasible e 0 (1 / 3) q

/-- Equality of coordinates one and two, including the anomalous half of the line. -/
def CutFeasible (e : ℝ) (q : Vec) : Prop := IntervalFeasible e 0 (1 / 2) q

/-- Permutations putting each of the three possible major coordinates first. -/
def rotate (q : Vec) : Vec := ![q 1, q 2, q 0]

def AnyTreeFeasible (e : ℝ) (q : Vec) : Prop :=
  TreeFeasible e q ∨ TreeFeasible e (rotate q) ∨ TreeFeasible e (rotate (rotate q))

def AnyCutFeasible (e : ℝ) (q : Vec) : Prop :=
  CutFeasible e q ∨ CutFeasible e (rotate q) ∨ CutFeasible e (rotate (rotate q))

def treeMargin (q : Vec) : ℝ :=
  min (max |q 1 - q 2| (1 - 3 * q 0))
    (min (max |q 2 - q 0| (1 - 3 * q 1))
      (max |q 0 - q 1| (1 - 3 * q 2)))

def cutMargin (q : Vec) : ℝ :=
  min |q 1 - q 2| (min |q 2 - q 0| |q 0 - q 1|)

def Box (eta : ℝ) (q z : Vec) : Prop := ∀ i, |z i - q i| ≤ eta

/-- Standard one-lineage 4-cycle CF formula; a,b are coalescent survival factors. -/
def fourCycle (g a b : ℝ) : Vec :=
  ![(1 - g) * (1 - 2 * a / 3) + g * b / 3,
    (1 - g) * a / 3 + g * (1 - 2 * b / 3),
    (1 - g) * a / 3 + g * b / 3]

end QuartetErrors
