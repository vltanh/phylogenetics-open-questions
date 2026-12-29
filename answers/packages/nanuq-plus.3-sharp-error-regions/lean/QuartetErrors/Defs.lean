module

public import Mathlib

@[expose] public section

/-! Pure definitions shared by the paper, proof library, and Palomar statements. -/
noncomputable section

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

/-- The central CF vector and the equality line with exceptional coordinate k. -/
def uniform : Vec := fun _ => 1 / 3

def OnLine (k : Fin 3) (p : Vec) : Prop :=
  if k = 0 then p 1 = p 2 else if k = 1 then p 0 = p 2 else p 0 = p 1

def OnRay (k : Fin 3) (p : Vec) : Prop := OnLine k p ∧ ∀ j, p j ≤ p k

def CutPoint (p : Vec) : Prop := Prob p ∧ ∃ k, OnLine k p

def TreePoint (p : Vec) : Prop := Prob p ∧ ∃ k, OnRay k p

/-- Parameter a is the displacement from uniform toward the k-th simplex vertex. -/
def rayPoint (k : Fin 3) (a : ℝ) : Vec :=
  fun j => if j = k then (1 + 2 * a) / 3 else (1 - a) / 3

def center (M : Channel) : Vec := applyChannel M uniform

def CutPreserving (M : Channel) : Prop :=
  ∀ p, CutPoint p → CutPoint (applyChannel M p)

def TreePreserving (M : Channel) : Prop :=
  ∀ p, TreePoint p → TreePoint (applyChannel M p)

def CutCollapse (M : Channel) : Prop := ∃ k, ∀ i, OnLine k (M i)

def TreeCollapse (M : Channel) : Prop := ∃ k, ∀ i, OnRay k (M i)

/-- All six permutations of three coordinates, in lexicographic order. -/
def permIndex (s : Fin 6) : Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]] s

def scaledPerm (a : ℝ) (s : Fin 6) : Channel := fun i => rayPoint (permIndex s i) a

/-- Twelve indexed probes, comprising ten distinct vectors because a=0 is shared. -/
def ProbePasses (H : Vec → Prop) (M : Channel) : Prop :=
  ∀ i : Fin 3, ∀ n : Fin 4, H (applyChannel M (rayPoint i ((n.val : ℝ) / 3)))

/-- Sharp tree-preservation cutoff example. -/
def treeCutoffChannel : Channel := ![![1, 0, 0], uniform, uniform]

end QuartetErrors
