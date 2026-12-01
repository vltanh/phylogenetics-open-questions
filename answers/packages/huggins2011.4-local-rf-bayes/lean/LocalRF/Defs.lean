import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic

/-! Finite compatible split systems, with literal symmetric-difference distance.
The paper uses D = 2 d_RF, so its raw cap C equals twice Huggins et al.'s K.
No binary-output restriction is imposed. -/

namespace LocalRF

open Finset

noncomputable section

variable {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]

-- BEGIN SHARED DEFINITIONS
def Feasible (compat : F → F → Prop) (T : Finset F) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a ≠ b → compat a b

def mismatch (T U : Finset F) (s : F) : ℝ :=
  if s ∈ T then (if s ∈ U then 0 else 1) else (if s ∈ U then 1 else 0)

def dist (T U : Finset F) : ℝ := ∑ s, mismatch T U s

def mask (p : I → ℝ) (A : Finset I) (i : I) : ℝ := if i ∈ A then p i else 0

def mass (p : I → ℝ) (A : Finset I) : ℝ := ∑ i, mask p A i

def support (p : I → ℝ) (trees : I → Finset F) (A : Finset I) (s : F) : ℝ :=
  ∑ i, if s ∈ trees i then mask p A i else 0

def majority (p : I → ℝ) (trees : I → Finset F) (A : Finset I) : Finset F :=
  by classical exact univ.filter (fun s => mass p A < 2 * support p trees A s)

def weakMajority (p : I → ℝ) (trees : I → Finset F) (A : Finset I) : Finset F :=
  by classical exact univ.filter (fun s => mass p A ≤ 2 * support p trees A s)

def coordRisk (p : I → ℝ) (trees : I → Finset F) (A : Finset I)
    (T : Finset F) (s : F) : ℝ :=
  if s ∈ T then mass p A - support p trees A s else support p trees A s

def linearRisk (p : I → ℝ) (trees : I → Finset F) (A : Finset I)
    (T : Finset F) : ℝ := ∑ i, mask p A i * dist T (trees i)

def medianCost (p : I → ℝ) (trees : I → Finset F) (A : Finset I) : ℝ :=
  ∑ s, min (support p trees A s) (mass p A - support p trees A s)

def MedianRule (p : I → ℝ) (trees : I → Finset F) (A : Finset I)
    (T : Finset F) : Prop :=
  ∀ s, if s ∈ T then mass p A ≤ 2 * support p trees A s
       else 2 * support p trees A s ≤ mass p A

def risk (p : I → ℝ) (trees : I → Finset F) (C : ℝ) (T : Finset F) : ℝ :=
  ∑ i, p i * min (dist T (trees i)) C

def retainedRisk (p : I → ℝ) (trees : I → Finset F) (C : ℝ)
    (A : Finset I) (T : Finset F) : ℝ :=
  linearRisk p trees A T + C * (mass p univ - mass p A)

def envelope (p : I → ℝ) (trees : I → Finset F) (C : ℝ) (A : Finset I) : ℝ :=
  medianCost p trees A + C * (mass p univ - mass p A)

def active (trees : I → Finset F) (C : ℝ) (T : Finset F) : Finset I :=
  by classical exact univ.filter (fun i => dist T (trees i) < C)

def Clique (trees : I → Finset F) (C : ℝ) (A : Finset I) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → dist (trees i) (trees j) < 2 * C

/-- The risk comparison predicate. A Bayes tree must also satisfy `Feasible compat T`. -/
def Optimal (p : I → ℝ) (trees : I → Finset F) (compat : F → F → Prop)
    (C : ℝ) (T : Finset F) : Prop :=
  ∀ U, Feasible compat U → risk p trees C T ≤ risk p trees C U

def observed (trees : I → Finset F) : Finset F := univ.biUnion trees

/-- A split is represented by its side not containing the fixed anchor taxon. -/
def CanonicalSplit (X : Type*) [Fintype X] [DecidableEq X] (anchor : X) :=
  {s : Finset X // 2 ≤ s.card ∧ s.card + 2 ≤ Fintype.card X ∧ anchor ∉ s}

def SplitCompatible {X : Type*} [Fintype X] [DecidableEq X] {anchor : X}
    (s t : CanonicalSplit X anchor) : Prop :=
  s.val ⊆ t.val ∨ t.val ⊆ s.val ∨ Disjoint s.val t.val

def quartetTrees (i : Fin 3) : Finset (Fin 3) := {i}

def quartetWeights (_ : Fin 3) : ℝ := 1 / 3
-- END SHARED DEFINITIONS

end
end LocalRF
