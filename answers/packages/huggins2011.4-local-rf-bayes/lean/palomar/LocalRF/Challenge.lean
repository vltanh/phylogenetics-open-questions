import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic

/- Independent specification; intentional proof holes only here. -/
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

namespace LocalRFChallenge

open Finset LocalRF
open scoped symmDiff

variable {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]

theorem dist_eq_card (T U : Finset F) : dist T U = ((T ∆ U).card : ℝ) := by
  sorry

theorem majority_feasible (p : I → ℝ) (trees : I → Finset F)
    (compat : F → F → Prop) (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i, Feasible compat (trees i)) (A : Finset I) :
    Feasible compat (majority p trees A) := by
  sorry

theorem medianCost_le (p : I → ℝ) (trees : I → Finset F)
    (A : Finset I) (T : Finset F) :
    medianCost p trees A ≤ linearRisk p trees A T := by
  sorry

theorem linearRisk_eq_iff (p : I → ℝ) (trees : I → Finset F)
    (A : Finset I) (T : Finset F) :
    linearRisk p trees A T = medianCost p trees A ↔ MedianRule p trees A T := by
  sorry

theorem rule_iff_between (p : I → ℝ) (trees : I → Finset F)
    (A : Finset I) (T : Finset F) :
    MedianRule p trees A T ↔
      majority p trees A ⊆ T ∧ T ⊆ weakMajority p trees A := by
  sorry

theorem active_clique (trees : I → Finset F) (C : ℝ) (T : Finset F) :
    Clique trees C (active trees C T) := by
  sorry

theorem optimal_active_certificate (p : I → ℝ) (trees : I → Finset F)
    (compat : F → F → Prop) (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i, Feasible compat (trees i)) (C : ℝ) (T : Finset F)
    (hopt : Optimal p trees compat C T) :
    MedianRule p trees (active trees C T) T ∧
      (∀ A, envelope p trees C (active trees C T) ≤ envelope p trees C A) := by
  sorry

theorem optimal_iff_clique_consensus (p : I → ℝ) (trees : I → Finset F)
    (compat : F → F → Prop) (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i, Feasible compat (trees i)) (C : ℝ) (T : Finset F)
    (_hT : Feasible compat T) :
    Optimal p trees compat C T ↔
      ∃ A, Clique trees C A ∧ MedianRule p trees A T ∧
        ∀ B, Clique trees C B → envelope p trees C A ≤ envelope p trees C B := by
  sorry

theorem optimal_observed_ball (p : I → ℝ) (trees : I → Finset F)
    (compat : F → F → Prop) (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i, Feasible compat (trees i)) (C : ℝ) (hC : 0 < C)
    (j : I) (hpj : 0 < p j) (T : Finset F) (_hT : Feasible compat T)
    (hopt : Optimal p trees compat C T) :
    T ⊆ observed trees ∧ ∃ i, 0 < p i ∧ dist T (trees i) < C := by
  sorry

theorem retained_mass_monotone (p : I → ℝ) (trees : I → Finset F)
    (C D : ℝ) (hCD : C < D) (A B : Finset I)
    (hC : envelope p trees C A ≤ envelope p trees C B)
    (hD : envelope p trees D B ≤ envelope p trees D A) :
    mass p A ≤ mass p B := by
  sorry

theorem uniform_mass (A : Finset I) : mass (fun _ : I => (1 : ℝ)) A = (A.card : ℝ) := by
  sorry

theorem phylogenetic_majority {X : Type*} [Fintype X] [DecidableEq X] (anchor : X)
    [Fintype (CanonicalSplit X anchor)] [DecidableEq (CanonicalSplit X anchor)]
    (p : I → ℝ) (trees : I → Finset (CanonicalSplit X anchor))
    (hp : ∀ i, 0 ≤ p i) (ht : ∀ i, Feasible SplitCompatible (trees i)) (A : Finset I) :
    Feasible SplitCompatible (majority p trees A) := by
  sorry

theorem quartet_star_risk (C : ℝ) :
    risk quartetWeights quartetTrees C ∅ = min 1 C := by
  sorry

theorem quartet_binary_risk (C : ℝ) (i : Fin 3) (hC : 0 ≤ C) :
    risk quartetWeights quartetTrees C {i} = (2 / 3 : ℝ) * min 2 C := by
  sorry

theorem quartet_boundary (C : ℝ) (hC : 0 < C) :
    min 1 C ≤ (2 / 3 : ℝ) * min 2 C ↔ (3 / 2 : ℝ) ≤ C := by
  sorry

end LocalRFChallenge
