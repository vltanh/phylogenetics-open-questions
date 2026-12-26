import BayesPath.PhaseDiagram

namespace BayesPathChallenge

-- BEGIN SHARED DEFINITIONS
/-- Canonical internal splits, oriented away from taxon 0; entry 0 is a blank slot. -/
def splitMask (s : Fin 26) : Nat :=
  match s.val with
  | 0 => 0
  | 1 => 6
  | 2 => 10
  | 3 => 12
  | 4 => 14
  | 5 => 18
  | 6 => 20
  | 7 => 22
  | 8 => 24
  | 9 => 26
  | 10 => 28
  | 11 => 30
  | 12 => 34
  | 13 => 36
  | 14 => 38
  | 15 => 40
  | 16 => 42
  | 17 => 44
  | 18 => 46
  | 19 => 48
  | 20 => 50
  | 21 => 52
  | 22 => 54
  | 23 => 56
  | 24 => 58
  | _ => 60

/-- A six-leaf unrooted topology has at most three internal splits. Zero slots come first. -/
abbrev Tree := Fin 26 × Fin 26 × Fin 26

def slots (T : Tree) : List (Fin 26) := [T.1, T.2.1, T.2.2]

def compatible (s t : Fin 26) : Prop :=
  splitMask s &&& splitMask t = 0 ∨
  splitMask s &&& splitMask t = splitMask s ∨
  splitMask s &&& splitMask t = splitMask t

instance (s t : Fin 26) : Decidable (compatible s t) := inferInstanceAs
  (Decidable (_ ∨ _ ∨ _))

/-- Sorted distinct nonzero splits forming a laminar family. -/
def Valid (T : Tree) : Prop :=
  T.1 ≤ T.2.1 ∧ T.2.1 ≤ T.2.2 ∧
  (T.1 = 0 ∨ T.1 < T.2.1) ∧ (T.2.1 = 0 ∨ T.2.1 < T.2.2) ∧
  compatible T.1 T.2.1 ∧ compatible T.1 T.2.2 ∧ compatible T.2.1 T.2.2

instance (T : Tree) : Decidable (Valid T) := inferInstanceAs
  (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Full resolution means three internal edges. -/
def Binary (T : Tree) : Prop := Valid T ∧ T.1 ≠ 0

instance (T : Tree) : Decidable (Binary T) := inferInstanceAs (Decidable (_ ∧ _))

def pairs : List (Nat × Nat) :=
  [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4),
   (1,5), (2,3), (2,4), (2,5), (3,4), (3,5), (4,5)]

/-- Two pendant edges plus one for each internal split separating the taxa. -/
def path (T : Tree) (i j : Nat) : Nat :=
  2 + ((slots T).map fun s => if (splitMask s).testBit i != (splitMask s).testBit j
    then 1 else 0).sum

/-- Squared path-difference loss; each unordered pair is counted once. -/
def loss (T U : Tree) : Nat :=
  (pairs.map fun ij => ((path T ij.1 ij.2 : Int) - path U ij.1 ij.2).natAbs ^ 2).sum

/-- The nonbinary tree ((1,2),3,(0,4,5)), expressed by its splits. -/
def target : Tree := (0, 1, 4)

def classA : List Tree := [(1,4,11), (1,4,18), (1,4,19)]
def classB : List Tree := [(1,8,11), (1,15,18), (1,19,22)]

def costA (T : Tree) : Nat := (classA.map (loss T)).sum
def costB (T : Tree) : Nat := (classB.map (loss T)).sum

/-- Each of the three A trees has mass q/3; each B tree has mass (1-q)/3. -/
noncomputable def risk (q : Real) (T : Tree) : Real :=
  (q * costA T + (1 - q) * costB T) / 3

/-- Global Bayes minimization, allowing ties. -/
def IsBayes (q : Real) (T : Tree) : Prop :=
  Valid T ∧ ∀ U : Tree, Valid U → risk q T ≤ risk q U

/-- Unique global minimization over every (possibly unresolved) six-taxon topology. -/
def UniqueBayes (q : Real) (T : Tree) : Prop :=
  Valid T ∧ ∀ U : Tree, Valid U → U ≠ T → risk q T < risk q U
-- END SHARED DEFINITIONS

theorem support_binary : (∀ T ∈ classA ++ classB, Binary T) ∧
    Valid target ∧ ¬Binary target := by
  exact BayesPath.support_binary

theorem support_distinct : (classA ++ classB).Nodup := by
  exact BayesPath.support_distinct

theorem target_costs : costA target = 24 ∧ costB target = 39 := by
  exact BayesPath.target_costs

theorem support_costs :
    (∀ T ∈ classA, costA T = 16 ∧ costB T = 43) ∧
    (∀ T ∈ classB, costA T = 43 ∧ costB T = 32) := by
  exact BayesPath.support_costs

theorem frontier_certificate : ∀ T : Tree, Valid T →
    T ∈ classA ∨ T = target ∨ T ∈ classB ∨
      (24 ≤ costA T ∧ 39 ≤ costB T ∧ 83 ≤ costA T + costB T) := by
  exact BayesPath.frontier_certificate

theorem unique_iff (q : Real) :
    UniqueBayes q target ↔ 7/26 < q ∧ q < 1/3 := by
  exact BayesPath.unique_iff q

theorem risk_gap (T : Tree) (hT : Valid T) (hne : T ≠ target) :
    risk (2/7) target + 1/7 ≤ risk (2/7) T := by
  exact BayesPath.risk_gap T hT hne

theorem nonbinary_counterexample :
    (0 : Real) ≤ 2/7 ∧ (2/7 : Real) ≤ 1 ∧
    (∀ T ∈ classA ++ classB, Binary T) ∧
    UniqueBayes (2/7) target ∧ ¬Binary target := by
  exact BayesPath.nonbinary_counterexample

theorem phase_diagram (q : Real) (T : Tree) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsBayes q T ↔
      (T ∈ classB ∧ q ≤ 7/26) ∨
      (T = target ∧ 7/26 ≤ q ∧ q ≤ 1/3) ∨
      (T ∈ classA ∧ 1/3 ≤ q) := by
  exact BayesPath.phase_diagram q T hq0 hq1

end BayesPathChallenge
