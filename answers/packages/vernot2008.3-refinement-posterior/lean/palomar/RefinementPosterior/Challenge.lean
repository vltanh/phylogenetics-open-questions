import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace RefinementPosteriorChallenge

abbrev Taxa := Finset ℕ

inductive Resolution where
  | leaf (a : ℕ)
  | fork (left right : Resolution)
  deriving DecidableEq

def leaves : Resolution → Taxa
  | .leaf a => {a}
  | .fork l r => leaves l ∪ leaves r

def clades : Resolution → Finset Taxa
  | .leaf a => {{a}}
  | .fork l r => insert (leaves l ∪ leaves r) (clades l ∪ clades r)

def Canonical : Resolution → Prop
  | .leaf _ => True
  | .fork l r =>
    Canonical l ∧ Canonical r ∧ Disjoint (leaves l) (leaves r) ∧
    ∃ a ∈ leaves l, ∀ b ∈ leaves r, a < b

def Candidates (U : Taxa) : ℕ → Finset Resolution
  | 0 => U.image Resolution.leaf
  | n + 1 => U.image Resolution.leaf ∪
    ((Candidates U n).product (Candidates U n)).image
      (fun p => Resolution.fork p.1 p.2)

noncomputable def refinements (U : Taxa) : Finset Resolution := by
  classical
  exact (Candidates U U.card).filter (fun r => Canonical r ∧ leaves r = U)

def LCA (r : Resolution) (X C : Taxa) : Prop :=
  C ∈ clades r ∧ X ⊆ C ∧ ∀ D ∈ clades r, X ⊆ D → C ⊆ D

def DupCall (r : Resolution) (A B : Taxa) : Prop :=
  ∃ C, LCA r (A ∪ B) C ∧ (LCA r A C ∨ LCA r B C)

def SortHere (A B C E : Taxa) : Prop :=
  (A ⊆ C ∧ B ⊆ E) ∨ (A ⊆ E ∧ B ⊆ C)

def Sorts (A B : Taxa) : Resolution → Prop
  | .leaf _ => False
  | .fork l r => SortHere A B (leaves l) (leaves r) ∨
    (A ∪ B ⊆ leaves l ∧ Sorts A B l) ∨
    (A ∪ B ⊆ leaves r ∧ Sorts A B r)

structure Observation where
  left : Taxa
  right : Taxa
  likeDup : ℚ
  likeSort : ℚ

def observed (e : Observation) : Taxa := e.left ∪ e.right

def ValidObservation (e : Observation) : Prop :=
  e.left.Nonempty ∧ e.right.Nonempty ∧ 0 ≤ e.likeDup ∧ 0 ≤ e.likeSort

inductive Prior where
  | PDA
  | YHK
  deriving DecidableEq

def interleaving (p : Prior) (C E : Taxa) : ℕ :=
  match p with
  | .PDA => 1
  | .YHK => Nat.choose (C.card + E.card - 2) (C.card - 1)

def priorWeight (p : Prior) : Resolution → ℕ
  | .leaf _ => 1
  | .fork l r => interleaving p (leaves l) (leaves r) * priorWeight p l * priorWeight p r

def pdaCount (n : ℕ) : ℕ := ∏ i ∈ Finset.range (n - 1), (2 * i + 1)

def yhkCount (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, (Nat.choose (i + 1) 2).max 1

/-- The arguments are the parent clade and its two unordered parts. -/
abbrev SplitFactor := Taxa → Taxa → Taxa → ℚ

def SymmetricFactor (η : SplitFactor) : Prop := ∀ D C E, η D C E = η D E C

def treeFactor (η : SplitFactor) : Resolution → ℚ
  | .leaf _ => 1
  | .fork l r => η (leaves l ∪ leaves r) (leaves l) (leaves r) *
    treeFactor η l * treeFactor η r

noncomputable def filters (E : List Observation) (U : Taxa) : List Observation := by
  classical
  exact E.filter (fun e => decide (observed e ⊆ U))

noncomputable def observationWeight (e : Observation) (r : Resolution) : ℚ := by
  classical
  exact if Sorts e.left e.right r then e.likeSort else e.likeDup

noncomputable def weight (p : Prior) (E : List Observation) (η : SplitFactor)
    (r : Resolution) : ℚ :=
  (priorWeight p r : ℚ) * treeFactor η r *
    ((filters E (leaves r)).map (fun e => observationWeight e r)).prod

noncomputable def partitionMass (p : Prior) (E : List Observation) (η : SplitFactor)
    (U : Taxa) : ℚ :=
  ∑ r ∈ refinements U, weight p E η r

noncomputable def successMass (p : Prior) (E : List Observation) (η : SplitFactor)
    (U A B : Taxa) : ℚ := by
  classical
  exact ∑ r ∈ refinements U, if Sorts A B r then weight p E η r else 0

noncomputable def splitSides (D : Taxa) : Finset Taxa := by
  classical
  exact D.powerset.filter (fun C =>
    C.Nonempty ∧ C ≠ D ∧ ∃ a ∈ C, ∀ b ∈ D \ C, a < b)

def Anchored (e : Observation) (D C E : Taxa) : Prop :=
  observed e ⊆ D ∧ ¬ Disjoint (observed e) C ∧ ¬ Disjoint (observed e) E

noncomputable def omega (p : Prior) (obs : List Observation) (η : SplitFactor)
    (D C E : Taxa) : ℚ := by
  classical
  exact (interleaving p C E : ℚ) * η D C E *
    ((obs.filter (fun e => decide (Anchored e D C E))).map
        (fun e => if SortHere e.left e.right C E then e.likeSort else e.likeDup)).prod

noncomputable def outsideStep (p : Prior) (obs : List Observation) (η : SplitFactor)
    (U D : Taxa) (O : Taxa → ℚ) : ℚ := by
  classical
  exact ∑ P ∈ U.powerset, ∑ C ∈ splitSides P,
    let E := P \ C
    let amount := O P * omega p obs η P C E
    if D = C then amount * partitionMass p obs η E
    else if D = E then amount * partitionMass p obs η C else 0

def Outside (p : Prior) (obs : List Observation) (η : SplitFactor)
    (U : Taxa) (O : Taxa → ℚ) : Prop :=
  O U = 1 ∧ ∀ D, D.Nonempty → D ⊂ U → O D = outsideStep p obs η U D O

noncomputable def anchoredSuccess (p : Prior) (obs : List Observation) (η : SplitFactor)
    (U A B : Taxa) (O : Taxa → ℚ) : ℚ := by
  classical
  exact ∑ D ∈ U.powerset, ∑ C ∈ splitSides D,
    let E := D \ C
    if A ∪ B ⊆ D ∧ SortHere A B C E then
      O D * omega p obs η D C E * partitionMass p obs η C * partitionMass p obs η E
    else 0


/-- Lemma 1: the binary LCA duplication call is complementary to the sorting split. -/
theorem sortingIffNoDup {r : Resolution} {A B : Taxa}
    (hr : Canonical r) (ha : A.Nonempty) (hb : B.Nonempty)
    (hm : A ∪ B ⊆ leaves r) :
    Sorts A B r ↔ ¬ DupCall r A B := by
  sorry

theorem priorTotals {U : Taxa} (hne : U.Nonempty) :
    partitionMass Prior.PDA [] (fun _ _ _ => 1) U = pdaCount U.card ∧
    partitionMass Prior.YHK [] (fun _ _ _ => 1) U = yhkCount U.card := by
  sorry

theorem singlePDA {U A B : Taxa}
    (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B) (hm : A ∪ B ⊆ U) :
    successMass Prior.PDA [] (fun _ _ _ => 1) U A B /
        partitionMass Prior.PDA [] (fun _ _ _ => 1) U =
      (pdaCount A.card : ℚ) * (pdaCount B.card : ℚ) / (pdaCount (A.card + B.card) : ℚ) := by
  sorry

theorem singleYHK {U A B : Taxa}
    (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B) (hm : A ∪ B ⊆ U) :
    successMass Prior.YHK [] (fun _ _ _ => 1) U A B /
        partitionMass Prior.YHK [] (fun _ _ _ => 1) U =
      2 / (((A.card + B.card - 1) * Nat.choose (A.card + B.card) A.card : ℕ) : ℚ) := by
  sorry

theorem singletonMass {p : Prior} {obs : List Observation} {η : SplitFactor} {a : ℕ}
    (hv : ∀ e ∈ obs, ValidObservation e) :
    partitionMass p obs η {a} = ((filters obs {a}).map Observation.likeDup).prod := by
  sorry

theorem insideRecurrence {p : Prior} {obs : List Observation} {η : SplitFactor} {D : Taxa}
    (hv : ∀ e ∈ obs, ValidObservation e) (hη : SymmetricFactor η) (hD : 2 ≤ D.card) :
    partitionMass p obs η D =
      ∑ C ∈ splitSides D,
        let E := D \ C
        omega p obs η D C E * partitionMass p obs η C * partitionMass p obs η E := by
  sorry

/-- The mass of the root part is the quantity used by the sampling step. -/
theorem rootSplitMass {p : Prior} {obs : List Observation} {η : SplitFactor} {D C : Taxa}
    (hv : ∀ e ∈ obs, ValidObservation e) (hη : SymmetricFactor η) (hc : C ∈ splitSides D) :
    (∑ r ∈ refinements D,
      match r with
      | .leaf _ => 0
      | .fork l _ => if leaves l = C then weight p obs η r else 0) =
      omega p obs η D C (D \ C) * partitionMass p obs η C * partitionMass p obs η (D \ C) := by
  sorry

theorem outsideMarginal {p : Prior} {obs : List Observation} {η : SplitFactor}
    {U A B : Taxa} {O : Taxa → ℚ}
    (hv : ∀ e ∈ obs, ValidObservation e) (hη : SymmetricFactor η)
    (ha : A.Nonempty) (hb : B.Nonempty) (hm : A ∪ B ⊆ U)
    (ho : Outside p obs η U O) :
    successMass p obs η U A B = anchoredSuccess p obs η U A B O := by
  sorry

end RefinementPosteriorChallenge
