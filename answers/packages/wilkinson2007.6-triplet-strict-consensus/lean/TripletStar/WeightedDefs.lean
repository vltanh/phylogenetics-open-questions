module

public import TripletStar.Defs

@[expose] public section
namespace TripletStar

/-- A presentation consists of a binary refinement and the retained clusters. -/
structure Candidate where
  tree : Tree
  keep : Mask → Bool

def Candidate.full (u : Candidate) : Prop := Valid u.tree ∧ leaves u.tree = 63

def Candidate.clade (u : Candidate) (F : Mask) : Prop := HasClade u.tree F ∧ u.keep F = true

def Candidate.value (u : Candidate) (P : List Tree) : Nat := retainedProfileScore P u.tree u.keep

def Candidate.optimal (u : Candidate) (P : List Tree) : Prop :=
  u.full ∧ ∀ v : Candidate, v.full → v.value P ≤ u.value P

def binary (t : Tree) : Candidate := ⟨t, fun _ => true⟩

def allStar (P : List Tree) (q : Triple) : Prop :=
  ∃ F, (∀ u : Candidate, u.optimal P → u.clade F) ∧ Separates F q

def sameClusters (u v : Candidate) : Prop :=
  ∀ F, Nontrivial F → (u.clade F ↔ v.clade F)

/-- No fork in a proper tree has an empty child. -/
def Proper : Tree → Prop
  | .empty => False
  | .leaf _ => True
  | .fork l r => Proper l ∧ Proper r

def Proper.decide : (t : Tree) → Decidable (Proper t)
  | .empty => isFalse id
  | .leaf _ => isTrue trivial
  | .fork l r => by
    letI := Proper.decide l
    letI := Proper.decide r
    exact inferInstanceAs (Decidable (Proper l ∧ Proper r))

instance (t : Tree) : Decidable (Proper t) := Proper.decide t

/-- Binary inputs on the same leaf set with distinct sets of nontrivial clusters. -/
def DistinctInputs (P : List Tree) : Prop :=
  (∀ t ∈ P, Valid t ∧ Proper t ∧ leaves t = 63) ∧
  P.Pairwise (fun t u => ¬ SameTopology t u)

def Contradicts (t : Tree) : Prop := ¬ Displays t (0, 2, 1) ∧
  (Displays t (0, 1, 2) ∨ Displays t (1, 2, 0))

def treeA : Tree :=
  .fork (.fork (.leaf 1) (.fork (.leaf 0) (.leaf 3))) (.fork (.leaf 4) (.fork (.leaf 2) (.leaf 5)))
def treeB : Tree :=
  .fork (.fork (.fork (.fork (.leaf 1) (.leaf 3)) (.leaf 5)) (.leaf 2)) (.fork (.leaf 0) (.leaf 4))
def treeC : Tree :=
  .fork (.fork (.fork (.leaf 1) (.fork (.fork (.leaf 0) (.leaf 4)) (.leaf 5))) (.leaf 2)) (.leaf 3)
def center : Tree :=
  .fork (.fork (.leaf 1) (.leaf 3)) (.fork (.fork (.leaf 0) (.leaf 4)) (.fork (.leaf 2) (.leaf 5)))

def panel : List Tree := [treeA, treeB, treeC]
def copies (a b c : Nat) : List Tree :=
  List.replicate a treeA ++ List.replicate b treeB ++ List.replicate c treeC

def centerScore (a b c : Nat) : Nat := 11 * a + 10 * b + 11 * c
def voterScore (a b c : Nat) : Nat := 5 * (a + b + c) + 15 * max a (max b c)


def treeD : Tree :=
  .fork (.fork (.leaf 0) (.leaf 5)) (.fork (.fork (.leaf 1) (.leaf 3)) (.fork (.leaf 2) (.leaf 4)))
def treeE : Tree :=
  .fork (.fork (.fork (.leaf 0) (.fork (.leaf 1) (.leaf 2))) (.leaf 4)) (.fork (.leaf 3) (.leaf 5))

/-- The indices 0 to 7 are subsets of the panel. The remaining indices
    append D and then E, respectively. -/
def selection (i : Fin 10) : List Tree :=
  match i.val with
  | 1 => [treeA]
  | 2 => [treeB]
  | 3 => [treeA, treeB]
  | 4 => [treeC]
  | 5 => [treeA, treeC]
  | 6 => [treeB, treeC]
  | 7 => panel
  | 8 => panel ++ [treeD]
  | 9 => panel ++ [treeD, treeE]
  | _ => []

def selectedWeights (i : Fin 10) : List (Triple × Nat) :=
  (validTriples.map fun q => (q, supportFor (selection i) q)).filter fun qw => decide (qw.2 ≠ 0)

def cut (i : Fin 10) (A B : Mask) : Nat :=
  ((selectedWeights i).map fun qw => qw.2 * if Cross qw.1 A B then 1 else 0).sum

def total (i : Fin 10) : Tree → Nat
  | .empty => 0
  | .leaf _ => 0
  | .fork l r => total i l + total i r + cut i (leaves l) (leaves r)

def budget (i : Fin 10) (A : Mask) : Nat :=
  let row : List Nat := match i.val with
    | 1 => [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 4, 0, 0, 0, 1, 0, 1, 1, 4, 0, 1, 1, 4, 1, 4, 4, 10, 0,
            0, 0, 1, 0, 1, 1, 4, 0, 1, 1, 4, 1, 4, 4, 10, 0, 1, 1, 4, 1, 4, 4, 10, 1, 4, 4, 10, 4, 10, 10, 20]
    | 2 => [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 4, 0, 0, 0, 1, 0, 1, 1, 4, 0, 1, 1, 4, 1, 4, 4, 10, 0,
            0, 0, 1, 0, 1, 1, 4, 0, 1, 1, 4, 1, 4, 4, 10, 0, 1, 1, 4, 1, 4, 4, 10, 1, 4, 4, 10, 4, 10, 10, 20]
    | 3 => [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 2, 5, 0, 0, 0, 1, 0, 1, 1, 4, 0, 1, 2, 5, 1, 4, 6, 12, 0,
            0, 0, 1, 0, 2, 1, 5, 0, 1, 2, 5, 1, 5, 6, 13, 0, 1, 1, 4, 2, 6, 5, 12, 1, 4, 6, 12, 5, 12, 14, 25]
    | 4 => [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 4, 0, 0, 0, 1, 0, 1, 1, 4, 0, 1, 1, 4, 1, 4, 4, 10, 0,
            0, 0, 1, 0, 1, 1, 4, 0, 1, 1, 4, 1, 4, 4, 10, 0, 1, 1, 4, 1, 4, 4, 10, 1, 4, 4, 10, 4, 10, 10, 20]
    | 5 => [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 1, 1, 5, 0, 0, 0, 1, 0, 1, 1, 5, 0, 1, 1, 4, 2, 5, 5, 12, 0,
            0, 0, 1, 0, 1, 1, 5, 0, 1, 1, 4, 2, 5, 5, 12, 0, 1, 2, 5, 1, 4, 5, 12, 2, 5, 6, 12, 7, 13, 14, 25]
    | 6 => [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 4, 0, 0, 0, 2, 0, 2, 1, 6, 0, 2, 1, 6, 1, 6, 4, 13, 0,
            0, 0, 1, 0, 1, 2, 5, 0, 1, 1, 4, 1, 4, 5, 11, 0, 2, 1, 6, 1, 6, 5, 14, 1, 6, 4, 13, 4, 13, 11, 25]
    | 7 => [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 1, 2, 6, 0, 0, 0, 2, 0, 2, 1, 7, 0, 2, 2, 7, 2, 7, 7, 15, 0,
            0, 0, 1, 0, 2, 2, 6, 0, 1, 2, 5, 2, 6, 7, 15, 0, 2, 2, 7, 2, 8, 6, 16, 2, 7, 8, 17, 8, 18, 18, 32]
    | 8 => [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 3, 9, 0, 0, 0, 2, 0, 2, 2, 7, 0, 2, 3, 9, 3, 8, 11, 21,
            0, 0, 0, 2, 0, 2, 2, 8, 0, 2, 3, 9, 2, 7, 9, 20, 0, 2, 2, 8, 2, 8, 7, 18, 2, 8, 10, 22, 9, 20, 23,
            40]
    | 9 => [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 2, 3, 10, 0, 0, 0, 2, 0, 2, 2, 9, 0, 3, 3, 10, 4, 11, 12,
            24, 0, 0, 0, 2, 0, 2, 2, 9, 0, 2, 3, 9, 2, 8, 10, 22, 0, 3, 2, 9, 2, 9, 8, 21, 2, 10, 10, 24, 10,
            24, 24, 44]
    | _ => []
  row[A.val]?.getD 0

def blocks : List (Fin 10) := [7,8,9]
def tolerance (i : Fin 10) : Nat := if i = 7 then 1 else 0

def internal : List Mask := [10, 17, 36, 53]
def centerPart (A : Mask) : Prop := A = 0 ∨ HasClade center A
instance (A : Mask) : Decidable (centerPart A) := inferInstanceAs (Decidable (_ ∨ _))

/-- Every presentation catching up to the reference, with a bounded bonus, shares its clusters. -/
def Stable (P : List Tree) (w : Tree) (R : Nat) : Prop :=
  ∀ b : Candidate → Nat, (∀ u, u.full → b u ≤ R) →
  ∀ u : Candidate, u.full → (binary w).value P + b (binary w) ≤ u.value P + b u →
    sameClusters u (binary w)

end TripletStar
