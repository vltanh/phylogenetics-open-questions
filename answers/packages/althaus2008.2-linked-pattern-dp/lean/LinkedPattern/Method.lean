module

public import LinkedPattern.Defs

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

def hamming {X A : Type*} [DecidableEq A] (C : List (X → A)) (x y : X) : ℕ :=
  (C.map (fun col => costChange (col x) (col y))).sum

/-- An execution of Prim's algorithm from the growing set S, with its remaining cost. -/
inductive Prim {X A : Type*} [DecidableEq X] [DecidableEq A] (C : List (X → A))
    (T : Finset X) : Finset X → ℕ → Prop
  | done : Prim C T T 0
  | add {S : Finset X} {x y : X} {d : ℕ} (hx : x ∈ S) (hy : y ∈ T) (fresh : y ∉ S)
      (least : ∀ u ∈ S, ∀ v ∈ T, v ∉ S → hamming C x y ≤ hamming C u v)
      (rest : Prim C T (insert y S) d) : Prim C T S (hamming C x y + d)

abbrev CostPair := ℕ × ℕ
abbrev Block := CostPair × List CostPair
abbrev Transfer := Bool → Bool → ℚ
abbrev VectorCost := Bool → ℚ

def siteTransfer (α : ℚ) (x : CostPair) (a b : Bool) :=
  (byParent x b : ℚ) + α * (if a = b then 0 else 1)

def advance (v : VectorCost) (M : Transfer) (b : Bool) :=
  min (v false + M false b) (v true + M true b)

def product (M N : Transfer) (a b : Bool) := advance (M a) N b

def table (α : ℚ) (b : Block) :=
  b.2.foldl (fun v x => product v (siteTransfer α x)) (siteTransfer α b.1)

def blocksList (B : List Block) := B.flatMap fun b => b.1 :: b.2

def scan (α : ℚ) (B : List Block) :=
  let v := B.foldl (fun z b => advance z (table α b)) (fun _ => 0)
  min (v false) (v true)

def freeTag {X A : Type*} [Fintype A] (col : X → A) : X ⊕ Bool → Finset A
  | .inl x => {col x}
  | .inr _ => univ

def baseline {X A : Type*} [Fintype A] [DecidableEq A] (N : Network X) (col : X → A) :=
  (fitch (fun x => {col x}) N.recombinant).2 + rootValue (freeTag col) N.backbone

def delta {X A : Type*} [Fintype A] [DecidableEq A] (N : Network X) (col : X → A) (k : Bool) :=
  taggedSite N col k - baseline N col

def strip {X A : Type*} [Fintype A] [DecidableEq A] (N : Network X) (C : List (X → A)) :=
  C.map fun col => (delta N col false,delta N col true)

abbrev Probe (I Y A : Type*) := I → Option Bool → Y → Finset A

def flags {Y : Type*} (mark : Y → TagSummary) : Tree Y → TagSummary
  | .tip y => mark y
  | .fork l r => mergeTags (flags mark l) (flags mark r)

def blueMark {X : Type*} : X ⊕ Bool → TagSummary
  | .inl _ => .absent
  | .inr k => .single k 0

def redProbe {X A : Type*} : Probe (X → A) X A := fun col _ x => {col x}

def blueProbe {X A : Type*} [Fintype A] [DecidableEq A] (R : Tree X) :
    Probe (X → A) (X ⊕ Bool) A :=
  fun col k => match k with
  | none => augmentedStates col (fitch (fun x => {col x}) R).1 false
  | some b => augmentedStates col (fitch (fun x => {col x}) R).1 b

section Profiles

variable {I Y A : Type*} [DecidableEq A]

def mass (F : Probe I Y A) (C : List I) (t : Tree Y) :=
  (C.map fun i => (fitch (F i none) t).2).sum

def Matches (F : Probe I Y A) (C : List I) (t u : Tree Y) : Prop :=
  ∀ i ∈ C, ∀ k, (fitch (F i k) t).1 = (fitch (F i k) u).1 ∧
    (fitch (F i k) t).2 + (fitch (F i none) u).2 =
      (fitch (F i k) u).2 + (fitch (F i none) t).2

def SameKey (F : Probe I Y A) (C : List I) (mark : Y → TagSummary) (t u : Tree Y) : Prop :=
  (tips t).Perm (tips u) ∧ flags mark t = flags mark u ∧ Matches F C t u

def Preferred (F : Probe I Y A) (C : List I) (mark : Y → TagSummary) (t u : Tree Y) : Prop :=
  SameKey F C mark t u ∧ mass F C t ≤ mass F C u

/-- Selection by minimum baseline at every subset and profile. -/
def Selected (F : Probe I Y A) (C : List I) (mark : Y → TagSummary) : Tree Y → Prop
  | .tip _ => True
  | .fork a b =>
    Selected F C mark a ∧ Selected F C mark b ∧
      ∀ t, SameKey F C mark t (.fork a b) → mass F C (.fork a b) ≤ mass F C t

end Profiles

def finalist {X A : Type*} [Fintype A] [DecidableEq A] (C : List (X → A)) (N : Network X) : Prop :=
  Selected redProbe C (fun _ => .absent) N.recombinant ∧
    ∃ a b, N.backbone = .fork a b ∧
      Selected (blueProbe N.recombinant) C blueMark a ∧
      Selected (blueProbe N.recombinant) C blueMark b

def selectedScores {X A : Type*} [DecidableEq X] [Fintype A] [DecidableEq A]
    (T : Finset X) (C : List (X → A)) (α : ℚ) : Set ℚ :=
  {v | ∃ N : Network X, ∃ p : List Bool, N.admissible T ∧ finalist C N ∧
    p.length = C.length ∧ v = networkScore α C N p}

end
end LinkedPattern
