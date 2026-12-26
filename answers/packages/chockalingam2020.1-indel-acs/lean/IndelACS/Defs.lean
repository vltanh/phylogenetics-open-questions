import Mathlib

namespace IndelACS

noncomputable section

-- BEGIN SHARED DEFINITIONS
inductive Column (α : Type*) where
  | pair : α → α → Column α
  | delete : α → Column α
  | insert : α → Column α
  deriving DecidableEq

def source {α : Type*} : List (Column α) → List α
  | [] => []
  | .pair a _ :: rest => a :: source rest
  | .delete a :: rest => a :: source rest
  | .insert _ :: rest => source rest

def target {α : Type*} : List (Column α) → List α
  | [] => []
  | .pair _ b :: rest => b :: target rest
  | .delete _ :: rest => target rest
  | .insert b :: rest => b :: target rest

def editCost {α : Type*} [DecidableEq α] : List (Column α) → ℕ
  | [] => 0
  | .pair a b :: rest => (if a = b then 0 else 1) + editCost rest
  | .delete _ :: rest => 1 + editCost rest
  | .insert _ :: rest => 1 + editCost rest

/-- Literal alignment transcript; insertions and deletions have unit cost. -/
def EditWithin {α : Type*} [DecidableEq α] (k : ℕ) (x y : List α) : Prop :=
  ∃ script : List (Column α), source script = x ∧ target script = y ∧ editCost script ≤ k

def mismatchCost {α : Type*} [DecidableEq α] (x y : List α) : ℕ :=
  ((x.zip y).map (fun p => if p.1 = p.2 then 0 else 1)).sum

def MismatchWithin {α : Type*} [DecidableEq α] (k : ℕ) (x y : List α) : Prop :=
  x.length = y.length ∧ mismatchCost x y ≤ k

def PrefixOf {α : Type*} (part whole : List α) : Prop :=
  ∃ after, whole = part ++ after

def SuffixOf {α : Type*} (part whole : List α) : Prop :=
  ∃ before, whole = before ++ part

def Inside {α : Type*} (part whole : List α) : Prop :=
  ∃ before after, whole = before ++ part ++ after

def Segment {α : Type*} (whole : List α) (first last : ℕ) (part : List α) : Prop :=
  ∃ before after, whole = before ++ part ++ after ∧
    before.length = first ∧ before.length + part.length = last

def Realizable {α : Type*} [DecidableEq α] (x y : List α)
    (k first last : ℕ) : Prop :=
  ∃ sx sy, Segment x first last sx ∧ Inside sy y ∧ EditWithin k sx sy

/-- An exact anchor is an actual common word with specified flanking lists. -/
structure Anchor {α : Type*} (x y : List α) where
  beforeX : List α
  word : List α
  afterX : List α
  beforeY : List α
  afterY : List α
  source_eq : x = beforeX ++ word ++ afterX
  target_eq : y = beforeY ++ word ++ afterY

def LeftReach {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (e u : ℕ) : Prop :=
  ∃ sx sy, SuffixOf sx a.beforeX ∧ SuffixOf sy a.beforeY ∧
    sx.length = u ∧ EditWithin e sx sy

def RightReach {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (e u : ℕ) : Prop :=
  ∃ sx sy, PrefixOf sx a.afterX ∧ PrefixOf sy a.afterY ∧
    sx.length = u ∧ EditWithin e sx sy

def leftLengths {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (e : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (a.beforeX.length + 1)).filter (LeftReach a e)

def rightLengths {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (e : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (a.afterX.length + 1)).filter (RightReach a e)

def leftExtent {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (e : ℕ) : ℕ := (leftLengths a e).sup id

def rightExtent {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (e : ℕ) : ℕ := (rightLengths a e).sup id

def candidateLeft {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (e : ℕ) : ℕ := a.beforeX.length - leftExtent a e

def candidateRight {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (k e : ℕ) : ℕ :=
  a.beforeX.length + a.word.length + rightExtent a (k - e)

/-- All legal alignments that traverse the specified exact anchor. -/
def AnchoredInterval {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (k first last : ℕ) : Prop :=
  ∃ e f sx sy tx ty, e + f ≤ k ∧
    SuffixOf sx a.beforeX ∧ SuffixOf sy a.beforeY ∧
    PrefixOf tx a.afterX ∧ PrefixOf ty a.afterY ∧
    EditWithin e sx sy ∧ EditWithin f tx ty ∧
    first + sx.length = a.beforeX.length ∧
    last = a.beforeX.length + a.word.length + tx.length

/-- Source subintervals contained in some anchored feasible alignment. -/
def Covered {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (k i j : ℕ) : Prop :=
  i ≤ j ∧ ∃ first last, AnchoredInterval a k first last ∧ first ≤ i ∧ j ≤ last

def exactProfile {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (k i : ℕ) : ℕ := by
  classical
  exact ((Finset.range (x.length + 1)).filter
    (fun length => Covered a k i (i + length))).sup id

def intervalValue (first last i : ℕ) : ℕ := if first ≤ i then last - i else 0

def compressedProfile {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (k i : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup
    (fun e => intervalValue (candidateLeft a e) (candidateRight a k e) i)

def compressedIntervals {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1)).image (fun e => (candidateLeft a e, candidateRight a k e))

def familyExactProfile {α : Type*} [DecidableEq α] {x y : List α}
    (anchors : Finset (Anchor x y)) (k i : ℕ) : ℕ :=
  anchors.sup (fun a => exactProfile a k i)

def familyCompressedProfile {α : Type*} [DecidableEq α] {x y : List α}
    (anchors : Finset (Anchor x y)) (k i : ℕ) : ℕ :=
  anchors.sup (fun a => compressedProfile a k i)

def endpointBucket (intervals : Finset (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (intervals.filter (fun p => p.1 = i)).sup Prod.snd

def prefixEndpoint (intervals : Finset (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (intervals.filter (fun p => p.1 ≤ i)).sup Prod.snd

def sharpSource (k : ℕ) : List Bool :=
  List.replicate k false ++ [true] ++ List.replicate k false

def sharpAnchor (k : ℕ) : Anchor (sharpSource k) [true] where
  beforeX := List.replicate k false
  word := [true]
  afterX := List.replicate k false
  beforeY := []
  afterY := []
  source_eq := rfl
  target_eq := by simp
-- END SHARED DEFINITIONS

end

end IndelACS
