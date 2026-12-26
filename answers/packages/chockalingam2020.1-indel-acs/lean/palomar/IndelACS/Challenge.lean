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

namespace IndelACSChallenge

open IndelACS

noncomputable section

variable {α : Type*} [DecidableEq α] {x y : List α}

theorem cut_script (s : List (Column α)) (n : ℕ) (hn : n ≤ (source s).length) :
    ∃ p q, s = p ++ q ∧ (source p).length = n := by
  sorry

theorem realizable_restrict {x y : List α} {k first last i j : ℕ}
    (h : Realizable x y k first last)
    (hli : first ≤ i) (hij : i ≤ j) (hjr : j ≤ last) : Realizable x y k i j := by
  sorry

theorem realizable_length_bound {x y : List α} {k first last : ℕ}
    (h : Realizable x y k first last) : last - first ≤ y.length + k := by
  sorry

theorem candidate_anchored (a : Anchor x y) {k e : ℕ} (he : e ≤ k) :
    AnchoredInterval a k (candidateLeft a e) (candidateRight a k e) := by
  sorry

theorem anchored_realizable {a : Anchor x y} {k first last : ℕ}
    (h : AnchoredInterval a k first last) : Realizable x y k first last := by
  sorry

theorem anchored_dominated {a : Anchor x y} {k first last : ℕ}
    (h : AnchoredInterval a k first last) :
    ∃ e ≤ k, candidateLeft a e ≤ first ∧ last ≤ candidateRight a k e := by
  sorry

theorem coverage_compression (a : Anchor x y) (k i j : ℕ) :
    Covered a k i j ↔ i ≤ j ∧
      ∃ e ≤ k, candidateLeft a e ≤ i ∧ j ≤ candidateRight a k e := by
  sorry

theorem covered_realizable {a : Anchor x y} {k i j : ℕ}
    (h : Covered a k i j) : Realizable x y k i j := by
  sorry

theorem exactProfile_eq_compressed (a : Anchor x y) (k i : ℕ) :
    exactProfile a k i = compressedProfile a k i := by
  sorry

theorem family_exactProfile_eq_compressed (anchors : Finset (Anchor x y)) (k i : ℕ) :
    familyExactProfile anchors k i = familyCompressedProfile anchors k i := by
  sorry

theorem candidate_count {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (k : ℕ) : (compressedIntervals a k).card ≤ k + 1 := by
  sorry

theorem prefixEndpoint_zero (intervals : Finset (ℕ × ℕ)) :
    prefixEndpoint intervals 0 = endpointBucket intervals 0 := by
  sorry

theorem prefixEndpoint_succ (intervals : Finset (ℕ × ℕ)) (i : ℕ) :
    prefixEndpoint intervals (i + 1) =
      max (prefixEndpoint intervals i) (endpointBucket intervals (i + 1)) := by
  sorry

theorem interval_sweep (intervals : Finset (ℕ × ℕ)) (i : ℕ) :
    intervals.sup (fun p => intervalValue p.1 p.2 i) = prefixEndpoint intervals i - i := by
  sorry

theorem compressed_sweep {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (k i : ℕ) :
    compressedProfile a k i = prefixEndpoint (compressedIntervals a k) i - i := by
  sorry

theorem frontier_state_count (k : ℕ) :
    (∑ e ∈ Finset.range (k + 1), (2 * e + 1)) = (k + 1) ^ 2 := by
  sorry

theorem mismatch_anchor_dominated {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) {k e f first last : ℕ} {sx sy tx ty : List α}
    (hbudget : e + f ≤ k) (hsx : SuffixOf sx a.beforeX) (hsy : SuffixOf sy a.beforeY)
    (htx : PrefixOf tx a.afterX) (hty : PrefixOf ty a.afterY)
    (hleft : MismatchWithin e sx sy) (hright : MismatchWithin f tx ty)
    (hfirst : first + sx.length = a.beforeX.length)
    (hlast : last = a.beforeX.length + a.word.length + tx.length) :
    ∃ b ≤ k, candidateLeft a b ≤ first ∧ last ≤ candidateRight a k b := by
  sorry

theorem sharp_interval (k i : ℕ) (hi : i ≤ k) :
    AnchoredInterval (sharpAnchor k) k i (i + k + 1) := by
  sorry

theorem sharp_profile (k i : ℕ) (hi : i ≤ k) :
    compressedProfile (sharpAnchor k) k i = k + 1 := by
  sorry

theorem sharp_minimum_interval_count (k : ℕ) (intervals : Finset (ℕ × ℕ))
    (hvalid : ∀ p ∈ intervals, Realizable (sharpSource k) [true] k p.1 p.2)
    (hcover : ∀ i ≤ k, ∃ p ∈ intervals, p.1 ≤ i ∧ i + (k + 1) ≤ p.2) :
    k + 1 ≤ intervals.card := by
  sorry

end

end IndelACSChallenge
