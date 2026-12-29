import Mathlib

open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace DegreeFour

/-- The three resolutions of one degree-four spine vertex, from left to right. -/
inductive Resolution where
  | C | A | B
  deriving DecidableEq, Repr, Fintype

/-- Fitch sets, restricted to the three nonempty subsets of a binary alphabet. -/
inductive State where
  | zero | one | both
  deriving DecidableEq, Repr, Fintype

structure Message where
  state : State
  cost : ℕ
  deriving DecidableEq, Repr

inductive Tree where
  | leaf (value : Bool)
  | fork (left right : Tree)
  deriving DecidableEq, Repr

def intersect : State → State → Option State
  | .zero, .zero => some .zero
  | .zero, .one => none
  | .zero, .both => some .zero
  | .one, .zero => none
  | .one, .one => some .one
  | .one, .both => some .one
  | .both, .zero => some .zero
  | .both, .one => some .one
  | .both, .both => some .both

def join (a b : Message) : Message :=
  match intersect a.state b.state with
  | some s => ⟨s, a.cost + b.cost⟩
  | none => ⟨.both, a.cost + b.cost + 1⟩

def evaluate : Tree → Message
  | .leaf false => ⟨.zero, 0⟩
  | .leaf true => ⟨.one, 0⟩
  | .fork a b => join (evaluate a) (evaluate b)

def score (t : Tree) : ℕ := (evaluate t).cost

def zeroPort : Tree := .fork (.leaf false) (.leaf false)
def onePort : Tree := .fork (.leaf true) (.leaf true)
def neutralPort : Tree := .fork (.leaf false) (.leaf true)

def gadget (r : Resolution) (a b tail : Tree) : Tree :=
  match r with
  | .C => .fork (.fork a b) tail
  | .A => .fork a (.fork b tail)
  | .B => .fork b (.fork a tail)

def gadgetMessage (r : Resolution) (a b tail : Message) : Message :=
  match r with
  | .C => join (join a b) tail
  | .A => join a (join b tail)
  | .B => join b (join a tail)

def neutralSpine : List Resolution → Tree
  | [] => .leaf true
  | r :: rs => gadget r neutralPort neutralPort (neutralSpine rs)

/-- One active gadget. `reverse = true` gives the vertex character. -/
def activeSpine (reverse : Bool) : List Resolution → ℕ → Tree
  | [], _ => .leaf true
  | r :: rs, 0 =>
      if reverse then gadget r onePort zeroPort (neutralSpine rs)
      else gadget r zeroPort onePort (neutralSpine rs)
  | r :: rs, i + 1 => gadget r neutralPort neutralPort (activeSpine reverse rs i)

/-- Two forward gadgets, for valid positions i < j. -/
def pairSpine : List Resolution → ℕ → ℕ → Tree
  | [], _, _ => .leaf true
  | r :: rs, 0, j + 1 => gadget r zeroPort onePort (activeSpine false rs j)
  | r :: rs, i + 1, j + 1 => gadget r neutralPort neutralPort (pairSpine rs i j)
  | r :: rs, _, 0 => gadget r neutralPort neutralPort (neutralSpine rs)

def vertexTree (rs : List Resolution) (i : ℕ) : Tree :=
  .fork (.leaf false) (activeSpine true rs i)

def edgeTree (rs : List Resolution) (i j : ℕ) : Tree :=
  .fork (.leaf false) (pairSpine rs i j)

/-- Erase states while preserving the binary shape of every site tree. -/
def erase : Tree → Tree
  | .leaf _ => .leaf false
  | .fork a b => .fork (erase a) (erase b)

def leafCount : Tree → ℕ
  | .leaf _ => 1
  | .fork a b => leafCount a + leafCount b

def shapeSpine : List Resolution → Tree
  | [] => .leaf false
  | r :: rs => gadget r zeroPort zeroPort (shapeSpine rs)

def commonShape (rs : List Resolution) : Tree :=
  .fork (.leaf false) (shapeSpine rs)

/-- Global taxon identities, shared by every column of the alignment. -/
inductive Taxon where
  | left | right
  | port (index : ℕ) (side tip : Bool)
  deriving DecidableEq, Repr

inductive LabelTree where
  | leaf (label : Taxon)
  | fork (left right : LabelTree)
  deriving DecidableEq, Repr

def paint (f : Taxon → Bool) : LabelTree → Tree
  | .leaf x => .leaf (f x)
  | .fork a b => .fork (paint f a) (paint f b)

def labelPort (i : ℕ) (p : Bool) : LabelTree :=
  .fork (.leaf (.port i p false)) (.leaf (.port i p true))

def labelGadget (r : Resolution) (a b tail : LabelTree) : LabelTree :=
  match r with
  | .C => .fork (.fork a b) tail
  | .A => .fork a (.fork b tail)
  | .B => .fork b (.fork a tail)

def labelSpine (offset : ℕ) : List Resolution → LabelTree
  | [] => .leaf .right
  | r :: rs => labelGadget r (labelPort offset false) (labelPort offset true)
      (labelSpine (offset + 1) rs)

def labelTree (rs : List Resolution) : LabelTree :=
  .fork (.leaf .left) (labelSpine 0 rs)

def singleCharacter (reverse : Bool) (i : ℕ) : Taxon → Bool
  | .left => false
  | .right => true
  | .port j p c => if j = i then (if reverse then !p else p) else c

def edgeCharacter (i j : ℕ) : Taxon → Bool
  | .left => false
  | .right => true
  | .port k p c => if k = i ∨ k = j then p else c

/-- Local binary refinements of the rooted ternary backbone. The three
    expansions are the three pairings at its unrooted degree-four vertex. -/
inductive SpineRefinement : ℕ → ℕ → LabelTree → Prop where
  | nil (offset : ℕ) : SpineRefinement offset 0 (.leaf .right)
  | step (offset n : ℕ) (r : Resolution) (tail : LabelTree)
      (rest : SpineRefinement (offset + 1) n tail) :
      SpineRefinement offset (n + 1)
        (labelGadget r (labelPort offset false) (labelPort offset true) tail)

def favorable (reverse : Bool) (r : Resolution) : Prop :=
  if reverse then r = .B else r = .A

instance (reverse : Bool) (r : Resolution) : Decidable (favorable reverse r) :=
  inferInstanceAs (Decidable (if reverse then r = .B else r = .A))

def activeState (reverse : Bool) (r : Resolution) : State :=
  if favorable reverse r then .both else .one

def pairState (r s : Resolution) : State :=
  if r = .A ∨ s = .A then .both else .one

abbrev Assignment (n : ℕ) := Fin n → Resolution
abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def Ordered {n : ℕ} (E : Edges n) : Prop := ∀ e ∈ E, e.1.val < e.2.val

def vertexScore {n : ℕ} (r : Assignment n) (i : Fin n) : ℕ :=
  score (vertexTree (List.ofFn r) i.val)

def edgeScore {n : ℕ} (r : Assignment n) (e : Fin n × Fin n) : ℕ :=
  score (edgeTree (List.ofFn r) e.1.val e.2.val)

def totalScore {n : ℕ} (r : Assignment n) (E : Edges n) : ℕ :=
  (∑ i : Fin n, vertexScore r i) + ∑ e ∈ E, edgeScore r e

def selected {n : ℕ} (r : Assignment n) : Finset (Fin n) :=
  Finset.univ.filter fun i => r i = .B

def penaltyEdges {n : ℕ} (r : Assignment n) (E : Edges n) : Edges n :=
  E.filter fun e => r e.1 ≠ .A ∧ r e.2 ≠ .A

def induced {n : ℕ} (E : Edges n) (S : Finset (Fin n)) : Edges n :=
  E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

def Independent {n : ℕ} (E : Edges n) (S : Finset (Fin n)) : Prop :=
  ∀ e ∈ E, ¬(e.1 ∈ S ∧ e.2 ∈ S)

/-- Delete the first endpoint of every induced edge. -/
def cleanup {n : ℕ} (E : Edges n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S \ (induced E S).image Prod.fst

def fromSet {n : ℕ} (S : Finset (Fin n)) : Assignment n :=
  fun i => if i ∈ S then .B else .A

def baseline (n : ℕ) (m : ℕ) : ℤ :=
  2 * (n : ℤ) * n + (2 * (n : ℤ) - 2) * m

end DegreeFour
-- END SHARED DEFINITIONS

namespace DegreeFourChallenge
open DegreeFour

theorem labelled_alignment (rs : List Resolution) (i j : ℕ) (hij : i < j) :
    paint (singleCharacter true i) (labelTree rs) = vertexTree rs i ∧
      paint (edgeCharacter i j) (labelTree rs) = edgeTree rs i j := by
  sorry

theorem refinement_enumeration (offset n : ℕ) (t : LabelTree) :
    SpineRefinement offset n t ↔
      ∃ rs : List Resolution, rs.length = n ∧ labelSpine offset rs = t := by
  sorry

theorem taxon_count (rs : List Resolution) (i j : ℕ) :
    leafCount (vertexTree rs i) = 4 * rs.length + 2 ∧
      leafCount (edgeTree rs i j) = 4 * rs.length + 2 := by
  sorry

theorem vertex_score (rs : List Resolution) (i : ℕ) (hi : i < rs.length) :
    score (vertexTree rs i) + (if rs[i] = .B then 1 else 0) = 2 * rs.length := by
  sorry

theorem edge_score (rs : List Resolution) (i j : ℕ) (hij : i < j)
    (hj : j < rs.length) :
    score (edgeTree rs i j) + 2 =
      2 * rs.length + (if rs[i] ≠ .A ∧ rs[j] ≠ .A then 1 else 0) := by
  sorry

theorem total_score_identity {n : ℕ} (r : Assignment n) (E : Edges n)
    (hE : Ordered E) :
    (totalScore r E : ℤ) = baseline n E.card - (selected r).card +
      (penaltyEdges r E).card := by
  sorry

theorem extract_certificate {n : ℕ} (r : Assignment n) (E : Edges n)
    (hE : Ordered E) :
    Independent E (cleanup E (selected r)) ∧
      baseline n E.card ≤ (totalScore r E : ℤ) + (cleanup E (selected r)).card := by
  sorry

theorem realize_certificate {n : ℕ} (E : Edges n) (S : Finset (Fin n))
    (hE : Ordered E) (hS : Independent E S) :
    (totalScore (fromSet S) E : ℤ) = baseline n E.card - S.card := by
  sorry

theorem budget_equivalence {n : ℕ} (E : Edges n) (hE : Ordered E) (k : ℕ) :
    (∃ r : Assignment n, (totalScore r E : ℤ) ≤ baseline n E.card - k) ↔
      ∃ S : Finset (Fin n), Independent E S ∧ k ≤ S.card := by
  sorry

theorem exact_optimum {n : ℕ} (E : Edges n) (hE : Ordered E)
    (S : Finset (Fin n)) (hS : Independent E S)
    (hmax : ∀ I : Finset (Fin n), Independent E I → I.card ≤ S.card) :
    (totalScore (fromSet S) E : ℤ) = baseline n E.card - S.card ∧
      ∀ r : Assignment n, totalScore (fromSet S) E ≤ totalScore r E := by
  sorry

end DegreeFourChallenge
