module
public import Mathlib
public section
namespace CrossingDeletion

/-- Positions have permanent, increasing identifiers. Subwords inherit their order. -/
structure Word where
  pos : List ℕ
  letter : ℕ → ℕ
  arc : ℕ → ℕ → Prop

def Valid (s : Word) : Prop :=
  s.pos.Pairwise (· < ·) ∧
  (∀ ⦃a b⦄, s.arc a b → a ∈ s.pos → b ∈ s.pos → a < b) ∧
  (∀ p ∈ s.pos, ∀ u ∈ s.pos, ∀ v ∈ s.pos,
    (s.arc p u ∨ s.arc u p) → (s.arc p v ∨ s.arc v p) → u = v)

def drop (s : Word) (i : ℕ) : Word := { s with pos := s.pos.erase i }

abbrev Pair := ℕ × ℕ
structure Conflict where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Conflict.ends (x : Conflict) := [x.a, x.b, x.c, x.d]

def Crosses (s : Word) (x : Conflict) : Prop :=
  (∀ i ∈ x.ends, i ∈ s.pos) ∧ x.a < x.b ∧ x.b < x.c ∧ x.c < x.d ∧
  s.arc x.a x.c ∧ s.arc x.b x.d

def Nested (s : Word) : Prop := ¬ ∃ x, Crosses s x

def Alignment (s t : Word) (pairs : List Pair) (ka kb : ℕ) : Prop :=
  (pairs.map Prod.fst).Sublist s.pos ∧ (pairs.map Prod.snd).Sublist t.pos ∧
  s.pos.length ≤ pairs.length + ka ∧ t.pos.length ≤ pairs.length + kb ∧
  (∀ p ∈ pairs, s.letter p.1 = t.letter p.2) ∧
  (∀ p ∈ pairs, ∀ q ∈ pairs, s.arc p.1 q.1 ↔ t.arc p.2 q.2)

def Feasible (s t : Word) (ka kb : ℕ) := ∃ ps, Alignment s t ps ka kb
abbrev Oracle := Word → Word → ℕ → ℕ → Prop

noncomputable def conflict? (s : Word) : Option Conflict := by
  classical
  exact if h : ∃ x, Crosses s x then some h.choose else none

/-- Correctness is independent of which conflict the selector returns. -/
noncomputable def mixed (oracle : Oracle) (t : Word) (kb : ℕ) : ℕ → Word → Prop
  | 0, s => (conflict? s).isNone = true ∧ oracle s t 0 kb
  | k+1, s => match conflict? s with
    | none => oracle s t (k+1) kb
    | some x => ∃ i ∈ x.ends, mixed oracle t kb k (drop s i)

noncomputable def leafCharge (tBudget : ℕ) : ℕ → Word → ℕ
  | 0, s => if (conflict? s).isNone then 3^tBudget else 0
  | k+1, s => match conflict? s with
    | none => 3^(k+1+tBudget)
    | some x => (x.ends.map (fun i => leafCharge tBudget k (drop s i))).sum

def removeArcs (s : Word) (edges : List Pair) : Word :=
  {s with arc := fun a b => s.arc a b ∧ (a,b) ∉ edges}

def Cover (t : Word) (edges : List Pair) : Prop :=
  edges.Nodup ∧ (∀ e ∈ edges, e.1 ∈ t.pos ∧ e.2 ∈ t.pos ∧ t.arc e.1 e.2) ∧
  Nested (removeArcs t edges)

inductive Choice
  | dropLeft | dropRight | keep (a b : ℕ)

noncomputable def Choices (s t : Word) (ka kb : ℕ) (edge : Pair) : List Choice :=
  [.dropLeft, .dropRight] ++ (s.pos.flatMap fun i =>
    s.pos.filterMap fun j => by
      classical
      exact if s.arc i j ∧ s.letter i = t.letter edge.1 ∧ s.letter j = t.letter edge.2 ∧
        (s.pos.idxOf i ≤ t.pos.idxOf edge.1 + ka ∧ t.pos.idxOf edge.1 ≤ s.pos.idxOf i + kb) ∧
        (s.pos.idxOf j ≤ t.pos.idxOf edge.2 + ka ∧ t.pos.idxOf edge.2 ≤ s.pos.idxOf j + kb)
        then some (.keep i j) else none)

def Specification (s t : Word) (ka kb : ℕ) (picks : List (Pair × Choice)) : Prop :=
  ∀ ec ∈ picks, ec.2 ∈ Choices s t ka kb ec.1

def dropped (picks : List (Pair × Choice)) : List ℕ :=
  picks.filterMap fun (e,c) => match c with
    | .dropLeft => some e.1 | .dropRight => some e.2 | .keep _ _ => none

def pins (picks : List (Pair × Choice)) : List Pair :=
  picks.flatMap fun (e,c) => match c with
    | .keep i j => [(i,e.1),(j,e.2)] | _ => []

def keptArcs (picks : List (Pair × Choice)) : List Pair :=
  picks.filterMap fun (_,c) => match c with
    | .keep i j => some (i,j) | _ => none

/-- Expand pinned positions to private marker runs. Codes are ordered lexicographically
by position then copy. The marker's label is the original position in the second word. -/
def expand (s : Word) (marks : List Pair) (K : ℕ) : Word :=
  let width := K+1
  let privateID := fun i => (marks.find? fun p => p.1 == i).map Prod.snd
  {pos := s.pos.flatMap fun i =>
     (List.range (if (privateID i).isSome then width else 1)).map (fun j => i*width+j)
   letter := fun u => match privateID (u/width) with
     | some key => 2*key+1 | none => 2*s.letter (u/width)
   arc := fun u v => (privateID (u/width)).isNone = true ∧
     (privateID (v/width)).isNone = true ∧ s.arc (u/width) (v/width)}

def Reduced (oracle : Oracle) (s t : Word) (ka kb : ℕ) (picks : List (Pair × Choice)) : Prop :=
  let anchors := pins picks
  let lost := dropped picks
  let K := ka+kb
  let left := expand (removeArcs s (keptArcs picks)) anchors K
  let right := expand (lost.foldl drop (removeArcs t (picks.map Prod.fst)))
    (anchors.map fun p => (p.2,p.2)) K
  -- Reject inconsistent pairs before compiling the private markers.
  (∀ p ∈ anchors, ∀ q ∈ anchors, p ≠ q → p.1 ≠ q.1 ∧ (p.1 < q.1 ↔ p.2 < q.2)) ∧
  lost.length ≤ kb ∧ mixed oracle right (kb-lost.length) ka left

end CrossingDeletion

namespace CrossingDeletionChallenge
open CrossingDeletion

theorem crossing_obstruction (s t : Word) (ka kb : ℕ) (x : Conflict) (ps : List Pair)
    (hs : Valid s) (ht : Valid t) (hn : Nested t) (hx : Crosses s x)
    (hp : Alignment s t ps ka kb) :
    ∃ i ∈ x.ends, i ∉ ps.map Prod.fst := by
  sorry

theorem mixed_correct (oracle : Oracle)
    (base : ∀ a b k l, Valid a → Valid b → Nested a → Nested b →
      (oracle a b k l ↔ Feasible a b k l))
    (s t : Word) (ka kb : ℕ) (hs : Valid s) (ht : Valid t) (hn : Nested t) :
    mixed oracle t kb ka s ↔ Feasible s t ka kb := by
  sorry

theorem nested_leaf_charge (s : Word) (ka kb : ℕ) :
    leafCharge kb ka s ≤ 4^ka * 3^kb := by
  sorry

theorem choice_count (s t : Word) (ka kb : ℕ) (e : Pair)
    (hs : Valid s) (ht : Valid t) (hl : e.1 ∈ t.pos) (hr : e.2 ∈ t.pos) (he : t.arc e.1 e.2) :
    (Choices s t ka kb e).length ≤ ka + kb + 3 := by
  sorry

theorem cover_reduction (oracle : Oracle)
    (base : ∀ a b k l, Valid a → Valid b → Nested a → Nested b →
      (oracle a b k l ↔ Feasible a b k l))
    (s t : Word) (ka kb : ℕ) (edges : List Pair)
    (hs : Valid s) (ht : Valid t) (hc : Cover t edges) :
    Feasible s t ka kb ↔ ∃ picks : List (Pair × Choice),
      picks.map Prod.fst = edges ∧ Specification s t ka kb picks ∧
      Reduced oracle s t ka kb picks := by
  sorry

end CrossingDeletionChallenge
