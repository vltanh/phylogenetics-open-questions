module
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.Find
public import Mathlib.Data.List.Lattice
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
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
  (∀ p ∈ anchors, ∀ q ∈ anchors, p ≠ q → p.1 ≠ q.1 ∧ (p.1 < q.1 ↔ p.2 < q.2)) ∧
  lost.length ≤ kb ∧ mixed oracle right (kb-lost.length) ka left

open scoped Classical
open Finset

def window (a : List ℕ) (u ka kb : ℕ) :=
  a.toFinset.filter fun x => a.idxOf x ≤ u+ka ∧ u ≤ a.idxOf x+kb

def near (k a b : ℕ) := a ≤ b + k ∧ b ≤ a + k

def quota (K : ℕ) := K * (6*K+1)

def steady (s t : Word) (p q : Pair) :=
  s.pos.idxOf p.1 + t.pos.idxOf q.2 = s.pos.idxOf q.1 + t.pos.idxOf p.2

def gaps (s : Word) (f : ℕ → Option ℕ) := s.pos.toFinset.filter fun i => f i = none

def candidate (s t : Word) (K i u : ℕ) : Prop :=
  u ∈ t.pos ∧ s.letter i = t.letter u ∧ near K (s.pos.idxOf i) (t.pos.idxOf u)

def linked (s : Word) (K i j : ℕ) : Prop :=
  near (2*K) (s.pos.idxOf i) (s.pos.idxOf j) ∨ s.arc i j ∨ s.arc j i

def sameSide (s t : Word) (K i j u v : ℕ) (regular : Prop) : Prop :=
  (near (2*K) (s.pos.idxOf i) (s.pos.idxOf j) →
    (i < j ↔ u < v) ∧ (regular → steady s t (i,u) (j,v))) ∧
    (s.arc i j → t.arc u v) ∧ (s.arc j i → t.arc v u)

structure Side (s t : Word) (K k : ℕ) (f : ℕ → Option ℕ) (X : Finset ℕ) : Prop where
  budget : (gaps s f).card ≤ k
  few : X.card ≤ quota K
  charged : gaps s f ⊆ X
  labels : ∀ i ∈ s.pos, ∀ u, f i = some u → candidate s t K i u
  edges : ∀ i ∈ s.pos, ∀ j ∈ s.pos, linked s K i j → ∀ u v,
    f i = some u → f j = some v → sameSide s t K i j u v (i ∉ X ∧ j ∉ X)

def opposite (s t : Word) (i j : ℕ) (a b : Option ℕ) (regular : Prop) : Prop :=
  (a = some j ↔ b = some i) ∧ (regular → ∀ u v, a = some u → b = some v →
    steady s t (i,u) (v,j))

structure Banded (s t : Word) (ka kb : ℕ) (f g : ℕ → Option ℕ)
    (X Y : Finset ℕ) : Prop where
  left : Side s t (ka+kb) ka f X
  right : Side t s (ka+kb) kb g Y
  across : ∀ i ∈ s.pos, ∀ j ∈ t.pos, near (ka+kb) (s.pos.idxOf i) (t.pos.idxOf j) →
    opposite s t i j (f i) (g j) (i ∉ X ∧ j ∉ Y)

def instanceOK (s t : Word) (ka kb : ℕ) : Prop := ∃ f g X Y, Banded s t ka kb f g X Y

def withinWord (s : Word) (K i : ℕ) := s.pos.toFinset.filter fun j => linked s K i j

def otherWord (s t : Word) (K i : ℕ) := window t.pos (s.pos.idxOf i) K K

def options (s t : Word) (K i : ℕ) :=
  t.pos.toFinset.filter fun u => candidate s t K i u

section
variable {V L : Type} [DecidableEq V]
/-- Binary constraints with a partial permutation on regular labels. -/
structure Net (V L : Type) where
  dom : V → Finset L
  adj : V → V → Prop
  sym : ∀ {x y}, adj x y → adj y x
  rule : V → V → L → L → Prop
  cost : V → L → Fin 4 → ℕ
  reg : V → L → Prop
  force : ∀ {x y a b b'}, adj x y → a ∈ dom x → b ∈ dom y → b' ∈ dom y →
    reg x a → reg y b → reg y b' → rule x y a b → rule x y a b' → b = b'

namespace Net
variable {G : Net V L}

def fits (G : Net V L) (S : Finset V) (f : V → L) : Prop :=
  (∀ x ∈ S, f x ∈ G.dom x) ∧ ∀ x ∈ S, ∀ y ∈ S, G.adj x y → G.rule x y (f x) (f y)

def connected (G : Net V L) (S : Finset V) : Prop :=
  ∀ P : V → Prop, (∃ x ∈ S, P x) →
    (∀ x ∈ S, ∀ y ∈ S, G.adj x y → P x → P y) → ∀ y ∈ S, P y

def exceptional (G : Net V L) (S : Finset V) (f : V → L) :=
  S.filter fun x => ¬G.reg x (f x)

def bill (G : Net V L) (S : Finset V) (f : V → L) (i : Fin 4) :=
  ∑ x ∈ S, G.cost x (f x) i

def boundary (G : Net V L) (S U A : Finset V) :=
  U ⊆ S ∧ A ⊆ U ∧ ∀ x ∈ U, ∀ y ∈ S, y ∉ U → G.adj x y → x ∈ A

def sameKey (G : Net V L) (U A : Finset V) (f g : V → L) :=
  G.bill U f = G.bill U g ∧ ∀ x ∈ A, f x = g x

def patch (U : Finset V) (f g : V → L) := fun x => if x ∈ U then g x else f x

def rareSet (G : Net V L) (U : Finset V) (F : Finset (V → L)) :=
  F.biUnion fun f => G.exceptional U f

def outside (G : Net V L) (S B : Finset V) :=
  S.filter fun y => ∃ x ∈ B, G.adj x y

def block (G : Net V L) (U A : Finset V) : Prop :=
  A ⊆ U ∧ A.Nonempty ∧ G.connected A ∧
    ∀ x ∈ A, ∀ y ∈ U, G.adj x y → y ∈ A

variable {I : Type} [Fintype I] [DecidableEq I]
def agreesOn (G : Net V L) (S : Finset V) (x y : V) (a b : L) :=
  ∃ f, G.fits S f ∧ (∀ z ∈ S, G.reg z (f z)) ∧ f x = a ∧ f y = b

def majority (G : Net V L) (P : I → Finset V) (x y : V) (a b : L) (m : ℕ) :=
  m < (univ.filter fun i => G.agreesOn (P i) x y a b).card

def centres (G : Net V L) (W : Finset V) (q : ℕ) :=
  W.filter fun x => ∃ U ⊆ W, G.connected U ∧ q < U.card ∧ x ∈ U

def restBound (k d q : ℕ) := k + (1+k*d)*q

end Net
end

open Sum


abbrev Point := ℕ ⊕ ℕ
abbrev Label := Option ℕ × Bool

def points (s t : Word) := s.pos.toFinset.disjSum t.pos.toFinset

def palette (s t : Word) (K i : ℕ) : Finset Label :=
  insert (none,true) ((options s t K i).image (fun u => (some u,true)) ∪
    (options s t K i).image (fun u => (some u,false)))

def joined (s t : Word) (K : ℕ) : Point → Point → Prop
  | inl i, inl j => linked s K i j
  | inr i, inr j => linked t K i j
  | inl i, inr j => near K (s.pos.idxOf i) (t.pos.idxOf j)
  | inr j, inl i => near K (s.pos.idxOf i) (t.pos.idxOf j)

def along (s t : Word) (K i j : ℕ) (a b : Label) :=
  ∀ u v, a.1 = some u → b.1 = some v → sameSide s t K i j u v (a.2 = false ∧ b.2 = false)

def between (s t : Word) (i j : ℕ) (a b : Label) :=
  opposite s t i j a.1 b.1 (a.2 = false ∧ b.2 = false)

def relation (s t : Word) (K : ℕ) : Point → Point → Label → Label → Prop
  | inl i, inl j, a, b => along s t K i j a b
  | inr i, inr j, a, b => along t s K i j a b
  | inl i, inr j, a, b => between s t i j a b
  | inr j, inl i, b, a => between s t i j a b

def expense : Point → Label → Fin 4 → ℕ
  | inl _, a, b => if b = 0 ∧ a.1 = none ∨ b = 2 ∧ a.2 then 1 else 0
  | inr _, a, b => if b = 1 ∧ a.1 = none ∨ b = 3 ∧ a.2 then 1 else 0

def limits (ka kb : ℕ) (z : Fin 4 → ℕ) :=
  z 0 ≤ ka ∧ z 1 ≤ kb ∧ z 2 ≤ quota (ka+kb) ∧ z 3 ≤ quota (ka+kb)

end CrossingDeletion
