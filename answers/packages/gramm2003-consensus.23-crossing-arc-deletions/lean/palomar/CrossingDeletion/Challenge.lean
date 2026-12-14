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

open Finset CrossingDeletion.Net
open scoped Classical

theorem band_criterion (s t : Word) (ka kb : ℕ) (hs : Valid s) (ht : Valid t) :
    Feasible s t ka kb ↔ instanceOK s t ka kb := by
  sorry

theorem labelling_reduction (s t : Word) (ka kb : ℕ) (hs : Valid s) (ht : Valid t) :
    ∃ G : Net Point Label,
      G.dom = Sum.elim (palette s t (ka+kb)) (palette t s (ka+kb)) ∧
      G.adj = joined s t (ka+kb) ∧ G.rule = relation s t (ka+kb) ∧
      G.cost = expense ∧ G.reg = (fun _ a => a.2 = false) ∧
      (∀ x ∈ points s t, (G.dom x).card ≤ 4*(ka+kb)+3 ∧
        ((points s t).filter (G.adj x)).card ≤ 6*(ka+kb)+3) ∧
      (∀ a, limits ka kb (G.bill (points s t) a) →
        (G.exceptional (points s t) a).card ≤ 2*quota (ka+kb)) ∧
      (Feasible s t ka kb ↔ ∃ a, G.fits (points s t) a ∧ limits ka kb (G.bill (points s t) a)) := by
  sorry

theorem regular_bound {V L : Type} (G : Net V L) (S : Finset V) (h : G.connected S) (x : V) (hx : x ∈ S)
    (F : Finset (V → L))
    (hf : ∀ f ∈ F, G.fits S f ∧ ∀ i ∈ S, G.reg i (f i))
    (distinct : ∀ f ∈ F, ∀ g ∈ F, (∀ y ∈ S, f y = g y) → f = g) :
    F.card ≤ (G.dom x).card := by
  sorry

theorem contracted_force {V L : Type} (G : Net V L) (U : Finset V) (x y : V) (a : L) (f g : V → L)
    (h : G.connected U) (hy : y ∈ U) (edge : G.adj x y) (d : a ∈ G.dom x) (r : G.reg x a)
    (hf : G.fits U f) (hg : G.fits U g)
    (rf : ∀ z ∈ U, G.reg z (f z)) (rg : ∀ z ∈ U, G.reg z (g z))
    (p : G.rule x y a (f y)) (q : G.rule x y a (g y)) :
    ∀ z ∈ U, f z = g z := by
  sorry

theorem patch_key {V L : Type} [DecidableEq V] (G : Net V L) (S U A T : Finset V) (f g : V → L)
    (border : G.boundary S U A) (keep : T ∩ U ⊆ A)
    (hf : G.fits S f) (hg : G.fits U g) (key : G.sameKey U A f g) :
    G.fits S (patch U f g) ∧ G.sameKey S T f (patch U f g) := by
  sorry

theorem shrink {V L : Type} [DecidableEq V] (G : Net V L) (S U A T : Finset V) (F : Finset (V → L)) (k : ℕ)
    (border : G.boundary S U A) (keep : T ∩ U ⊆ A)
    (small : ∀ g ∈ F, (G.exceptional U g).card ≤ k)
    (answers : ∀ f, G.fits S f → (G.exceptional S f).card ≤ k →
      ∃ g ∈ F, G.fits U g ∧ G.sameKey U A f g) :
    (G.rareSet U F).card ≤ F.card*k ∧
    ∀ f, G.fits S f → (G.exceptional S f).card ≤ k →
      ∃ h, G.fits S h ∧ G.sameKey S T f h ∧ G.exceptional U h ⊆ G.rareSet U F := by
  sorry

theorem blocks_bound {V L : Type} [DecidableEq V] (G : Net V L) (S B : Finset V) (parts : Finset (Finset V)) (d : ℕ)
    (h : G.connected S) (sub : B ⊆ S)
    (hd : ∀ x ∈ B, (S.filter (G.adj x)).card ≤ d)
    (hp : ∀ A ∈ parts, G.block (S \ B) A)
    (sep : ∀ A ∈ parts, ∀ U ∈ parts, ∀ x ∈ A, x ∈ U → A = U) :
    parts.card ≤ 1+B.card*d := by
  sorry

theorem large {V L : Type} [DecidableEq V] (G : Net V L) (S B : Finset V) (parts : Finset (Finset V)) (k d q : ℕ)
    (h : G.connected S) (sub : B ⊆ S) (hb : B.card ≤ k)
    (hd : ∀ x ∈ B, (S.filter (G.adj x)).card ≤ d)
    (hp : ∀ A ∈ parts, G.block (S \ B) A)
    (sep : ∀ A ∈ parts, ∀ U ∈ parts, ∀ x ∈ A, x ∈ U → A = U)
    (cover : ∀ x ∈ S \ B, ∃ A ∈ parts, x ∈ A)
    (unique : ∀ A ∈ parts, ∀ U ∈ parts, q < A.card → q < U.card → A = U)
    (big : restBound k d q < S.card) :
    ∃ A ∈ parts, q < A.card ∧ (S \ A).card ≤ restBound k d q := by
  sorry

theorem paint {V L : Type} [DecidableEq V] (G : Net V L) (S B A : Finset V) (q d : ℕ)
    (big : G.block (S \ B) A) (hq : q < A.card)
    (hd : ∀ z ∈ B, (S.filter (G.adj z)).card ≤ d) :
    ∃ U ⊆ A, U.card ≤ (1+B.card*d)*(q+1) ∧
    ∀ W, U ⊆ W → (G.centres W q).Nonempty ∧ A ∩ G.outside S B ⊆ G.centres W q := by
  sorry

theorem isolate {V L : Type} [DecidableEq V] {U : Finset V} (G : Net V L) (S B A T : Finset V)
    (big : G.block (S \ B) A) (wall : A ∩ G.outside S B ⊆ T)
    (part : G.block (S \ T) U) :
    U ⊆ S \ B ∨ U.card ≤ (S \ A).card := by
  sorry

theorem majority_iff {V L : Type} [DecidableEq V] {I : Type} [Fintype I] [DecidableEq I] (G : Net V L) (S : Finset V) (P : I → Finset V)
    (x y : V) (k d : ℕ) (f : V → L) (b : L)
    (hf : G.fits S f) (he : (G.exceptional S f).card ≤ k)
    (many : 2*(k*d) < Fintype.card I)
    (paths : ∀ i, P i ⊆ S ∧ G.connected (P i) ∧ x ∈ P i ∧ y ∈ P i)
    (load : ∀ z ∈ G.exceptional S f, (univ.filter fun i => z ∈ P i).card ≤ d) :
    G.majority P x y (f x) b (k*d) ↔ f y = b := by
  sorry

theorem combine {V L : Type} [DecidableEq V] (G : Net V L) (A S : Finset V) (f : V → L) (parts : Finset (Finset V))
    (g : Finset V → V → L) (ha : A ⊆ S) (hf : G.fits A f)
    (hp : ∀ U ∈ parts, G.block (S \ A) U)
    (sep : ∀ U ∈ parts, ∀ W ∈ parts, ∀ x ∈ U, x ∈ W → U = W)
    (cover : ∀ x ∈ S \ A, ∃ U ∈ parts, x ∈ U)
    (localFit : ∀ U ∈ parts, G.fits U (g U))
    (cross : ∀ U ∈ parts, ∀ x ∈ U, ∀ y ∈ A, G.adj x y →
      G.rule x y (g U x) (f y) ∧ G.rule y x (f y) (g U x)) :
    ∃ h, G.fits S h ∧ (∀ x ∈ A, h x = f x) ∧ (∀ U ∈ parts, ∀ x ∈ U, h x = g U x) ∧
      ∀ i, G.bill S h i = G.bill A f i + ∑ U ∈ parts, G.bill U (g U) i := by
  sorry

theorem recursion_work (n s q : ℕ) (hs : q < s) (ht : q < n - s) :
    (s - q) + ((n - s + q) - q) = n - q ∧ q < n - s + q ∧ n - s + q < n := by
  sorry

end CrossingDeletionChallenge
