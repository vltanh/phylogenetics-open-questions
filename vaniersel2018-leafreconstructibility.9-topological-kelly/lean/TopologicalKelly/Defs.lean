import Mathlib

/-!
# Incidence definitions for a topological Kelly identity

An edge is indexed independently of its endpoints.  Thus distinct parallel
edges are distinct choices in a support.  Endpoint bags are used only to
classify the chosen subgraph after its edges have been selected.

The two local presentations are precisely the two possible inverse operations
to deleting a leaf: attach a leaf to an existing vertex, or subdivide an edge
and attach a leaf to the inserted vertex.  No occurrence transport is assumed.
-/

namespace TopologicalKelly

abbrev EdgeBag := Multiset (ℕ × ℕ)

def bit (b : Bool) : ℕ := if b then 1 else 0

def hit (a v : ℕ) : ℕ := if a = v then 1 else 0

def degree {E : Type*} [Fintype E] (ends : E → ℕ × ℕ)
    (s : E → Bool) (v : ℕ) : ℕ :=
  ∑ e, bit (s e) * (hit (ends e).1 v + hit (ends e).2 v)

def edgeBag {E : Type*} [Fintype E] [DecidableEq E]
    (ends : E → ℕ × ℕ) (s : E → Bool) : EdgeBag :=
  (Finset.univ.filter (fun e => s e = true)).val.map ends

def Fresh (p : ℕ) (B : EdgeBag) : Prop :=
  ∀ e ∈ B, e.1 ≠ p ∧ e.2 ≠ p

/-- Elementary topological equivalence, with terminal names in `X` fixed.
The unused vertices of the ambient natural-number type do not belong to an
edge bag.  Series expansion explicitly requires a fresh internal vertex.
The relation allows parallel edges and loops; a cycle can therefore be
represented by a loop after its degree-two vertices are suppressed. -/
inductive Topological (X : Finset ℕ) : EdgeBag → EdgeBag → Prop
  | refl (B) : Topological X B B
  | symm {B C} : Topological X B C → Topological X C B
  | trans {A B C} : Topological X A B → Topological X B C → Topological X A C
  | flip (B) (a b : ℕ) :
      Topological X (B + {(a, b)}) (B + {(b, a)})
  | rename (B) (π : Equiv.Perm ℕ) (hπ : ∀ x ∈ X, π x = x) :
      Topological X B (B.map (fun e => (π e.1, π e.2)))
  | series (B) (a b p : ℕ) (hp : p ∉ X) (hfresh : Fresh p B)
      (hpa : a ≠ p) (hpb : b ≠ p) :
      Topological X (B + {(a, b)}) (B + {(a, p)} + {(p, b)})

def Invariant (X : Finset ℕ) (w : EdgeBag → ℤ) : Prop :=
  ∀ B C, Topological X B C → w B = w C

noncomputable def patternWeight (X : Finset ℕ) (H B : EdgeBag) : ℤ := by
  classical
  exact if Topological X H B then 1 else 0

/-- No edge-selected subgraph may acquire an unlabelled endpoint. -/
def Supported (X : Finset ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ v, d v = 1 → v ∈ X

def used (X : Finset ℕ) (d : ℕ → ℕ) : Finset ℕ :=
  X.filter (fun v => d v = 1)

abbrev SeriesSupport (E : Type*) := (E → Bool) × Bool × Bool × Bool
abbrev CardSupport (E : Type*) := (E → Bool) × Bool

def seriesDegree {E : Type*} [Fintype E] (ends : E → ℕ × ℕ)
    (a b p x : ℕ) (s : SeriesSupport E) (v : ℕ) : ℕ :=
  degree ends s.1 v +
    bit s.2.1 * (hit a v + hit p v) +
    bit s.2.2.1 * (hit p v + hit b v) +
    bit s.2.2.2 * (hit p v + hit x v)

def cardDegree {E : Type*} [Fintype E] (ends : E → ℕ × ℕ)
    (a b : ℕ) (s : CardSupport E) (v : ℕ) : ℕ :=
  degree ends s.1 v + bit s.2 * (hit a v + hit b v)

def seriesBag {E : Type*} [Fintype E] [DecidableEq E]
    (ends : E → ℕ × ℕ) (a b p x : ℕ) (s : SeriesSupport E) : EdgeBag :=
  edgeBag ends s.1 +
    (if s.2.1 then {(a, p)} else 0) +
    (if s.2.2.1 then {(p, b)} else 0) +
    (if s.2.2.2 then {(p, x)} else 0)

def cardBag {E : Type*} [Fintype E] [DecidableEq E]
    (ends : E → ℕ × ℕ) (a b : ℕ) (s : CardSupport E) : EdgeBag :=
  edgeBag ends s.1 + (if s.2 then {(a, b)} else 0)

/-- The exact neighborhood of the vertex that is suppressed. -/
structure SeriesGeometry {E : Type*} (X : Finset ℕ) (ends : E → ℕ × ℕ)
    (a b p x : ℕ) : Prop where
  leaf_mem : x ∈ X
  internal_not_mem : p ∉ X
  a_ne_p : a ≠ p
  b_ne_p : b ≠ p
  a_ne_x : a ≠ x
  b_ne_x : b ≠ x
  p_ne_x : p ≠ x
  fresh_p : ∀ e, (ends e).1 ≠ p ∧ (ends e).2 ≠ p
  fresh_x : ∀ e, (ends e).1 ≠ x ∧ (ends e).2 ≠ x

def seriesGood {E : Type*} [Fintype E] (X : Finset ℕ)
    (ends : E → ℕ × ℕ) (a b p x : ℕ) (s : SeriesSupport E) : Prop :=
  Supported X (seriesDegree ends a b p x s) ∧ s.2.2.2 = false

def cardGood {E : Type*} [Fintype E] (X : Finset ℕ)
    (ends : E → ℕ × ℕ) (a b x : ℕ) (s : CardSupport E) : Prop :=
  Supported (X.erase x) (cardDegree ends a b s)

def expand {E : Type*} (s : CardSupport E) : SeriesSupport E :=
  (s.1, s.2, s.2, false)

def collapse {E : Type*} (s : SeriesSupport E) : CardSupport E :=
  (s.1, s.2.1)

/-- In the nonsuppressed case the common edges may meet `p`, but none meets
the deleted leaf `x`. -/
structure PlainGeometry {E : Type*} (X : Finset ℕ) (ends : E → ℕ × ℕ)
    (p x : ℕ) : Prop where
  leaf_mem : x ∈ X
  p_ne_x : p ≠ x
  fresh_x : ∀ e, (ends e).1 ≠ x ∧ (ends e).2 ≠ x

def plainDegree {E : Type*} [Fintype E] (ends : E → ℕ × ℕ)
    (p x : ℕ) (s : CardSupport E) (v : ℕ) : ℕ :=
  degree ends s.1 v + bit s.2 * (hit p v + hit x v)

def plainGood {E : Type*} [Fintype E] (X : Finset ℕ)
    (ends : E → ℕ × ℕ) (p x : ℕ) (s : CardSupport E) : Prop :=
  Supported X (plainDegree ends p x s) ∧ s.2 = false

/-- Equality of an undirected edge, allowing either orientation. -/
def SameEdge (e f : ℕ × ℕ) : Prop := e = f ∨ e = (f.2, f.1)

def seriesEnds {E : Type*} (ends : E → ℕ × ℕ) (a b p x : ℕ) :
    E ⊕ Fin 3 → ℕ × ℕ :=
  Sum.elim ends (fun i => ![(a, p), (p, b), (p, x)] i)

def plainEnds {E : Type*} (ends : E → ℕ × ℕ) (p x : ℕ) :
    E ⊕ Unit → ℕ × ℕ :=
  Sum.elim ends (fun _ => (p, x))

/-- A coordinate presentation of the actual edge set around a deleted leaf.
The only hypotheses are endpoint incidences and fresh-vertex conditions.
There are no support maps, topological invariance assumptions, or count
identities among the fields.  The `Fin m` part lists every common edge once.
Edge orientation is immaterial. -/
inductive DeletionChart {E : Type*} (X : Finset ℕ) (host : E → ℕ × ℕ)
    (x : ℕ) : Type _
  | series (m : ℕ) (index : E ≃ Fin m ⊕ Fin 3) (base : Fin m → ℕ × ℕ)
      (a b p : ℕ) (geometry : SeriesGeometry X base a b p x)
      (endpoints : ∀ e, SameEdge (host e) (seriesEnds base a b p x (index e))) :
      DeletionChart X host x
  | plain (m : ℕ) (index : E ≃ Fin m ⊕ Unit) (base : Fin m → ℕ × ℕ)
      (p : ℕ) (geometry : PlainGeometry X base p x)
      (endpoints : ∀ e, SameEdge (host e) (plainEnds base p x (index e))) :
      DeletionChart X host x

def RawMatch {E : Type*} [Fintype E] [DecidableEq E] (X : Finset ℕ)
    (host : E → ℕ × ℕ) (H : EdgeBag) (k : ℕ) (s : E → Bool) : Prop :=
  Supported X (degree host s) ∧ (used X (degree host s)).card = k ∧
    Topological X H (edgeBag host s)

def RawAvoidMatch {E : Type*} [Fintype E] [DecidableEq E] (X : Finset ℕ)
    (host : E → ℕ × ℕ) (H : EdgeBag) (k x : ℕ) (s : E → Bool) : Prop :=
  RawMatch X host H k s ∧ x ∉ used X (degree host s)

noncomputable def rawCopies {E : Type*} [Fintype E] [DecidableEq E]
    (X : Finset ℕ) (host : E → ℕ × ℕ) (H : EdgeBag) (k : ℕ) : Finset (E → Bool) := by
  classical
  exact Finset.univ.filter (RawMatch X host H k)

noncomputable def hostCount {E : Type*} [Fintype E] [DecidableEq E]
    (X : Finset ℕ) (host : E → ℕ × ℕ) (H : EdgeBag) (k : ℕ) : ℕ :=
  (rawCopies X host H k).card

noncomputable def deletionCardCount {E : Type*} {X : Finset ℕ} {host : E → ℕ × ℕ} {x : ℕ}
    (chart : DeletionChart X host x) (H : EdgeBag) (k : ℕ) : ℕ :=
  match chart with
  | .series _ _ base a b _ _ _ =>
      Nat.card {s : CardSupport _ //
        cardGood X base a b x s ∧
        (used (X.erase x) (cardDegree base a b s)).card = k ∧
        Topological X H (cardBag base a b s)}
  | .plain _ _ base _ _ _ =>
      Nat.card {s : _ → Bool //
        Supported (X.erase x) (degree base s) ∧
        (used (X.erase x) (degree base s)).card = k ∧
        Topological X H (edgeBag base s)}

abbrev PathSupport (E : Type*) := (E → Bool) × Bool × Bool

def pathDegree {E : Type*} [Fintype E] (ends : E → ℕ × ℕ)
    (a b p : ℕ) (s : PathSupport E) (v : ℕ) : ℕ :=
  degree ends s.1 v + bit s.2.1 * (hit a v + hit p v) +
    bit s.2.2 * (hit p v + hit b v)

def pathBag {E : Type*} [Fintype E] [DecidableEq E]
    (ends : E → ℕ × ℕ) (a b p : ℕ) (s : PathSupport E) : EdgeBag :=
  edgeBag ends s.1 + (if s.2.1 then {(a, p)} else 0) +
    (if s.2.2 then {(p, b)} else 0)

structure SubdivisionGeometry {E : Type*} (X : Finset ℕ)
    (ends : E → ℕ × ℕ) (a b p : ℕ) : Prop where
  internal_not_mem : p ∉ X
  a_ne_p : a ≠ p
  b_ne_p : b ≠ p
  fresh_p : ∀ e, (ends e).1 ≠ p ∧ (ends e).2 ≠ p

def pathExpand {E : Type*} (s : CardSupport E) : PathSupport E := (s.1, s.2, s.2)
def pathCollapse {E : Type*} (s : PathSupport E) : CardSupport E := (s.1, s.2.1)

def PathMatch {E : Type*} [Fintype E] [DecidableEq E]
    (X : Finset ℕ) (ends : E → ℕ × ℕ) (a b p : ℕ)
    (H : EdgeBag) (k : ℕ) (s : PathSupport E) : Prop :=
  Supported X (pathDegree ends a b p s) ∧
    (used X (pathDegree ends a b p s)).card = k ∧
    Topological X H (pathBag ends a b p s)

def BridgeMatch {E : Type*} [Fintype E] [DecidableEq E]
    (X : Finset ℕ) (ends : E → ℕ × ℕ) (a b : ℕ)
    (H : EdgeBag) (k : ℕ) (s : CardSupport E) : Prop :=
  Supported X (cardDegree ends a b s) ∧
    (used X (cardDegree ends a b s)).card = k ∧
    Topological X H (cardBag ends a b s)

end TopologicalKelly
