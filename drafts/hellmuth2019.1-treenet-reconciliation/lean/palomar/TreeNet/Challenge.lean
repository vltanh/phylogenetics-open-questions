module
public import Mathlib

/-! # Counting TreeNet-reconciliation maps on a fixed species network

The host is a finite directed acyclic multigraph with a topological ranking.
The gene tree has fixed speciation and duplication events of arity at least
two and a prescribed host vertex at each leaf. Maps assign network locations
to the distinguishable gene-tree occurrences. The source's separation rule
uses two different child vertices, allows paths to reconverge, and tests an
arc target by its head. Literal requires event/leaf/separation conditions
and strict or weak precedence on every ancestor pair. The recurrence table
subtracts disjoint failure classes and counts each valid map once. -/

@[expose] public section

namespace TreeNet

structure Network (V E : Type*) where
  tail : E → V
  head : E → V
  rank : V → ℕ
  advances : ∀ e, rank (tail e) < rank (head e)

abbrev Location (V E : Type*) := V ⊕ E

namespace Network

variable {V E : Type*} (N : Network V E)

def Step (v w : V) : Prop := ∃ e, N.tail e=v ∧ N.head e=w

abbrev Reach (v w : V) : Prop := Relation.ReflTransGen N.Step v w

def start : Location V E → V
  | .inl v => v
  | .inr e => N.tail e

def finish : Location V E → V
  | .inl v => v
  | .inr e => N.head e

def Strict (p q : Location V E) : Prop := p≠q ∧ N.Reach (N.finish p) (N.start q)

def Weak (p q : Location V E) : Prop := p=q ∨ N.Strict p q

def Outlet (v u : V) (child : Location V E) : Prop := N.Step v u ∧ N.Reach u (N.finish child)

inductive Route (N : Network V E) : V → List V → V → Prop
  | stop (v) : Route N v [] v
  | next {v u w l} : N.Step v u → Route N u l w → Route N v (u::l) w

end Network

end TreeNet

namespace TreeNet

open Finset

inductive Event | speciation | duplication deriving DecidableEq

inductive Gene (V : Type*) where
  | leaf (species : V)
  | node (event : Event) (extra : ℕ) (kids : Fin (extra+2) → Gene V)

namespace Gene

universe u v

variable {V : Type u} {E : Type v}

def Maps (E : Type v) : Gene V → Type (max u v)
  | .leaf _ => Location V E
  | .node _ k kids => Location V E × (∀ i : Fin (k+2), Maps E (kids i))

def root {T : Gene V} : Maps E T → Location V E :=
  match T with
  | .leaf _ => id
  | .node _ _ _ => Prod.fst

def size : Gene V → ℕ
  | .leaf _ => 1
  | .node _ _ kids => 1 + ∑ i, size (kids i)

def Allowed : Event → Location V E → Prop
  | .speciation, .inl _ | .duplication, .inr _ => True
  | _, _ => False

noncomputable def mass {P : Type*} [Fintype P] (weight : P → ℕ) (test : P → Prop) : ℕ := by
  classical
  exact ∑ p, if test p then weight p else 0

noncomputable def outlets [Fintype V] (N : Network V E) (v : V) (p : Location V E) : Finset V := by
  classical
  exact univ.filter (fun u => N.Outlet v u p)

noncomputable def table [Fintype V] [Fintype E] (N : Network V E) :
    Gene V → Location V E → ℕ
  | .leaf species, p => by classical exact if p=.inl species then 1 else 0
  | .node .duplication _ kids, .inr e =>
      ∏ i, mass (table N (kids i)) (N.Weak (.inr e))
  | .node .speciation _ kids, .inl v => by
      classical
      exact (∏ i, mass (table N (kids i)) (N.Strict (.inl v))) -
        ∑ u : V, ∏ i, mass (table N (kids i)) (fun p =>
          N.Strict (.inl v) p ∧ outlets N v p = {u})
  | .node .duplication _ _, .inl _ | .node .speciation _ _, .inr _ => 0

end Gene

end TreeNet

namespace TreeNet.Gene

universe u v

variable {V : Type u} {E : Type v}

inductive Address : Gene V → Type u
  | here {T} : Address T
  | child {ev k kids} (i : Fin (k+2)) : Address (kids i) → Address (.node ev k kids)

def rootEvent : Gene V → Option Event
  | .leaf _ => none
  | .node ev _ _ => some ev

def eventAt {T : Gene V} (a : Address T) : Option Event :=
  match a with
  | .here => rootEvent T
  | .child _ x => eventAt x

def atAddress {T : Gene V} (m : Maps E T) (a : Address T) : Location V E :=
  match a with
  | .here => root m
  | .child i x => atAddress (m.2 i) x

inductive Above : {T : Gene V} → Address T → Address T → Prop
  | through {ev : Event} {k : ℕ} {kids : Fin (k+2) → Gene V} (i : Fin (k+2)) (x : Address (kids i)) :
      Above .here (.child (ev:=ev) i x)
  | inside {ev : Event} {k : ℕ} {kids : Fin (k+2) → Gene V} (i : Fin (k+2)) {x y : Address (kids i)} :
      Above x y → Above (.child (ev:=ev) i x) (.child i y)

def AncestorRule (N : Network V E) (a b : Option Event) (p q : Location V E) : Prop :=
  if a = some .duplication ∧ b = some .duplication then N.Weak p q else N.Strict p q

def RouteBranches {I : Type*} (N : Network V E) (ev : Event) (p : Location V E)
    (child : I → Location V E) : Prop :=
  match ev,p with
  | .speciation,.inl v =>
    ∃ i j a b l r, a≠b ∧ N.Step v a ∧ N.Step v b ∧
      N.Route v l (N.finish (child i)) ∧ N.Route v r (N.finish (child j)) ∧ a∈l ∧ b∈r
  | _,_ => True

def LeafEventRules (N : Network V E) : (T : Gene V) → Maps E T → Prop
  | .leaf s, p => p=.inl s
  | .node ev _ kids, (p,m) => Allowed ev p ∧ (∀ i, LeafEventRules N (kids i) (m i)) ∧
      RouteBranches N ev p (fun i => root (m i))

def Literal (N : Network V E) (T : Gene V) (m : Maps E T) : Prop :=
  LeafEventRules N T m ∧ ∀ a b, Above a b →
    AncestorRule N (eventAt a) (eventAt b) (atAddress m a) (atAddress m b)

end TreeNet.Gene
namespace TreeNetChallenge
open TreeNet TreeNet.Gene
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Every cell counts the full reconciliations of this gene subtree at a specified host
location. The finite map predicate uses literal separated routes and all ancestor pairs. -/
theorem conditioned_count (N : Network V E) (T : Gene V) (p : Location V E) :
    table N T p = Nat.card {f : Maps E T // Literal N T f ∧ root f = p} := by
  sorry

/-- The sum of the table at the root counts the distinct maps, regardless of how many
separated route pairs witness the events of any one map. -/
theorem exact_count (N : Network V E) (T : Gene V) :
    (∑ p, table N T p) = Nat.card {f : Maps E T // Literal N T f} := by
  sorry

/-- Decision for arbitrary arity and arbitrary host reticulation. -/
theorem recognizes (N : Network V E) (T : Gene V) :
    (0 < ∑ p, table N T p) ↔ ∃ f : Maps E T, Literal N T f := by
  sorry

/-- The number of maps is bounded by the number of all assignments of a
location to every gene-tree vertex, giving a polynomial bound on its bit length. -/
theorem assignment_bound (N : Network V E) (T : Gene V) :
    (∑ p, table N T p) ≤ (Fintype.card V + Fintype.card E) ^ size T := by
  sorry

end TreeNetChallenge
