module

public import ThreeBlob.Defs

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

/-- Binary branching with named arcs. A vertex with one incoming arc uses that arc at either bit. -/
structure Network (V E : Type*) where
  root : V
  tip : Port → V
  injective : Function.Injective tip
  tail : E → V
  head : E → V
  rank : V → ℕ
  step : ∀ e, rank (tail e) < rank (head e)
  source : ∀ e, head e ≠ root
  final : ∀ i e, tail e ≠ tip i
  live : ∀ v, (∃ i, v = tip i) ∨ ∃ e, tail e = v
  pick : V → Bool → E
  enters : ∀ v, v ≠ root → ∀ b, head (pick v b) = v
  onto : ∀ e, ∃ b, pick (head e) b = e
  binary : ∀ e f, tail e = tail f → e ≠ f →
    (∀ g, tail g = tail e → g = e ∨ g = f) ∧
    ∀ a b, head a = tail e → head b = tail e → a = b

namespace Network

variable {V E : Type*} {N : Network V E} {u v x y z : V}
  {i j k : Port} {s t : V → Bool}

def Link (N : Network V E) (x y : V) : Prop :=
  ∃ e, N.tail e = x ∧ N.head e = y

abbrev Reach (N : Network V E) := ReflTransGen N.Link

def parent (N : Network V E) (s : V → Bool) (x : V) : V := N.tail (N.pick x (s x))

def selected (N : Network V E) (s : V → Bool) (x y : V) : Prop :=
  y ≠ N.root ∧ N.parent s y = x

abbrev Under (N : Network V E) (s : V → Bool) := ReflTransGen (N.selected s)

/-- Every arc entering the descendant set enters at its top vertex. -/
def Closed (N : Network V E) (v : V) : Prop :=
  ∀ ⦃u x⦄, N.Link u x → N.Reach v x → x ≠ v → N.Reach v u

/-- A bridge into a vertex with a nonempty lower component. -/
def Bridge (N : Network V E) (e : E) : Prop :=
  ¬N.Reach (N.head e) (N.tail e) ∧
  ∀ f, N.Reach (N.head e) (N.head f) → ¬N.Reach (N.head e) (N.tail f) → f = e

/-- No strict descendant of this fork can reach different taxa. -/
structure Fork (N : Network V E) (v : V) (i j : Port) : Prop where
  ne : i ≠ j
  left : N.Reach v (N.tip i)
  right : N.Reach v (N.tip j)
  single : ∀ {x a b}, N.Reach v x → x ≠ v →
    N.Reach x (N.tip a) → N.Reach x (N.tip b) → a = b

/-- A vertex with incident bridges isolating the sampled taxa. -/
def Star (N : Network V E) : Prop :=
  ∃ v i j, N.Fork v i j ∧ N.Closed v

def hits (N : Network V E) (s : V → Bool) (e : E) (v : V) : Prop :=
  N.pick (N.head e) (s (N.head e)) = e ∧ N.Under s (N.head e) v

def arm (N : Network V E) (s : V → Bool) (i : Port) (e : E) : Prop :=
  ∀ j, j ≠ i → ¬ (N.hits s e (N.tip i) ↔ N.hits s e (N.tip j))

def Moves (N : Network V E) (e : E) (i j : Port) : Prop :=
  i ≠ j ∧ (∃ s, N.arm s i e) ∧ (∃ t, N.arm t j e)

def TreeArc (N : Network V E) (e : E) : Prop := ∀ f, N.head f = N.head e → f = e

def ArmEdges [Fintype E] (N : Network V E) (s : V → Bool) (i : Port) :=
  univ.filter (N.arm s i)

def Length [Fintype E] (N : Network V E) (l : E → ℝ) (s : V → Bool) (i : Port) :=
  ∑ e ∈ N.ArmEdges s i, l e

def Distance [Fintype E] (N : Network V E) (l : E → ℝ) (s : V → Bool) (i j : Port) :=
  ∑ e : E, if (N.hits s e (N.tip i) ↔ N.hits s e (N.tip j)) then 0 else l e

end Network

end ThreeBlob
