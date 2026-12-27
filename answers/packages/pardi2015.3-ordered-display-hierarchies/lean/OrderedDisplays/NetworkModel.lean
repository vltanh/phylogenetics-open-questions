module

public import OrderedDisplays.Process
public import Mathlib.Data.List.Infix
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network

abbrev Key (X : Type) := X × ℝ

/-- Internal names consist of marked histories and maximum remaining length. -/
abbrev Mark (X : Type) := Set (Key X × ℝ) × ℝ
abbrev Node (X : Type) := X ⊕ Mark X

/-- The root is none. An attachment records its upper endpoint and its length. -/
abbrev Arc (X : Type) := Option (Node X) × ℝ
abbrev Step (X : Type) := Node X × Arc X
abbrev Route (X : Type) := List (Step X)
abbrev Graph (X : Type) := Node X → Arc X → Prop

variable {X : Type}

def height : Node X → ℝ := Sum.elim (fun _ => 0) Prod.snd

def length : Route X → ℝ
  | [] => 0
  | (_,_,d)::p => d + length p

/-- Routes are stored in reverse order, from their endpoint towards the root. -/
inductive Path (G : Graph X) : Option (Node X) → Route X → Prop where
  | root : Path G none []
  | go {v : Node X} {a : Arc X} {p : Route X} :
      G v a → Path G a.1 p → Path G (some v) ((v,a)::p)

def Realizes (G : Graph X) (i : Key X) (p : Route X) : Prop :=
  Path G (some (.inl i.1)) p ∧ length p = i.2

def Common (p q : Route X) (d : ℝ) : Prop :=
  ∃ u : Route X, u <:+ p ∧ u <:+ q ∧ d ≤ length u

/-- The weighted display records root distances and thresholds of shared ancestry. -/
abbrev Display (X : Type) := Key X → Key X → ℝ → Prop

def display (G : Graph X) : Display X := fun i j d =>
  ∃ p q, Realizes G i p ∧ Realizes G j q ∧ Common p q d

/-- Local requirements on a rooted weighted skeleton. -/
structure Skeleton (G : Graph X) where
  level : Node X → ℕ
  baseLevel : ∀ x, level (.inl x) = 0
  tied : ∀ u v, height u = height v → level u = level v
  positive : ∀ {v a}, G v a → 0 < a.2
  rooted : ∀ {v a}, G v a → ∃ p, Path G a.1 p
  down : ∀ {v u d}, G v (some u,d) → level v < level u
  leaf : ∀ {v u d}, G v (some u,d) → ∃ z : Mark X, u = .inr z
  bound : ∀ {v u d}, G v (some u,d) → d + height v ≤ height u
  longest : ∀ {z p}, Path G (some (.inr z)) p →
    ∃ v d, G v (some (.inr z),d) ∧ d + height v = z.2
  branch : ∀ {z p}, Path G (some (.inr z)) p →
    ∀ w, ∃ v d, v ≠ w ∧ G v (some (.inr z),d)
  separate : ∀ {i p q}, Realizes G i p → Realizes G i q → p = q

def profile (G : Graph X) (v : Node X) : Set (Key X × ℝ) := {z |
  ∃ p r, Realizes G z.1 p ∧ Path G (some v) r ∧ r <:+ p ∧ length r = z.2}

/-- The first coordinate of an internal name records all marked route occurrences. -/
def Registered (G : Graph X) : Prop :=
  ∀ m p, Path G (some (.inr m)) p → m.1 = profile G (.inr m)

def Compatible (p q : Route X) : Prop :=
  ∀ v a b, (v,a) ∈ p → (v,b) ∈ q → a = b

def Co (G : Graph X) (d : ℝ) (i j : Key X) : Prop :=
  ∃ p q, Realizes G i p ∧ Realizes G j q ∧ Common p q d ∧ Compatible p q

def Coincide (G F : Graph X) : Prop := ∀ d i j, Co G d i j ↔ Co F d i j

def naturalName (G : Graph X) : Node X → Node X
  | .inl x => .inl x
  | .inr m => .inr (profile G (.inr m),m.2)

def namedGraph (G : Graph X) : Graph X := fun u a =>
  ∃ v b, G v b ∧ u = naturalName G v ∧
    a = (b.1.map (naturalName G),b.2)

/-- Each nonroot vertex has an independent decision hierarchy of incoming arcs. -/
structure Net (X V : Type) where
  tag : V → Node X
  tree : V → Hierarchy (Arc X)

namespace Net
variable {V : Type} (N : Net X V)

def graph : Graph X := fun u a => ∃ v, N.tag v = u ∧ a ∈ labels (N.tree v)

def Sound : Prop := Function.Injective N.tag ∧ (∀ v, Valid (N.tree v)) ∧
  Nonempty (Skeleton N.graph) ∧ Registered N.graph

abbrev Space := (v : V) → (experiment (N.tree v)).State

def selected (s : N.Space) : Graph X := fun u a =>
  ∃ v, N.tag v = u ∧ (experiment (N.tree v)).output (s v) = a

def view (s : N.Space) : Display X := display (N.selected s)

variable [Fintype V] [DecidableEq V]

def chain : Chain N.Space where
  prior s := ∏ v, (experiment (N.tree v)).chain.prior (s v)
  jump k s t := ∏ v, (experiment (N.tree v)).chain.jump k (s v) (t v)

def single (f : Display X → ℝ) := N.chain.mean (fun s => f (N.view s))

def lagged (k : ℕ) (f g : Display X → ℝ) :=
  N.chain.pair k (fun s => f (N.view s)) (fun t => g (N.view t))

end Net

end Network

end OrderedDisplays
