module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V A I J : Type}

def mn {α : Type} (f : α → ℕ) : ℕ := sInf (Set.range f)

def bit (p : Prop) : ℕ := if p then 1 else 0

def distance (w : I → ℕ) [Fintype I] (a b : I → A) :=
  ∑ i, w i * bit (a i ≠ b i)

/-- A simultaneous update along each coordinate fibre. -/
def relax (w : I → ℕ) (i : I) (f : (I → A) → ℕ) (x : I → A) :=
  min (f x) (w i + mn fun a => f (Function.update x i a))

def scan (w : I → ℕ) (f : (I → A) → ℕ) : List I → (I → A) → ℕ
  | [] => f
  | i :: t => relax w i (scan w f t)

/-- A root has the external marker as its parent. An ordinary parent is repeated. -/
structure Net (V : Type) where
  sink : V
  parent : V → Bool → V

abbrev Switch (V : Type) := V → Bool
abbrev Table (V A : Type) := V → A → ℕ

def Net.retic (g : Net V) (v : V) := g.parent v false ≠ g.parent v true

def Net.parents (g : Net V) (v : V) : Finset V :=
  {g.parent v false, g.parent v true}

def Net.Ordered (g : Net V) : List V → Prop
  | [] => True
  | v :: vs => v ≠ g.sink ∧ v ∉ vs ∧
    (∀ b, g.parent v b ∈ vs ∨ g.parent v b = g.sink) ∧ g.Ordered vs

def arc (g : Net V) (d : A → A → ℕ) (s : Switch V) (x : V → A) (v : V) :=
  if g.parent v (s v) = g.sink then 0 else d (x v) (x (g.parent v (s v)))

/-- Sum of unary costs and the selected incoming arc costs. -/
def bill (g : Net V) (d : A → A → ℕ) (vs : List V) (q : Table V A)
    (s : Switch V) (x : V → A) :=
  q g.sink (x g.sink) + ∑ v ∈ vs.toFinset, (q v (x v) + arc g d s x v)

def optimum (g : Net V) (d : A → A → ℕ) (vs : List V) (q : Table V A) :=
  mn fun s => mn fun x => bill g d vs q s x

structure Piece (V : Type) where
  nodes : List V
  port : V

def Piece.closed (p : Piece V) (g : Net V) :=
  ∀ v ∈ p.nodes, ∀ b, g.parent v b ∈ p.nodes ∨ g.parent v b = p.port

def Piece.bits (p : Piece V) (g : Net V) :=
  p.nodes.toFinset.filter g.retic

def Piece.decode (p : Piece V) (g : Net V) (z : ↥(p.bits g) → Bool) : Switch V :=
  fun v => if h : v ∈ p.bits g then z ⟨v,h⟩ else false

def Piece.legal (g : Net V) (l : List (Piece V)) : Prop := ∀ p ∈ l, p.closed g

def layout (l : List (Piece V)) := l.flatMap Piece.nodes

abbrev LiftCost (A : Type) := (A → ℕ) → A → ℕ

def Transforms (m : LiftCost A) (d : A → A → ℕ) :=
  ∀ f b, m f b = mn fun a => f a + d a b

def push (g : Net V) (m : LiftCost A) (s : Switch V)
    (v : V) (q : Table V A) : Table V A := fun u b =>
  q u b + if g.parent v (s v) = u then
    (if u = g.sink then mn (q v) else m (q v) b) else 0

def peel (g : Net V) (m : LiftCost A) (s : Switch V)
    (q : Table V A) : List V → Table V A
  | [] => q
  | v :: t => peel g m s (push g m s v q) t

def collapse (g : Net V) (m : LiftCost A) (q : Table V A)
    (p : Piece V) : Table V A := fun u b =>
  if u = p.port then mn fun z => peel g m (p.decode g z) q p.nodes u b
  else q u b

def reduce (g : Net V) (m : LiftCost A) (q : Table V A) : List (Piece V) → ℕ
  | [] => mn (q g.sink)
  | p :: l => reduce g m (collapse g m q p) l

def words (g : Net V) (l : List (Piece V)) (w : I → ℕ)
    (order : List I) (q : Table V (I → A)) :=
  reduce g (fun f => scan w f order) q l

def mismatch (a b : A) := bit (a ≠ b)

def frequency [Fintype J] (π : J → I) (i : I) :=
  (univ.filter fun j => π j = i).card

def pack [Fintype I] (w : I → ℕ) (q : I → Table V A) : Table V (I → A) :=
  fun v x => ∑ i, w i * q i v (x i)

def site (g : Net V) (vs : List V) (q : Table V A) (s : Switch V) :=
  mn fun x => bill g mismatch vs q s x

/-- Each original column can have its own state permutation. -/
def expanded [Fintype J] (g : Net V) (vs : List V) (π : J → I)
    (rename : J → A ≃ A) (q : I → Table V A) (s : Switch V) :=
  ∑ j, site g vs (fun v a => q (π j) v (rename j a)) s

def observe (g : Net V) (K : ℕ) (allow : V → A → Prop) : Table V A :=
  fun v a => if v = g.sink ∨ allow v a then 0 else K + 1

def respects (vs : List V) (allow : V → A → Prop) (x : V → A) :=
  ∀ v ∈ vs, allow v (x v)

def energy (g : Net V) (d : A → A → ℕ) (S : Finset V) (s : Switch V)
    (x : V → A) := ∑ v ∈ S, arc g d s x v

def zeroTable (V A : Type) : Table V A := fun _ _ => 0

end
end BlockParsimony
