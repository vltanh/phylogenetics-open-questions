module

public import BlockParsimony.Defs

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V A I B R C : Type}

def group (S : Finset V) (tag : V → B) (b : B) := S.filter fun v => tag v = b

def Net.children (g : Net V) (S : Finset V) (v : V) :=
  S.filter fun u => v ∈ g.parents u

structure Partition (V B : Type) where
  tag : V → B
  entry : B → V

def body (P : Partition V B) (vs : List V) (b : B) := group vs.toFinset P.tag b

def Partition.before (P : Partition V B) (g : Net V) (b : B) :=
  g.parent (P.entry b) false

def branches [Fintype B] (P : Partition V B) (g : Net V) (vs : List V) (b : B) :=
  univ.filter fun c => P.before g c ∈ vs ∧ P.tag (P.before g c) = b

/-- The entry is the only vertex of its part allowed an external parent. -/
structure Split (P : Partition V B) (g : Net V) (vs : List V) (k : ℕ) : Prop where
  ordered : g.Ordered vs
  root : ∀ b, P.entry b ∈ body P vs b
  single : ∀ b, ¬g.retic (P.entry b)
  inside : ∀ v ∈ vs, v ≠ P.entry (P.tag v) → ∀ i,
    g.parent v i ∈ body P vs (P.tag v)
  width : ∀ b, ((body P vs b).filter g.retic).card ≤ k

/-- Unobserved vertices have the binary network degrees. A part containing
one has at least two outgoing bridges. -/
structure Normal [Fintype B] (P : Partition V B) (g : Net V) (vs : List V)
    (k : ℕ) (fixed : V → Prop) : Prop extends Split P g vs k where
  upper : ∀ v ∈ vs, (g.children vs.toFinset v).card ≤ 2
  lower : ∀ v ∈ vs, ¬fixed v → 2 ≤ (g.children vs.toFinset v).card + bit (g.retic v)
  fork : ∀ v ∈ vs, ¬fixed v → 2 ≤ (branches P g vs (P.tag v)).card

def agrees (fixed : V → Prop) (x y : V → A) := ∀ v, fixed v → x v = y v

def localCharge (g : Net V) (vs : List V) (P : Partition V B) (b : B)
    (s : Switch V) (x : V → A) :=
  energy g mismatch ((body P vs b).erase (P.entry b)) s x

def change (x y : V → A) (v : V) := bit (x v ≠ y v)

def active (P : Partition V B) (vs : List V) (x y : V → A) (b : B) :=
  bit (∃ v ∈ body P vs b, x v ≠ y v)

def load (g : Net V) (s t : Switch V) (x y : V → A) (v : V) :=
  arc g mismatch s x v + arc g mismatch t y v

def noise (g : Net V) (vs : List V) (P : Partition V B)
    (s t : Switch V) (x y : V → A) (b : B) :=
  localCharge g vs P b s x + localCharge g vs P b t y

def widthLoss (k : ℕ) := 4*k+1
def scale (k : ℕ) := 6 * widthLoss k

def patch (pin : V → Prop) (x y : V → A) : V → A := fun v => if pin v then x v else y v

structure Plan (V R C : Type) where
  pin : R → V → Prop
  zone : R → V → C

def Plan.sparse [Fintype R] (p : Plan V R C) (S : Finset V) :=
  ∀ v ∈ S, ∑ r, bit (p.pin r v) ≤ 2

def Plan.sealed (p : Plan V R C) (g : Net V) (S : Finset V) :=
  ∀ r, ∀ v ∈ S, ∀ b, g.parent v b ≠ g.sink →
    p.zone r (g.parent v b) = p.zone r v ∨ p.pin r (g.parent v b)

def pinned (p : Plan V R C) (fixed : V → Prop) (r : R)
    (x y : V → A) := agrees (fun v => fixed v ∨ p.pin r v) x y

def stable (p : Plan V R C) (g : Net V) (d : A → A → ℕ) (S : Finset V)
    (fixed : V → Prop) (s : Switch V) (x : V → A) :=
  ∀ r t y, pinned p fixed r x y → energy g d S s x ≤ energy g d S t y

def stationary (p : Plan V R C) (g : Net V) (d : A → A → ℕ) (S : Finset V)
    (fixed : V → Prop) (s : Switch V) (x : V → A) :=
  ∀ r c t y, pinned p fixed r x y →
    energy g d (group S (p.zone r) c) s x ≤ energy g d (group S (p.zone r) c) t y

def localSize (k h : ℕ) := (k+1) * (2^h-1)

structure Layers (S : Finset V) (k h : ℕ) where
  depth : V → ℕ
  shorter : V → V
  limit : ∀ v ∈ S, depth v < h
  seeds : (S.filter (fun u => depth u = 0)).card ≤ k+1
  prev : ∀ v ∈ S, depth v ≠ 0 → shorter v ∈ S ∧ depth (shorter v) + 1 = depth v
  binary : ∀ u ∈ S, (S.filter (fun v => depth v ≠ 0 ∧ shorter v = u)).card ≤ 2

def BlockOpt (g : Net V) (d : A → A → ℕ) (S : Finset V)
    (fixed : V → Prop) (x : V → A) :=
  mn fun s : Switch V => mn fun f : V → A =>
    energy g d S s (patch fixed x f)

end
end BlockParsimony
