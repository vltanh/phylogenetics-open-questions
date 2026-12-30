module

public import BlockParsimony.Bands
public import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V B : Type}

def Net.near (g : Net V) (S : Finset V) (v : V) :=
  (g.parents v ∩ S) ∪ g.children S v

structure Binary [Fintype B] (P : Partition V B) (g : Net V) (vs : List V)
    (k : ℕ) (fixed : V → Prop) : Prop extends Normal P g vs k fixed where
  degree : ∀ v ∈ vs, (g.near vs.toFinset v).card ≤ 3
  core : ∀ b, 2 ≤ (body P vs b).card → ∀ v ∈ body P vs b,
    2 ≤ (g.near (body P vs b) v).card

inductive Route (g : Net V) (S : Finset V) (o : V) : V → ℕ → Prop
  | source : Route g S o o 0
  | move {u v : V} {n : ℕ} : v ∈ S → u ∈ g.near S v →
      Route g S o u n → Route g S o v (n+1)

def localHeight (P : Partition V B) (g : Net V) (vs : List V) (v : V) :=
  sInf {n : ℕ | Route g (body P vs (P.tag v)) (P.entry (P.tag v)) v n}

structure Survey (P : Partition V B) (g : Net V) (vs : List V) where
  depth : V → ℕ
  prev : V → V
  top : ∀ b, depth (P.entry b) = if P.before g b = g.sink then 0
    else depth (P.before g b) + 1
  high : ∀ v ∈ vs, depth (P.entry (P.tag v)) ≤ depth v
  origin : ∀ v ∈ vs, depth (P.entry (P.tag v)) = depth v → v = P.entry (P.tag v)
  near : ∀ v ∈ vs, ∀ i, g.parent v i ≠ g.sink →
    depth (g.parent v i) ≤ depth v + 1 ∧ depth v ≤ depth (g.parent v i) + 1
  shorter : ∀ v ∈ vs, depth v ≠ 0 →
    prev v ∈ g.near vs.toFinset v ∧ depth (prev v) + 1 = depth v
  own : ∀ v ∈ vs, v ≠ P.entry (P.tag v) → prev v ∈ body P vs (P.tag v)

def slice (S : Finset V) (depth : V → ℕ) (n : ℕ) :=
  S.filter fun v => depth v = n

def slab {h : ℕ} (r : Fin h) (d : ℕ) := (d + r.val) / h

def floorAt {h : ℕ} (r : Fin h) (m : ℕ) := m*h - r.val

def boundary {h : ℕ} (r : Fin h) (d : ℕ) :=
  (d+r.val)%h = 0 ∨ (d+r.val)%h = h-1

def shiftKey (P : Partition V B) (g : Net V) (vs : List V)
    (q : Survey P g vs) {h : ℕ} (r : Fin h) (t : V → B) (v : V) :=
  if slab r (q.depth v) = slab r (q.depth (P.entry (P.tag v))) then t v else P.tag v

def colours (P : Partition V B) (g : Net V) (vs : List V)
    (q : Survey P g vs) {h : ℕ} (r : Fin h) (t : V → B) :=
  ∀ b, t (P.entry b) =
    if P.before g b = g.sink ∨
      slab r (q.depth (P.before g b)) ≠ slab r (q.depth (P.entry b)) then b
    else shiftKey P g vs q r t (P.before g b)

def spaced (P : Partition V B) (g : Net V) (vs : List V)
    (q : Survey P g vs) (h : ℕ) (t : Fin h → V → B) : Plan V (Fin h) (B × Finset V) :=
  ⟨fun r v => boundary r (q.depth v),fun r v =>
    (shiftKey P g vs q r (t r) v, slice vs.toFinset (fun u => slab r (q.depth u)) (slab r (q.depth v)))⟩

def Fit {R C : Type} (p : Plan V R C) (g : Net V) (S : Finset V) (k h : ℕ) :=
  p.sealed g S ∧ ∀ r c, (group S (p.zone r) c).card ≤ 2 * localSize k h

end
end BlockParsimony
