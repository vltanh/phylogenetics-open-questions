module

public import BlockParsimony.Bands

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {A V I R C : Type}

def frozenData (p : Plan V R C) (fixed : V → Prop) (r : R) :=
  fun v => fixed v ∨ p.pin r v

def exposed (g : Net V) (nodes : List V) (held : V → Prop) :=
  ∀ v ∈ nodes, ∀ b, g.parent v b ≠ g.sink → g.parent v b ∈ nodes ∨ held (g.parent v b)

def insideNet (g : Net V) (nodes : List V) : Net V :=
  ⟨g.sink,fun v b => if g.parent v b ∈ nodes then g.parent v b else g.sink⟩

def externalPrice (g : Net V) (nodes : List V) (s : Switch V) (x : V → A)
    (v : V) (a : A) :=
  let u := g.parent v (s v)
  if u ∈ nodes ∨ u = g.sink then 0 else mismatch a (x u)

def terminalPrice (g : Net V) (nodes : List V) (s : Switch V) (held : V → Prop)
    (x : V → A) : Table V A := fun v a =>
  if v = g.sink then 0 else
  externalPrice g nodes s x v a +
    if held v ∧ a ≠ x v then nodes.toFinset.card+1 else 0

def simple (f : A → ℕ) (b : A) := mn fun a => f a + mismatch a b

def forest (g : Net V) (nodes : List V) (s : Switch V) (held : V → Prop)
    (x : V → A) : ℕ :=
  mn (peel (insideNet g nodes) simple s (terminalPrice g nodes s held x) nodes g.sink)

def cell (p : Plan V R C) (vs : List V) (r : R) (c : C) :=
  vs.filter (fun v => decide (p.zone r v = c))

def zoneBill [Fintype I] (g : Net V) (nodes : List V) (w : I → ℕ)
    (held : V → Prop) (X : V → I → A) :=
  let part : Piece V := ⟨nodes,g.sink⟩
  mn fun z : ↥(part.bits g) → Bool =>
    ∑ i, w i * forest g nodes (part.decode g z) held (fun v => X v i)

def simultaneous [Fintype I] (g : Net V) (p : Plan V R C) (vs : List V) (fixed : V → Prop)
    (w : I → ℕ) (X : V → I → A) (r : R) (t : Switch V) (Y : V → I → A) :=
  pinned p fixed r X Y ∧
    ∀ c, energy g (distance w) (group vs.toFinset (p.zone r) c) t Y =
      zoneBill g (cell p vs r c) w (frozenData p fixed r) X

/-- Any strict improvement by reoptimizing a full shift is a permissible move. -/
def advance [Fintype I] (g : Net V) (p : Plan V R C) (vs : List V) (fixed : V → Prop)
    (w : I → ℕ) (u v : Switch V × (V → I → A)) :=
  (∃ r, simultaneous g p vs fixed w u.2 r v.1 v.2) ∧
  energy g (distance w) vs.toFinset v.1 v.2 < energy g (distance w) vs.toFinset u.1 u.2

def descend {α : Type} (step : α → α → Prop) (a : α) : ℕ → α
  | 0 => a
  | n+1 =>
    let b := descend step a n
    if h : ∃ c, step b c then h.choose else b

def improve [Fintype I] (g : Net V) (p : Plan V R C) (vs : List V) (fixed : V → Prop)
    (w : I → ℕ) (s : Switch V) (X : V → I → A) :=
  descend (advance g p vs fixed w) (s,X) (energy g (distance w) vs.toFinset s X)

end
end BlockParsimony
