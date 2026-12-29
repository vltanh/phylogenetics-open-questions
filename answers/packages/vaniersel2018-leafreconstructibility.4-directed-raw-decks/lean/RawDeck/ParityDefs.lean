module

public import Mathlib

@[expose] public section

namespace RawDeck

/-- Codes for internal vertices. Only active codes belong to a graph. -/
inductive Site {n : ℕ} (d : Fin n → ℕ) where
  | root
  | word (w : Finset (Fin n))
  | port (i : Fin n) (b : Bool)
  | joint (s : Σ i, Fin (d i))
  deriving Fintype

structure Digraph {n : ℕ} (d : Fin n → ℕ) where
  active : Site d → Prop
  edge : Site d → Site d → Prop
  taxon : Site d → Fin n → Prop

variable {n : ℕ} {d : Fin n → ℕ}

def childOf (G : Digraph d) (v : Site d) : Sum (Site d) (Fin n) → Prop
  | .inl w => G.edge v w
  | .inr x => G.taxon v x

def Reduced (G : Digraph d) : Prop :=
  ∀ v, G.active v → (∃! u, G.edge u v) → ¬ ∃! w, childOf G v w

/-- A rooted acyclic simple digraph. Taxa are exactly the sinks. -/
structure Admissible (G : Digraph d) : Prop where
  finite : Finite (Site d)
  endpoints : ∀ u v, G.edge u v → G.active u ∧ G.active v
  tails : ∀ u i, G.taxon u i → G.active u
  height : ∃ h : Site d → ℕ, ∀ u v, G.edge u v → h u < h v
  source : G.active .root ∧ ∀ u, ¬ G.edge u .root
  unique : ∀ v, G.active v → v ≠ .root → ∃ u, G.edge u v
  branches : ∃ u v, u ≠ v ∧ G.edge .root u ∧ G.edge .root v
  observed : ∀ i, ∃ u, G.taxon u i
  internal : ∀ v, G.active v → ∃ w, childOf G v w
  reduced : Reduced G

/-- Exactly one distinguished parent and a family enumerating the other parents. -/
def Profile (G : Digraph d) (extra : Fin n → ℕ) : Prop :=
  ∀ i, ∃ v, ∃ g : Fin (extra i) → Site d, Function.Injective g ∧
    (∀ k, g k ≠ v) ∧ ∀ u, G.taxon u i ↔ u = v ∨ ∃ k, g k = u

/-- Internally disjoint paths of length three to any pair of distinct taxa. -/
def Separate (G : Digraph d) : Prop :=
  ∀ i j, i ≠ j → ∃ u v w z, u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧
    G.edge .root u ∧ G.edge u v ∧ G.taxon v i ∧
    G.edge .root w ∧ G.edge w z ∧ G.taxon z j

def ShortcutFree (G : Digraph d) : Prop :=
  (∀ u v w, G.edge u w → G.edge u v → ¬ Relation.TransGen G.edge v w) ∧
    ∀ u v i, G.taxon u i → Relation.TransGen G.edge u v → ¬ G.taxon v i

def Plural (d : Fin n → ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ 0 < d i ∧ 0 < d j

/-- Retain the internal graph and just the arcs to taxa in S. -/
def restrictTaxa (G : Digraph d) (S : Finset (Fin n)) : Digraph d :=
  { G with taxon := fun u i => G.taxon u i ∧ i ∈ S }

def WideIso (G H : Digraph d) : Prop :=
  ∃ e : Equiv.Perm (Site d), e .root = .root ∧
    (∀ u, G.active u ↔ H.active (e u)) ∧
    (∀ u v, G.edge u v ↔ H.edge (e u) (e v)) ∧
    (∀ u i, G.taxon u i ↔ H.taxon (e u) i)

def Forward (G H : Digraph d) (f : Site d → Site d) : Prop :=
  f .root = .root ∧ (∀ u v, G.edge u v → H.edge (f u) (f v)) ∧
    (∀ u i, G.taxon u i → H.taxon (f u) i)

/-- Each restricted graph is already reduced, so suppressing (1,1) vertices is inert. -/
def SameRestrictions (G H : Digraph d) : Prop :=
  ∀ S : Finset (Fin n), S ≠ Finset.univ →
    Reduced (restrictTaxa G S) ∧ Reduced (restrictTaxa H S) ∧
    WideIso (restrictTaxa G S) (restrictTaxa H S)

def accepts (p : Bool) (w : Finset (Fin n)) : Prop :=
  w.card % 2 = p.toNat

def bitAt (w : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ w)

def toggle (i : Fin n) (w : Finset (Fin n)) : Finset (Fin n) :=
  if i ∈ w then w.erase i else insert i w

def swapAt (k : Fin n) : Site d → Site d
  | .word w => .word (toggle k w)
  | .port i b => .port i (if i = k then !b else b)
  | v => v

def feeds (d : Fin n → ℕ) (i j : Fin n) : Prop := i ≠ j ∨ ¬ Plural d

def present (d : Fin n → ℕ) (p : Bool) : Site d → Prop
  | .word w => accepts p w
  | _ => True

def link (d : Fin n → ℕ) (p : Bool) : Site d → Site d → Prop
  | .root, .word w => accepts p w
  | .word w, .port i b => accepts p w ∧ bitAt w i = b
  | .port i _, .joint j => feeds d i j.1
  | _, _ => False

def observes (d : Fin n → ℕ) : Site d → Fin n → Prop
  | .port i b, j => i = j ∧ b = false
  | .joint s, j => s.1 = j
  | _, _ => False

def layered (d : Fin n → ℕ) (p : Bool) : Digraph d :=
  ⟨present d p, link d p, observes d⟩

end RawDeck
