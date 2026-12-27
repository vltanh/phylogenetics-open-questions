module

public import FixedTreeParsimony.Defs

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

abbrev Site := ℕ → Bool
abbrev Edges := List (ℕ × ℕ)

def AtTips (g : Augmentation) (c : Site) (σ : Vertex → Bool) : Prop :=
  ∀ v ∈ g.vertices, ∀ x, g.labels v = some x → σ v = c x

def Feasible (g : Augmentation) (c : Site) (v : ℕ) : Prop :=
  ∃ a, g.isSwitching a ∧ ∃ σ, AtTips g c σ ∧ changes a σ = v

abbrev Cost := Edge → ℕ
abbrev Mask := Edge → Bool
abbrev Colour := Address → Bool

def count (T : Tree) (w : Cost) := ∑ e ∈ treeArcs T, w e
def mass (D : Mask) (e : Edge) := (D e).toNat
def diff (x y : Bool) : ℕ := if x = y then 0 else 1
def debit (D : Mask) (σ : Colour) (e : Edge) := if D e then 0 else diff (σ e.1) (σ e.2)

def Match (T : Tree) (c : Site) (σ : Colour) :=
  ∀ u ∈ addresses T, ∀ x, treeLabel T u = some x → σ u = c x

/-- The lower bound only uses a subdivision, an arc budget and acyclicity. -/
def Augmentation.relaxed (g : Augmentation) (T : Tree) (B : ℕ) : Prop :=
  Subdivision T g.vertices g.vertical g.root g.labels ∧ g.transfers.card ≤ B ∧
  (∀ e ∈ g.transfers, e.1 ∈ g.vertices ∧ e.2 ∈ g.vertices) ∧
  (∃ r : Vertex → ℕ, ∀ e ∈ g.arcs, r e.1 < r e.2)

def Augmentation.reduced (g : Augmentation) : Prop :=
  ∀ v ∈ g.vertices, inDegree g.vertical v = 1 → outDegree g.vertical v = 1 →
    ∃ e ∈ g.transfers, v = e.1 ∨ v = e.2

/-- All unary subdivision vertices participate, and all event endpoints
are immediately above tips on their respective vertical branches. -/
def Augmentation.pendant (g : Augmentation) : Prop :=
  g.reduced ∧
  ∀ e ∈ g.transfers, ∀ v, v = e.1 ∨ v = e.2 →
    ∃ u, (v,u) ∈ g.vertical ∧ ∃ x, g.labels u = some x

/-- Positions related by `together` must use the same switching. Equality
allows columnwise scoring. The universal relation gives a single block. -/
def ChoiceDecision (allow : Augmentation → Prop) (data : Alignment) (K : ℕ)
    (together : Fin data.length → Fin data.length → Prop) : Prop :=
  ∃ g : Augmentation, allow g ∧
  ∃ a : Fin data.length → Finset Arc, ∃ σ : Fin data.length → Vertex → Bool,
    (∀ i, g.isSwitching (a i)) ∧
    (∀ i j, together i j → a i = a j) ∧
    (∀ i v, v ∈ g.vertices → ∀ x, g.labels v = some x → σ i v = (data.get i) x) ∧
    ∑ i, changes (a i) (σ i) ≤ K

def PartitionDecision (base : Tree) (B : ℕ) (data : Alignment) (K : ℕ)
    (together : Fin data.length → Fin data.length → Prop) : Prop :=
  ChoiceDecision (fun g => g.valid base B) data K together

namespace Cut

def inside (n : ℕ) (E : Edges) : Prop := ∀ e ∈ E, e.1 < n ∧ e.2 < n
def cutSize (E : Edges) (f : Site) : ℕ :=
  (E.map fun e => if f e.1 = f e.2 then 0 else 1).sum

def pos (i : ℕ) (b : Bool) := 2 * i + b.toNat
def tax (i : ℕ) (b : Bool) (j : ℕ) := 3 * pos i b + 1 + j
def bud (i : ℕ) (b : Bool) : Tree :=
  .fork (.fork (.leaf (tax i b 0)) (.leaf (tax i b 1))) (.leaf (tax i b 2))
def pair (i : ℕ) : Tree := .fork (bud i false) (bud i true)
def base : ℕ → Tree
  | 0 => .leaf 0
  | n+1 => .fork (pair n) (base n)

def encodeSite (F : ℕ → Bool → ℕ → Bool) : Site :=
  fun x => if x = 0 then false
    else F ((x - 1) / 6) (decide (3 ≤ (x - 1) % 6)) ((x - 1) % 3)

def force (i : ℕ) := encodeSite (fun x _ j => decide (x = i ∧ j = 0))

def designated (e : ℕ × ℕ) (p : Bool) (i : ℕ) (b : Bool) : Bool :=
  decide ((i = e.1 ∧ b = p) ∨ (i = e.2 ∧ b = !p))

def test (e : ℕ × ℕ) (p : Bool) := encodeSite (fun i b j =>
  if j = 0 then true else if j = 1 then !(designated e p i b) else designated e p i b)

def margin (n : ℕ) (E : Edges) := E.length * (4 * n + 2)
def weight (n : ℕ) (E : Edges) := margin n E + 1
def tests (E : Edges) := E.flatMap (fun e => [test e false,test e true])
def data (n : ℕ) (E : Edges) : Alignment :=
  (List.range n).flatMap (fun i => List.replicate (weight n E) (force i)) ++ tests E
def cap (n : ℕ) (E : Edges) := n * weight n E + margin n E

def singletonSite (x : ℕ) : Site := fun y => decide (x = y)

def separated (n : ℕ) (E : Edges) : Alignment :=
  data n E ++ (List.range (6*n+1)).map singletonSite

end Cut

end
end FixedTreeParsimony
