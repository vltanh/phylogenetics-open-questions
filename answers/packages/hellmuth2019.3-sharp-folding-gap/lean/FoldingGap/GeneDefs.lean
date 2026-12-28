module

public import FoldingGap.Defs

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

/-- Internal gene vertices indexed by I. The positions in buds are distinct
gene occurrences, including equal labels at the same parent. -/
structure Gene (I S : Type) where
  root : I
  branch : I → Finset I
  buds : I → List S
  tick : I → ℕ
  colors : I → Finset S
  spec : I → Prop

variable {I S V : Type}

namespace Gene

def step (T : Gene I S) (i j : I) := j ∈ T.branch i

def degree (T : Gene I S) (i : I) := (T.branch i).card + (T.buds i).length

def full (T : Gene I S) := ∀ i, T.degree i = 2

def childColor (T : Gene I S) (i : I) (X : Finset S) :=
  (∃ a ∈ T.buds i, X = {a}) ∨ ∃ j ∈ T.branch i, X = T.colors j

def well (T : Gene I S) := ∀ i, T.spec i →
  ∃ X Y, T.childColor i X ∧ T.childColor i Y ∧ X ≠ Y

structure Good (T : Gene I S) [Fintype S] : Prop where
  species : 2 ≤ Fintype.card S
  top : T.colors T.root = univ
  noParent : ∀ i, T.root ∉ T.branch i
  parent : ∀ j, j ≠ T.root → ∃! i, j ∈ T.branch i
  increasing : ∀ i, ∀ j ∈ T.branch i, T.tick i < T.tick j
  branching : ∀ i, 2 ≤ T.degree i
  nonempty : ∀ i, (T.colors i).Nonempty
  support : ∀ i a, a ∈ T.colors i ↔ a ∈ T.buds i ∨ ∃ j ∈ T.branch i, a ∈ T.colors j

def Mixed (T : Gene I S) (i : I) := 2 ≤ (T.colors i).card

abbrev Core (T : Gene I S) := {i : I // T.Mixed i}

def port (T : Gene I S) (i : I) (a : S) :=
  a ∈ T.buds i ∨ ∃ j ∈ T.branch i, T.colors j = {a}

def ports (T : Gene I S) [Fintype S] (i : I) := univ.filter (T.port i)

def inside (T : Gene I S) [Fintype I] (i : I) :=
  univ.filter fun j : T.Core => j.val ∈ T.branch i

variable [Fintype I]

def genes (T : Gene I S) := ∑ i, (T.buds i).length

def copies (T : Gene I S) (a : S) := ∑ i, (T.buds i).count a

def sites (T : Gene I S) (a : S) := univ.filter fun i : T.Core => T.port i.val a

def d (T : Gene I S) (a : S) := (T.sites a).card

def incidence (T : Gene I S) [Fintype S] := ∑ a, T.d a

def merged (T : Gene I S) [Fintype S] := univ.filter fun a => 2 ≤ T.d a

abbrev Gate (T : Gene I S) := {a : S // 2 ≤ T.d a}

/-- Labels for the pre-cleaning multigraph. A joint code is active only
for a species with repeated occurrences. -/
inductive Raw (I S : Type)
  | plant
  | node : I → Raw I S
  | joint : S → Raw I S
  | tip : S → Raw I S
  deriving Fintype

def rawSlot (T : Gene I S) (a : S) : Raw I S :=
  if 2 ≤ T.copies a then .joint a else .tip a

def rawArity (T : Gene I S) : Raw I S → Raw I S → ℕ
  | .plant, .node j => if j = T.root then 1 else 0
  | .node i, .node j => if j ∈ T.branch i then 1 else 0
  | .node i, .joint a => if 2 ≤ T.copies a then (T.buds i).count a else 0
  | .node i, .tip a => if 2 ≤ T.copies a then 0 else (T.buds i).count a
  | .joint a, .tip b => if a = b ∧ 2 ≤ T.copies a then 1 else 0
  | _, _ => 0

def rawStep (T : Gene I S) (u v : Raw I S) := 0 < T.rawArity u v

def mono (T : Gene I S) (a : S) (u : Raw I S) :=
  u ≠ .tip a ∧ ∀ b, Relation.ReflTransGen T.rawStep u (.tip b) ↔ b = a

def entrance (T : Gene I S) (a : S) (u : Raw I S) :=
  ¬ T.mono a u ∧ ∃ v, T.rawStep u v ∧ T.mono a v

def endParent (T : Gene I S) (a : S) (u : Raw I S) :=
  T.entrance a u ∨ ((∀ v, ¬ T.mono a v) ∧ T.rawStep u (.tip a))

/-- A retained internal vertex, a terminal hybrid, the plant or a species leaf. -/
inductive Code (T : Gene I S)
  | plant
  | node : T.Core → Code T
  | joint : T.Gate → Code T
  | tip : S → Code T
  deriving Fintype

def gate (T : Gene I S) (a : S) : T.Code :=
  if h : 2 ≤ T.d a then .joint ⟨a,h⟩ else .tip a

def entry (T : Gene I S) : T.Code :=
  if h : T.Mixed T.root then .node ⟨T.root,h⟩ else .plant

def tickBound (T : Gene I S) := univ.sup T.tick

def height (T : Gene I S) : T.Code → ℕ
  | .plant => 0
  | .node i => T.tick i + 1
  | .joint _ => T.tickBound + 2
  | .tip _ => T.tickBound + 3

variable [Fintype S]

def next (T : Gene I S) : T.Code → Finset T.Code
  | .plant => {T.entry}
  | .node i => (T.inside i.val).image Code.node ∪ (T.ports i.val).image T.gate
  | .joint s => {.tip s.val}
  | .tip _ => ∅

def network (T : Gene I S) : Graph T.Code S where
  root := .plant
  top := T.entry
  leaf := Code.tip
  rank := T.height
  parents := fun v => (univ.filter fun u => v ∈ T.next u).toList
  children := fun v => (T.next v).toList

end Gene

/-- The location of a duplication is the arc (tail, head). A speciation uses
the same vertex for both endpoints. -/
structure Placement (I V : Type) where
  tail : I → V
  head : I → V

def imageOfChild (T : Gene I S) (N : Graph V S) (f : Placement I V) (i : I) (v : V) :=
  (∃ s ∈ T.buds i, N.leaf s = v) ∨ ∃ j ∈ T.branch i, f.head j = v

def Ordered (T : Gene I S) (N : Graph V S) (f : Placement I V) (i j : I) :=
  (¬ T.spec i ∧ ¬ T.spec j ∧ f.head i = f.head j ∧ f.tail i = f.tail j) ∨
    (Reach N (f.head i) (f.tail j) ∧ (T.spec i → T.spec j → f.head i ≠ f.head j))

structure Fits (T : Gene I S) (N : Graph V S) (f : Placement I V) : Prop where
  event : ∀ i, if T.spec i then f.tail i = f.head i else Arc N (f.tail i) (f.head i)
  split : ∀ i, T.spec i → ∃ x y,
    imageOfChild T N f i x ∧ imageOfChild T N f i y ∧ Fork N (f.head i) x y
  edge : ∀ i, ∀ j ∈ T.branch i, Ordered T N f i j
  tip : ∀ i, ∀ a ∈ T.buds i, Reach N (f.head i) (N.leaf a) ∧
    (T.spec i → f.head i ≠ N.leaf a)

def Reconciles (T : Gene I S) (N : Graph V S) := ∃ f, Fits T N f

def meets (N : Graph V S) (x y : V) := ∃ a, Reach N x (N.leaf a) ∧ Reach N y (N.leaf a)

end FoldingGap
