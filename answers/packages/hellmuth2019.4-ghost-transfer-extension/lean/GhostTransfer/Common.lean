module

public import GhostTransfer.Defs

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

def Diverse : Prop :=
  ∀ u, I.event u = .speciation → ∃ s t, Support I u s ∧ Support I u t ∧ s ≠ t

def signal : V ⊕ S → S → Prop
  | .inl u, s => Support I u s
  | .inr t, s => t = s

def Top (v : V) : Prop := v = I.root ∨ I.crossed v = true

def Retain (f : V → V ⊕ S) (u : V) : Prop :=
  ∃ v w, VEdge I u v ∧ VEdge I u w ∧ f v ≠ f w

structure Core where
  front : V → V ⊕ S
  back : V → Option V
  leaf : ∀ v, I.event v = .leaf → front v = .inr (I.species v)
  split : ∀ v, Retain I front v → front v = .inl v
  pass : ∀ u v, ¬ Retain I front u → VEdge I u v → front u = front v
  top : ∀ v, Top I v → back v = none
  previous : ∀ u v, VEdge I u v → back v = if Retain I front u then some u else back u

structure Host (W S : Type) where
  nodes : Finset W
  edge : W → W → Prop
  plant : W
  tip : S → W
  day : W → ℚ

abbrev Locus (W : Type) := W ⊕ (W × W)
def finish {W : Type} : Locus W → W
  | .inl v => v
  | .inr e => e.2

def start {W : Type} : Locus W → W
  | .inl v => v
  | .inr e => e.1

namespace Host

variable {W : Type} [Fintype W] (N : Host W S)

def path (x y : W) := Relation.ReflTransGen N.edge x y
def prev (x : W) := univ.filter fun y => N.edge y x
def nexts (x : W) := univ.filter fun y => N.edge x y
def hybrids := N.nodes.filter fun x => 2 ≤ (N.prev x).card
def excess := ∑ x ∈ N.nodes, ((N.prev x).card - 1)

def above (x y : Locus W) : Prop := x = y ∨ N.path (finish x) (start y)
def arcDay (e : W × W) (d : ℚ) : Prop := N.edge e.1 e.2 ∧ N.day e.1 < d ∧ d < N.day e.2
def separates (z x y : W) : Prop :=
  ∃ a b, N.edge z a ∧ N.edge z b ∧ a ≠ b ∧ N.path a x ∧ N.path b y

structure Endpoints : Prop where
  ends : ∀ x y, N.edge x y → x ∈ N.nodes ∧ y ∈ N.nodes
  labels : Function.Injective N.tip
  tips : ∀ s, N.tip s ∈ N.nodes ∧ N.nexts (N.tip s) = ∅

def sole (s : S) : Finset W :=
  N.nodes.filter fun x => N.path x (N.tip s) ∧ ∀ t, N.path x (N.tip t) → t = s

def contribution (s : S) := ∑ x ∈ N.sole s, ((N.prev x).card - 1)

structure Regular : Prop where
  species_count : 2 ≤ Fintype.card S
  ends : ∀ x y, N.edge x y → x ∈ N.nodes ∧ y ∈ N.nodes
  acyclic : ∀ x, ¬ Relation.TransGen N.edge x x
  reachable : ∀ x ∈ N.nodes, N.path N.plant x
  dates : ∀ x y, N.edge x y → N.day x < N.day y
  root : N.plant ∈ N.nodes ∧ N.prev N.plant = ∅
  stem : ∃ x, N.nexts N.plant = {x} ∧ (N.prev x).card = 1 ∧ 2 ≤ (N.nexts x).card
  labels : Function.Injective N.tip
  tips : ∀ s, N.tip s ∈ N.nodes ∧ (N.prev (N.tip s)).card = 1 ∧ N.nexts (N.tip s) = ∅
  internal : ∀ x ∈ N.nodes, x ≠ N.plant → (∀ s, x ≠ N.tip s) →
    ((N.prev x).card = 1 ∧ 2 ≤ (N.nexts x).card) ∨
      (2 ≤ (N.prev x).card ∧ ∃ s, N.nexts x = {N.tip s})

end Host

structure Dated {W : Type} (N : Host W S) (μ : V → Locus W) (γ : V → ℚ)
    (landing : V → W × W) : Prop where
  leaves : ∀ v, I.event v = .leaf → μ v = .inl (N.tip (I.species v))
  specs : ∀ u, I.event u = .speciation → ∃ z v w, μ u = .inl z ∧
    VEdge I u v ∧ VEdge I u w ∧ N.separates z (finish (μ v)) (finish (μ w))
  events : ∀ u, I.event u ≠ .leaf → I.event u ≠ .speciation →
    ∃ e, μ u = .inr e ∧ N.arcDay e (γ u)
  vertical : ∀ u v, Relation.TransGen (VEdge I) u v →
    N.above (μ u) (μ v) ∧ (μ u = μ v → ∃ e, μ u = .inr e)
  crosses : ∀ v, I.crossed v = true →
    ¬ N.above (μ (I.parent v)) (μ v) ∧ ¬ N.above (μ v) (μ (I.parent v)) ∧
    N.arcDay (landing v) (γ (I.parent v)) ∧ N.above (.inr (landing v)) (μ v)
  increasing : ∀ u v, v ≠ I.root → I.parent v = u → γ u < γ v
  sync : ∀ v z, μ v = .inl z → γ v = N.day z

def ExactSupport {W : Type} (N : Host W S) (μ : V → Locus W) : Prop :=
  ∀ v s, N.path (finish (μ v)) (N.tip s) ↔ Support I v s

def Realizable : Prop :=
  ∃ (W : Type) (_ : Fintype W) (N : Host W S) (μ : V → Locus W) (γ : V → ℚ)
    (landing : V → W × W), N.Regular ∧ Dated I N μ γ landing ∧ ExactSupport I N μ

def Witness (s : S) (R : Finset V) : Prop :=
  (∀ u ∈ R, I.event u = .speciation ∧ Support I u s) ∧
  ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ∀ t, Support I u t → Support I v t → t = s

def frequency (s : S) : ℕ :=
  ((univ : Finset (Leaf I)).filter fun l => I.species l.val = s).card

def shared : Finset S := univ.filter fun s => 2 ≤ frequency I s

def Saturated : Prop :=
  ∀ s ∈ shared I, ∃ R, Witness I s R ∧ frequency I s ≤ R.card

def Safe : Prop :=
  ∀ v, I.crossed v = true → I.event v = .leaf → ¬ Support I (I.parent v) (I.species v)

def active := ∃ v, I.crossed v = true

structure Sketch extends Core I where
  height : ℕ
  level : V → Fin (height+1)
  fixed : ∀ u v, VEdge I u v → level u = level v
  pair : active I → ∃ v w, Top I v ∧ Top I w ∧ level v = 0 ∧ level w = 0 ∧ front v ≠ front w
  cover : active I → ∀ i : Fin (height+1), 0 < i.val → ∃ v, Top I v ∧ level v = i
  unique : ∀ v w, Top I v → Top I w → level v = level w → front v = front w → v = w

inductive Site (n : ℕ) (V S : Type) where
  | plant
  | crown (k : Fin (n+1))
  | branch (u : V)
  | hybrid (s : S)
  | species (s : S)
  deriving Fintype, DecidableEq

namespace Sketch

variable {I} (A : Sketch I)

def base (v : V) : Site A.height V S :=
  if active I then .crown (A.level v) else .plant

def previousGate (i : Fin (A.height+1)) : Site A.height V S :=
  if h : i.val < A.height then .crown ⟨i.val+1,by omega⟩ else .plant

def entry (v : V) : Site A.height V S :=
  match A.back v with
  | none => A.base v
  | some u => .branch u

def sources (s : S) : Finset (Site A.height V S) :=
  ((univ : Finset (Leaf I)).filter fun l => I.species l.val = s).image fun l => A.entry l.val

def terminal (s : S) : Site A.height V S :=
  if 2 ≤ (A.sources s).card then .hybrid s else .species s

def aim (v : V) : Site A.height V S :=
  match A.front v with
  | .inl u => .branch u
  | .inr s => A.terminal s

def incoming (v : V) : Site A.height V S × Site A.height V S := (A.entry v, A.aim v)
def image (v : V) : Locus (Site A.height V S) :=
  if I.event v = .leaf then .inl (.species (I.species v))
  else if I.event v = .speciation then .inl (.branch v) else .inr (A.incoming v)

def live : Site A.height V S → Prop
  | .plant => True
  | .crown _ => active I
  | .branch u => Retain I A.front u
  | .hybrid s => 2 ≤ (A.sources s).card
  | .species _ => True

def wire (x y : Site A.height V S) : Prop :=
  (∃ i, active I ∧ x = A.previousGate i ∧ y = .crown i) ∨
  (∃ v, x = A.entry v ∧ y = A.aim v) ∨
  (∃ s, 2 ≤ (A.sources s).card ∧ x = .hybrid s ∧ y = .species s)

def host : Host (Site A.height V S) S where
  nodes := univ.filter A.live
  edge := A.wire
  plant := .plant
  tip := .species
  day
    | .plant => - (A.height : ℚ) - 1
    | .crown i => - (i.val : ℚ)
    | .branch u => 2 * (I.depth u : ℚ) + 2 + if I.event u = .speciation then 0 else 1/2
    | .hybrid _ => 2 * (maxDepth I : ℚ) + 4
    | .species _ => 2 * (maxDepth I : ℚ) + 5

end Sketch

end
end GhostTransfer
