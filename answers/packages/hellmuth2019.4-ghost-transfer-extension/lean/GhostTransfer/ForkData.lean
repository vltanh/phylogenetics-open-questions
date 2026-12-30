module

public import GhostTransfer.Common

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

namespace Host

variable {W : Type} [Fintype W] (N : Host W S)

structure Standard : Prop where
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
      (2 ≤ (N.prev x).card ∧ (N.nexts x).card = 1)

end Host

def Possible : Prop :=
  ∃ (W : Type) (_ : Fintype W) (N : Host W S) (μ : V → Locus W) (γ : V → ℚ)
    (landing : V → W × W), N.Standard ∧ Dated I N μ γ landing

def donors : Finset V := univ.filter fun v => I.event v = .transfer

inductive Socket (V S : Type) where
  | plant
  | crown
  | gene (v : V)
  | upper (s : S)
  | lower (s : S)
  | tip (s : S)
  deriving Fintype, DecidableEq

namespace Forks

def guide (v : V) : S :=
  if h : ∃ s, Support I v s then Classical.choose h else I.species v

def attach (v : V) : Socket V S := if Top I v then .crown else .gene (I.parent v)
def arrival (v : V) : Socket V S × Socket V S := (attach I v,.gene v)

def leafAt (v : V) (s : S) : Prop := I.event v = .leaf ∧ I.species v = s
def donateAt (v : V) (s : S) : Prop := I.event v = .transfer ∧ guide I v = s

def link (x : Socket V S) : Socket V S → Prop
  | .plant => False
  | .crown => x = .plant
  | .gene v => x = attach I v
  | .upper s => x = .crown ∨ ∃ u, x = .gene u ∧ (leafAt I u s ∨ donateAt I u s)
  | .lower s => x = .upper s ∨ ∃ u, x = .gene u ∧ leafAt I u s
  | .tip s => x = .lower s

def net : Host (Socket V S) S where
  nodes := univ
  edge := link I
  plant := .plant
  tip := .tip
  day
    | .plant => -1
    | .crown => 0
    | .gene u => 2 * (I.depth u : ℚ) + 2 + if I.event u = .speciation then 0 else 1/2
    | .upper _ => 2 * (maxDepth I : ℚ) + 3
    | .lower _ => 2 * (maxDepth I : ℚ) + 4
    | .tip _ => 2 * (maxDepth I : ℚ) + 5

def image (v : V) : Locus (Socket V S) :=
  if I.event v = .leaf then .inl (.tip (I.species v))
  else if I.event v = .speciation then .inl (.gene v) else .inr (arrival I v)

end Forks

end
end GhostTransfer
