module

public import SpectralRecovery.Model

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel History

inductive Event (E : Type*) where
  | split (child left right : E) (γ ρ : ℝ)
  | join (children : Finset E) (parent : E)

variable {E : Type*}

def Event.inputs : Event E → Finset E
  | .split c _ _ _ _ => {c}
  | .join C _ => C

def Event.outputs : Event E → Finset E
  | .split _ l r _ _ => {l,r}
  | .join _ p => {p}

def Event.route : Event E → PairKernel E
  | .split c l r γ ρ => splitKernel c l r γ ρ
  | .join C p => mergeKernel C p

def Event.Good : Event E → Prop
  | .split _ l r γ ρ => l ≠ r ∧ 0 < γ ∧ γ < 1 ∧ 0 ≤ ρ ∧ ρ ≤ 1
  | .join C _ => C.Nonempty

def Event.Mixing : Event E → Prop
  | .split _ _ _ _ ρ => ρ < 1
  | .join _ _ => True

def ages [Fintype E] (b : E → ℝ) : Finset ℝ := Finset.univ.image b
def newEdges [Fintype E] (b : E → ℝ) (u : ℝ) : Finset E :=
  Finset.univ.filter (fun i => b i = u)
def oldEdges [Fintype E] (d : E → Option ℝ) (u : ℝ) : Finset E :=
  Finset.univ.filter (fun i => d i = some u)

/-- A dated single-leaf ancestral DAG. Event ages identify vertices.
The unique initial and terminal edges represent the leaf and the root stem.
Each positive event consumes and creates precisely its incident populations. -/
structure Dated (E : Type*) [Fintype E] where
  leaf : E
  stem : E
  rate : E → ℝ
  birth : E → ℝ
  death : E → Option ℝ
  event : ℝ → Event E
  positive : ∀ i, 0 < rate i
  start : ∀ i, 0 ≤ birth i
  source : ∀ i, birth i = 0 ↔ i = leaf
  terminal : ∀ i, death i = none ↔ i = stem
  duration : ∀ i u, death i = some u → birth i < u
  attached : ∀ i u, death i = some u → u ∈ ages birth
  valid : ∀ u ∈ ages birth, 0 < u → (event u).Good
  inputs : ∀ u ∈ ages birth, 0 < u → (event u).inputs = oldEdges death u
  outputs : ∀ u ∈ ages birth, 0 < u → (event u).outputs = newEdges birth u

namespace Dated

variable [Fintype E] (G : Dated E)

def Mixing : Prop :=
  ∀ u ∈ ages G.birth, 0 < u → (G.event u).Mixing

def live (t : ℝ) : Finset E :=
  Finset.univ.filter (fun i => G.birth i ≤ t ∧ ∀ d, G.death i = some d → t < d)

def past (t : ℝ) : Finset ℝ := (ages G.birth).filter (· < t)

def prev (t : ℝ) (ht : 0 < t) : ℝ :=
  (G.past t).max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨G.leaf, Finset.mem_univ _, (G.source _).mpr rfl⟩, ht⟩⟩

def step (t : ℝ) (P : PairState E) : PairState E :=
  if t ∈ ages G.birth then push P (G.event t).route else P

def compute : ℕ → ℝ → PairState E
  | 0, _ => initial G.leaf
  | n+1, t => if ht : 0 < t then
      G.step t (survive G.rate (t - G.prev t ht) (compute n (G.prev t ht)))
    else initial G.leaf

def post (t : ℝ) : PairState E := G.compute (G.past t).card t

def pre (t : ℝ) (ht : 0 < t) : PairState E :=
  survive G.rate (t - G.prev t ht) (G.post (G.prev t ht))

def records : E → ExpEdge :=
  edgeFromBirth G.rate G.birth G.death (fun i => G.post (G.birth i))

def hazard (t : ℝ) : ℝ :=
  if 0 < t then ∑ i, G.rate i * G.post t i i else 0

def HybridAge (t : ℝ) : Prop :=
  t ∈ ages G.birth ∧ 0 < t ∧ ∃ c l r γ ρ, G.event t = .split c l r γ ρ

def MergeAge (t : ℝ) : Prop :=
  t ∈ ages G.birth ∧ 0 < t ∧
    ∃ C p, G.event t = .join C p ∧ ∃ i ∈ C, ∃ j ∈ C, i ≠ j

def HybridAt (t : ℝ) (c l r : E) (γ ρ : ℝ) : Prop :=
  t ∈ ages G.birth ∧ 0 < t ∧
    (G.event t = .split c l r γ ρ ∨ G.event t = .split c r l (1-γ) ρ)

end Dated

end
end SpectralRecovery
