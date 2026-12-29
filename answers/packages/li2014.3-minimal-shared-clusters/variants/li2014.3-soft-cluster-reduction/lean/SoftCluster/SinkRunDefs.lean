module

public import SoftCluster.PairDefs
public import SoftCluster.QuotientDefs

@[expose] public section

namespace SoftCluster

universe u
variable {α : Type u} [DecidableEq α] [Fintype α]

/-- The pair graph stays on the original taxa. Only the labels change. -/
inductive SinkRun (F : Finset (Finset α)) : {β : Type u} → [DecidableEq β] →
    [Fintype β] → (α → β) → ℕ → Prop
  | stop {β : Type u} [DecidableEq β] [Fintype β]
      (f : α → β) (single : Fintype.card β = 1) :
      SinkRun F f 0
  | step {β : Type u} [DecidableEq β] [Fintype β]
      (f : α → β) (p : α × α) (sink : Sink F f p)
      {k : ℕ} (tail : SinkRun F (collapse (projected F f p) ∘ f) k) :
      SinkRun F f (k + 1)

end SoftCluster
