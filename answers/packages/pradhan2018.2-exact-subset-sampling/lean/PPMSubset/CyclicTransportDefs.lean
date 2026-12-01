import PPMSubset.Defs
import PPMSubset.CyclicDefs

open scoped BigOperators

namespace PPMSubset.Cyclic
noncomputable section

local instance (P : Prop) : Decidable P := Classical.propDecidable P

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {a : Option α → Finset α → Prop} {S : Finset α}

def inclusion (S : Finset α) : {x // x ∈ S} ↪ α :=
  ⟨Subtype.val, Subtype.val_injective⟩

def liftedLocal (a : Option α → Finset α → Prop) (S : Finset α)
    (j : β ↪ Option α) (v : β) (C : Finset {x // x ∈ S}) : Prop :=
  a (j v) (C.map (inclusion S))

structure EncodedValid (a : Option α → Finset α → Prop) (S : Finset α)
    (j : β ↪ Option α) (p : α → Option α) : Prop where
  normalized : Normalized S p
  allowed : ∀ x ∈ S, ∃ v, j v = p x
  admissible : ∀ v, a (j v) (Children S p (j v))

def expand (S : Finset α) (j : β ↪ Option α) (q : {x // x ∈ S} → β)
    (x : α) : Option α :=
  if hx : x ∈ S then j (q ⟨x, hx⟩) else none

def compress {j : β ↪ Option α} {p : α → Option α}
    (h : EncodedValid a S j p) (x : {x // x ∈ S}) : β :=
  Classical.choose (h.allowed x.val x.property)


def bEmbedding (S : Finset α) : Option {x // x ∈ S} ↪ Option α where
  toFun := Option.map Subtype.val
  inj' := by
    intro x y h
    cases x with
    | none => cases y <;> simpa using h
    | some x =>
      cases y with
      | none => simpa using h
      | some y =>
          have hv : x.val = y.val := Option.some.inj h
          exact congrArg some (Subtype.ext hv)

def aEmbedding (S : Finset α) : {x // x ∈ S} ↪ Option α where
  toFun := fun x => some x.val
  inj' := by
    intro x y h
    exact Subtype.ext (Option.some.inj h)

end
end PPMSubset.Cyclic
