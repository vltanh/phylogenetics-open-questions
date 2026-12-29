module

public import SoftCluster.Defs

@[expose] public section

namespace SoftCluster

noncomputable section
variable {α β : Type*}

def relabel [DecidableEq β] (f : α → β) (F : Finset (Finset α)) : Finset (Finset β) :=
  F.image (Finset.image f)

def inverse [DecidableEq β] [Fintype α] (f : α → β) (B : Finset β) : Finset α :=
  Finset.univ.filter (fun x => f x ∈ B)

def Partition [DecidableEq β] [Fintype α] (F : Finset (Finset α)) (f : α → β) : Prop :=
  Function.Surjective f ∧ ∀ b, Stable F (inverse f {b})

def Live (f : α → β) (p : α × α) : Prop := f p.1 ≠ f p.2

def TopSide (H : Finset (Finset α)) (a b : α) (C : Finset α) : Prop :=
  C ∈ H ∧ a ∈ C ∧ b ∉ C ∧ ∀ D ∈ H, a ∈ D → b ∉ D → D ⊆ C

variable [DecidableEq α]

def seed (p : α × α) : Finset α := {p.1, p.2}

/-- One pair implication, allowing a pair to forget an endpoint. -/
def Arc (F : Finset (Finset α)) (p r : α × α) : Prop :=
  seed r ⊆ seed p ∨ ∃ C ∈ F, ¬ Disjoint (seed p) C ∧ ¬ seed p ⊆ C ∧
    seed r ⊆ seed p ∪ C

def Reach (F : Finset (Finset α)) : (α × α) → (α × α) → Prop :=
  Relation.ReflTransGen (Arc F)

def Sink (F : Finset (Finset α)) (f : α → β) (p : α × α) : Prop :=
  Live f p ∧ ∀ r, Reach F p r → Live f r → Reach F r p

def projected [DecidableEq β] [Fintype α]
    (F : Finset (Finset α)) (f : α → β) (p : α × α) : Finset β :=
  (close F (seed p)).image f

end

end SoftCluster
