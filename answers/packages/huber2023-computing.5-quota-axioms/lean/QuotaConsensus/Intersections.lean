module

public import QuotaConsensus.Voting

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]


def meet (P Q : Profile α ι) : Profile α ι := fun i => P i ∩ Q i

def Commuting (R : Rule α ι) : Prop :=
  ∀ P Q, Ballots P → Ballots Q → R (meet P Q) = R P ∩ R Q

def veto (S T : Finset ι) : Families ι := fun b A => (if b then T else S) ⊆ A

def Faithful (R : Rule α ι) : Prop := ∀ F, Compatible F → R (fun _ => F) = F

end QuotaConsensus
