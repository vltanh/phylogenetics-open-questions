module
public import DenseEnumeration.Defs
import all DenseEnumeration.Defs
public section

namespace DenseEnumeration
open Finset Relation Relation.ReflTransGen

/-- A size bound on ranked circuit access to all labelled network classes. -/
def polynomial_rank_access : Prop :=
    ∃ d : Nat, ∀ k : Nat, ∃ c : Nat, ∀ (n : Nat) (P Q : Profile),
      2 ≤ n → dense (Finset.range n) P → WellFormed (Finset.range n) Q →
      ∃ (m : Nat) (C : Circuit), representation k n P Q C m ∧
        C.size ≤ c*(n+P.card+Q.card+2)^(d*(k+1))

end DenseEnumeration
