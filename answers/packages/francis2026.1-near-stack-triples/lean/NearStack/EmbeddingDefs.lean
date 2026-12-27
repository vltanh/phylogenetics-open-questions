module

public import NearStack.Defs

set_option autoImplicit false

@[expose] public section

namespace NearStack
open Relation

/-- A subdivision of the rooted triple ((a,b),c) in a subgraph of indegree at most one.
At the upper fork the branches start at i and j. At the lower fork they start at k and l. -/
def Network.Embeds (N : Network) (a b c : ℤ) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a ∈ N.leaves ∧ b ∈ N.leaves ∧ c ∈ N.leaves ∧
    ∃ A ⊆ N.arcs, (∀ u v w, rel A u w → rel A v w → u = v) ∧
    ∃ p i j q k l, rel A p i ∧ rel A p j ∧ i ≠ j ∧
      ReflTransGen (rel A) i q ∧ ReflTransGen (rel A) j c ∧
      rel A q k ∧ rel A q l ∧ k ≠ l ∧
      ReflTransGen (rel A) k a ∧ ReflTransGen (rel A) l b

def SameEmbeddings (N M : Network) : Prop :=
  ∀ a b c, N.Embeds a b c ↔ M.Embeds a b c

end NearStack
