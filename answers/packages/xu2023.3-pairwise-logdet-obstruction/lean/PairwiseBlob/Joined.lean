module

public import PairwiseBlob.Boundary
public import PairwiseBlob.JoinedDefs

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

variable {α V : Type} [DecidableEq V] {N : Model α V}

variable {u v w x y z : V} {P Q : Finset V}

theorem joined_arms (p : Walk N.toDAG u x P) (q : Walk N.toDAG u y Q) :
    Joined N (P ∪ Q) u := by
  intro z hz hn
  rcases mem_union.mp hz with hz | hz
  · obtain ⟨a, ha, e⟩ := p.previous hz hn
    exact ⟨_, mem_union_left _ ha, e⟩
  obtain ⟨a, ha, e⟩ := q.previous hz hn
  exact ⟨_, mem_union_right _ ha, e⟩

omit [DecidableEq V] in
theorem Mixed.meet {A B : Finset α}
    (hp : Mixed N A B P) (hq : Mixed N A B Q)
    (jp : Joined N P u) (jq : Joined N Q v)
    (hsep : Separated N A B) : ¬Disjoint P Q := hsep hp hq jp jq

end PairwiseBlob.Network
