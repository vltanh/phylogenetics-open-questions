module

public import TripartitionFibres.Model
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

variable {n : ℕ}
attribute [local instance] Network.verticesFinite
namespace Network

def Counts (G : Network n) (u v : G.Vertex) (s : Finset G.Vertex) : Prop :=
  (∀ x ∈ s, 2 ≤ G.inDegree x ∧ G.reaches u x ∧ G.reaches x v) ∧
    ∀ x ∈ s, ∀ y ∈ s, G.reaches x y ∨ G.reaches y x

def weight (G : Network n) (u v : G.Vertex) : ℕ :=
  (univ.filter (G.Counts u v)).sup Finset.card

def onPath (G : Network n) (p : List G.Vertex) : Finset G.Vertex :=
  p.toFinset.filter (fun x => 2 ≤ G.inDegree x)

abbrev Detail (n : ℕ) := Profile n × (Fin n → ℕ)

/-- With flag false, weights are kept on the non-strict part B.
With flag true, both parts A and B retain their weights. -/
def detail (G : Network n) (flag : Bool) (v : G.Vertex) : Detail n :=
  (G.profile v,fun i => if flag ∨ i ∉ (G.profile v).2 then G.weight v (G.leaf i) else 0)

def detailSet (G : Network n) (flag : Bool) : Set (Detail n) :=
  {a | ∃ v, G.detail flag v = a ∧ 0 < G.inDegree v}

def detailMultiplicity (G : Network n) (flag : Bool) (a : Detail n) : ℕ :=
  ∑ v, if G.detail flag v = a then G.inDegree v else 0

end Network

end TripartitionFibresChallenge
