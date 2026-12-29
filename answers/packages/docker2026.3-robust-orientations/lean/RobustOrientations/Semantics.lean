module

public import RobustOrientations.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat

@[expose] public section

namespace RobustOrientations

variable {V E : Type}

theorem ranked_acyclic (G : Graph V E) (d : E → Bool) (h : Ranked G d) : Acyclic G d := by
  rcases h with ⟨r, hr⟩
  have hpath : ∀ u v, Relation.TransGen (Arc G d) u v → r u < r v := by
    intro u v h
    induction h with
    | single h =>
      rcases h with ⟨e, rfl, rfl⟩
      exact hr e
    | tail _ h ih =>
      rcases h with ⟨e, rfl, rfl⟩
      exact lt_trans ih (hr e)
  intro v hv
  exact (lt_irrefl (r v)) (hpath v v hv)

/-- Counting strict ancestors gives a topological numbering on finite graphs. -/
theorem acyclic_ranked [Fintype V] (G : Graph V E) (d : E → Bool) (h : Acyclic G d) :
    Ranked G d := by
  classical
  let ancestors (v : V) : Finset V := Finset.univ.filter (fun u => Relation.TransGen (Arc G d) u v)
  refine ⟨fun v => (ancestors v).card, ?_⟩
  intro e
  have hedge : Arc G d (G.tail d e) (G.head d e) := ⟨e, rfl, rfl⟩
  have hsub : ancestors (G.tail d e) ⊆ ancestors (G.head d e) := by
    intro v hv
    have hp : Relation.TransGen (Arc G d) v (G.tail d e) := by simpa [ancestors] using hv
    simpa [ancestors] using hp.tail hedge
  have hmem : G.tail d e ∈ ancestors (G.head d e) := by
    simpa [ancestors] using Relation.TransGen.single hedge
  have hnmem : G.tail d e ∉ ancestors (G.tail d e) := by
    simpa [ancestors] using h (G.tail d e)
  have hstrict : ancestors (G.tail d e) ⊂ ancestors (G.head d e) := by
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hnmem (he.symm ▸ hmem)⟩
  exact Rat.natCast_lt_natCast.mpr (Finset.card_lt_card hstrict)

theorem ranked_iff_acyclic [Fintype V] (G : Graph V E) (d : E → Bool) :
    Ranked G d ↔ Acyclic G d :=
  ⟨ranked_acyclic G d, acyclic_ranked G d⟩

end RobustOrientations
