module

public import TreeThresholds.Clusters

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X V : Type*} {G : Diagram X V} {p : Label X} {u : V}

lemma below_minimal (h : G.Common p u) : ∃ v, G.Reach u v ∧ G.Minimal p v := by
  classical
  have ex : ∃ n, ∃ v, G.Reach u v ∧ G.Common p v ∧ G.rank v = n :=
    ⟨_,u,.refl,h,rfl⟩
  obtain ⟨v,t,k,e⟩ := Nat.find_spec ex
  refine ⟨v,t,k,?_⟩
  intro w hw f
  rcases f.cases_head with g|⟨x,g,l⟩
  · exact g
  have low := Nat.find_min' ex (show ∃ y, G.Reach u y ∧ G.Common p y ∧ G.rank y = G.rank w
    from ⟨w,t.trans f,hw,rfl⟩)
  exact ((G.lower g).not_ge (e.le.trans (low.trans (reach_rank l)))).elim

/-- `thm:class` A unique minimal common ancestor is the least common ancestor. -/
theorem unique_iff_least (G : Diagram X V) (p : Label X) (v : V) :
    (G.Minimal p v ∧ ∀ w, G.Minimal p w → w = v) ↔ G.Least p v := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h.1,?_⟩
    intro u hu
    obtain ⟨w,t,m⟩ := below_minimal hu
    exact k w m ▸ t
  intro h
  exact ⟨⟨h.1,fun _ hw e => reach_antisym e (h.2 _ hw)⟩,fun _ k => k.2 _ h.1 (h.2 _ k.1)⟩

end TreeThresholdsDraft.Proof
