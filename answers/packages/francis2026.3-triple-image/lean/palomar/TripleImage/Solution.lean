module

public import TripleImage

open TripleImage

namespace TripleImageChallenge

public section

theorem candidate_from_one_seed {X : Type} (R : TripleTable X) (Y W : Set X)
    (a b c : X) (hc : c ∈ W) (hW : candidateFirstTwo R Y W a b) :
    W = seedCandidate R Y a b c := by
  classical
  rcases hW with ⟨within, present, absent⟩
  ext x
  change x ∈ W ↔ x = c ∨ (x ∈ Y ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬ R b c x)
  constructor
  · intro hx
    by_cases heq : x = c
    · exact Or.inl heq
    · obtain ⟨hy, ha, hb⟩ := within x hx
      exact Or.inr ⟨hy, ha, hb, heq, absent c hc x hx (Ne.symm heq)⟩
  · rintro (rfl | ⟨hy, _, hb, _, hmissing⟩)
    · exact hc
    · by_contra hout
      exact hmissing (present c hc x hy hout hb).1

theorem replay_rows_complete {X : Type}
    (old new expected : Set (X × X × X)) (b : X)
    (hold : ∀ row, ¬ tableEntryContains row b → (row ∈ old ↔ row ∈ expected))
    (hpreserve : ∀ row, ¬ tableEntryContains row b → (row ∈ new ↔ row ∈ old))
    (hadded : ∀ row, tableEntryContains row b → (row ∈ new ↔ row ∈ expected)) :
    new = expected := by
  classical
  ext row
  by_cases hcontains : tableEntryContains row b
  · exact hadded row hcontains
  · exact (hpreserve row hcontains).trans (hold row hcontains)

theorem forgetting_frontier_vertex {X : Type} (order : X → ℕ)
    (discarded active next : Set X) (removed : X)
    (h : earlierThanActive order discarded active) (hm : removed ∈ active)
    (hmin : ∀ v ∈ active, v ≠ removed → order removed < order v)
    (hnext : ∀ v ∈ next, order removed < order v) :
    earlierThanActive order (insert removed discarded)
      ((active \ {removed}) ∪ next) := by
  intro x hx y hy
  have later : order removed < order y := by
    rcases hy with hremain | hadd
    · exact hmin y hremain.1 (by simpa using hremain.2)
    · exact hnext y hadd
  rcases Set.mem_insert_iff.mp hx with rfl | hdiscarded
  · exact later
  · exact (h x hdiscarded removed hm).trans later

theorem forced_visibility_arc {X : Type} (arcs : Set (X × X))
    (visibility : X → Set X) (W : Set X) (p v : X)
    (hsingle : ∀ w, visibility w = W ↔ w = v)
    (hincoming : ∀ u, (u,v) ∈ arcs ↔ u = p) :
    ∃! edge : X × X, edge ∈ arcs ∧ visibility edge.2 = W := by
  refine ⟨(p, v), ⟨(hincoming p).2 rfl, (hsingle v).2 rfl⟩, ?_⟩
  rintro ⟨u, w⟩ ⟨harc, hvisible⟩
  change visibility w = W at hvisible
  have hvertex := (hsingle w).1 hvisible
  subst w
  have hparent := (hincoming u).1 harc
  subst u
  rfl

end

end TripleImageChallenge
