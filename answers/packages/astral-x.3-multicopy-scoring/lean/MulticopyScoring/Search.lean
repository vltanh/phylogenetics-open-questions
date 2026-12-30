module

public import MulticopyScoring.SearchDefs
public import MulticopyScoring.Symmetry

@[expose] public section

noncomputable section
open Finset MulticopyScoringDraft

namespace MulticopyScoring

/-- `thm:dp` The split and alternative recurrence attains its optimum. -/
theorem optimal_search {A : Type*} (w : A → ℕ) (P : Search A) :
    IsOptimal (choices P) (score w) (optimum w P) := by
  induction P with
  | terminal => simp [IsOptimal, choices, optimum]
  | split a p q hp hq =>
      refine ⟨⟨_,hp.1,_,hq.1,rfl⟩,?_⟩
      intro t ht
      obtain ⟨x,hx,y,hy,rfl⟩ := ht
      rw [optimum, score, score]
      exact Nat.add_le_add (Nat.add_le_add_left (hp.2 x hx) _) (hq.2 y hy)
  | alt p q hp hq =>
      simp only [optimum]
      split
      · rename_i h
        refine ⟨Or.inl hp.1,?_⟩
        intro t ht
        rcases ht with hx | hy
        · exact hp.2 _ hx
        · exact (hq.2 _ hy).trans h
      · rename_i h
        refine ⟨Or.inr hq.1,?_⟩
        intro t ht
        rcases ht with hx | hy
        · exact (hp.2 _ hx).trans (Nat.le_of_not_ge h)
        · exact hq.2 _ hy

variable {S : Type*} [DecidableEq S]

/-- `thm:dp` Packed inference maximizes the explicit tagged score. -/
theorem packed_optimal (forest : List (Family S)) (hf : ∀ t ∈ forest, valid t)
    (P : Search (Paint S)) :
    IsOptimal (choices P) (score (exactWeight forest)) (optimum (packedWeight forest) P) := by
  apply transfer_optimality _ _ _ _ _ (optimal_search (packedWeight forest) P)
  intro t _
  rw [show packedWeight forest = exactWeight forest from funext (forest_exact forest hf)]

/-- `cor:native` Doubling every supplied weight doubles the full score. -/
theorem doubled_score (forest : List (Family S)) (hf : ∀ t ∈ forest, valid t)
    (tree : Decision (Paint S)) :
    score (twice forest) tree = score (exactWeight forest) tree * 2 := by
  induction tree with
  | terminal => rfl
  | split c x y hx hy =>
      rw [score, score, twice, forest_exact _ hf, hx, hy]
      ring

/-- `cor:native` The doubled objective and final halving preserve the optimizer and score. -/
theorem native_optimal (forest : List (Family S)) (hf : ∀ t ∈ forest, valid t)
    (P : Search (Paint S)) :
    let t := optimum (twice forest) P
    IsOptimal (choices P) (score (exactWeight forest)) t ∧
    score (twice forest) t / 2 = score (exactWeight forest) t := by
  have h := optimal_search (twice forest) P
  simp only [doubled_score forest hf] at h ⊢
  refine ⟨⟨h.1, ?_⟩, by omega⟩
  intro t ht
  have he := h.2 _ ht
  rw [doubled_score _ hf, doubled_score _ hf] at he
  omega

end MulticopyScoring
