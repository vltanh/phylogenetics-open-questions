import DegreeFour.Gadgets

open scoped BigOperators

namespace DegreeFour

/-- Exact score of the concrete n+|E| binary-site alignment, with all three
    local resolutions retained. -/
theorem total_score_identity {n : ℕ} (r : Assignment n) (E : Edges n)
    (hE : Ordered E) :
    (totalScore r E : ℤ) = baseline n E.card - (selected r).card +
      (penaltyEdges r E).card := by
  classical
  have hv : (∑ i : Fin n, (vertexScore r i : ℤ)) =
      2 * (n : ℤ) * n - (selected r).card := by
    calc
      (∑ i : Fin n, (vertexScore r i : ℤ)) =
          ∑ i : Fin n, (2 * (n : ℤ) - (if r i = .B then 1 else 0)) := by
            apply Finset.sum_congr rfl
            intro i _
            exact vertex_identity r i
      _ = 2 * (n : ℤ) * n - (selected r).card := by
            simp [Finset.sum_sub_distrib, selected, Finset.sum_ite, mul_comm]
  have he : (∑ e ∈ E, (edgeScore r e : ℤ)) =
      (2 * (n : ℤ) - 2) * E.card + (penaltyEdges r E).card := by
    calc
      (∑ e ∈ E, (edgeScore r e : ℤ)) =
          ∑ e ∈ E, (2 * (n : ℤ) - 2 +
            (if r e.1 ≠ .A ∧ r e.2 ≠ .A then 1 else 0)) := by
              apply Finset.sum_congr rfl
              intro e he
              exact edge_identity r e (hE e he)
      _ = (2 * (n : ℤ) - 2) * E.card + (penaltyEdges r E).card := by
            simp [Finset.sum_add_distrib, penaltyEdges, Finset.sum_ite, mul_comm]
  have hc : (totalScore r E : ℤ) =
      (∑ i : Fin n, (vertexScore r i : ℤ)) + ∑ e ∈ E, (edgeScore r e : ℤ) := by
    simp [totalScore]
  rw [hc, hv, he]
  unfold baseline
  ring

/-- A direct independent-set certificate, obtained by deleting induced-edge tails. -/
theorem cleanup_independent {n : ℕ} (E : Edges n) (S : Finset (Fin n)) :
    Independent E (cleanup E S) := by
  intro e he hboth
  have hx := Finset.mem_sdiff.mp hboth.1
  have hy := Finset.mem_sdiff.mp hboth.2
  have hei : e ∈ induced E S := Finset.mem_filter.mpr ⟨he, hx.1, hy.1⟩
  exact hx.2 (Finset.mem_image.mpr ⟨e, hei, rfl⟩)

/-- At most one taxon index is removed for each induced edge. -/
theorem cleanup_budget {n : ℕ} (E : Edges n) (S : Finset (Fin n)) :
    S.card ≤ (cleanup E S).card + (induced E S).card := by
  classical
  let D := (induced E S).image Prod.fst
  have hs : S ⊆ cleanup E S ∪ D := by
    intro x hx
    by_cases hd : x ∈ D
    · exact Finset.mem_union_right _ hd
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hd⟩)
  calc
    S.card ≤ (cleanup E S ∪ D).card := Finset.card_le_card hs
    _ ≤ (cleanup E S).card + D.card := Finset.card_union_le _ _
    _ ≤ (cleanup E S).card + (induced E S).card :=
      Nat.add_le_add_left (Finset.card_image_le) _

lemma selected_edges_le_penalty {n : ℕ} (r : Assignment n) (E : Edges n) :
    (induced E (selected r)).card ≤ (penaltyEdges r E).card := by
  apply Finset.card_le_card
  intro e he
  rcases Finset.mem_filter.mp he with ⟨he, hx, hy⟩
  have hx' : r e.1 = .B := (Finset.mem_filter.mp hx).2
  have hy' : r e.2 = .B := (Finset.mem_filter.mp hy).2
  apply Finset.mem_filter.mpr
  exact ⟨he, by simp [hx', hy']⟩

/-- Every encoded refinement yields a certified independent set with the
    corresponding score deficit. This includes assignments using C. -/
theorem extract_certificate {n : ℕ} (r : Assignment n) (E : Edges n)
    (hE : Ordered E) :
    Independent E (cleanup E (selected r)) ∧
      baseline n E.card ≤ (totalScore r E : ℤ) + (cleanup E (selected r)).card := by
  constructor
  · exact cleanup_independent E (selected r)
  · have hscore := total_score_identity r E hE
    have hbudget := cleanup_budget E (selected r)
    have hpen := selected_edges_le_penalty r E
    omega

lemma selected_fromSet {n : ℕ} (S : Finset (Fin n)) :
    selected (fromSet S) = S := by
  ext i
  simp [selected, fromSet]

lemma penalty_fromSet {n : ℕ} (E : Edges n) (S : Finset (Fin n))
    (hS : Independent E S) : penaltyEdges (fromSet S) E = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro e he
  rcases Finset.mem_filter.mp he with ⟨he, hx, hy⟩
  have hx' : e.1 ∈ S := by simpa [fromSet] using hx
  have hy' : e.2 ∈ S := by simpa [fromSet] using hy
  exact hS e he ⟨hx', hy'⟩

/-- Every independent set gives a concrete A/B refinement of exactly this score. -/
theorem realize_certificate {n : ℕ} (E : Edges n) (S : Finset (Fin n))
    (hE : Ordered E) (hS : Independent E S) :
    (totalScore (fromSet S) E : ℤ) = baseline n E.card - S.card := by
  rw [total_score_identity (fromSet S) E hE,
    selected_fromSet S, penalty_fromSet E S hS]
  simp

/-- The score-budget problem for the concrete binary alignment is exactly
    the independent-set size problem. The classical NP-completeness of
    independent set is cited background, not a Lean axiom. -/
theorem budget_equivalence {n : ℕ} (E : Edges n) (hE : Ordered E) (k : ℕ) :
    (∃ r : Assignment n, (totalScore r E : ℤ) ≤ baseline n E.card - k) ↔
      ∃ S : Finset (Fin n), Independent E S ∧ k ≤ S.card := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨cleanup E (selected r), ?_, ?_⟩
    · exact (extract_certificate r E hE).1
    · have hc := (extract_certificate r E hE).2
      omega
  · rintro ⟨S, hS, hk⟩
    refine ⟨fromSet S, ?_⟩
    rw [realize_certificate E S hE hS]
    omega

/-- Equality at any independent set which dominates all other independent sets. -/
theorem exact_optimum {n : ℕ} (E : Edges n) (hE : Ordered E)
    (S : Finset (Fin n)) (hS : Independent E S)
    (hmax : ∀ I : Finset (Fin n), Independent E I → I.card ≤ S.card) :
    (totalScore (fromSet S) E : ℤ) = baseline n E.card - S.card ∧
      ∀ r : Assignment n, totalScore (fromSet S) E ≤ totalScore r E := by
  constructor
  · exact realize_certificate E S hE hS
  · intro r
    have hc := extract_certificate r E hE
    have hm := hmax (cleanup E (selected r)) hc.1
    have he := realize_certificate E S hE hS
    omega

end DegreeFour
