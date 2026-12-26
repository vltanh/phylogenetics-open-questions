import SuccinctGDL.Moves

set_option autoImplicit false

namespace SuccinctGDL

theorem firstEligible_some_iff {n : ℕ} (keys : Fin n → Option ℤ)
    (cursor : ℕ) (remaining : ℤ) (v : Fin n) :
    firstEligible keys cursor remaining = some v ↔
      v ∈ querySet keys cursor remaining ∧
        ∀ x ∈ querySet keys cursor remaining, v ≤ x := by
  classical
  let s := querySet keys cursor remaining
  by_cases hs : s.Nonempty
  · simp only [firstEligible, show (querySet keys cursor remaining).Nonempty from hs,
      dif_pos, Option.some.injEq]
    constructor
    · intro heq
      rw [← heq]
      exact ⟨s.min'_mem hs, fun x hx => s.min'_le x hx⟩
    · rintro ⟨hv, hleast⟩
      exact le_antisymm (s.min'_le v hv) (hleast _ (s.min'_mem hs))
  · have hnone : ¬(querySet keys cursor remaining).Nonempty := hs
    have hempty : querySet keys cursor remaining = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnone
    simp [firstEligible, hnone, hempty]

theorem firstEligible_none_iff {n : ℕ} (keys : Fin n → Option ℤ)
    (cursor : ℕ) (remaining : ℤ) :
    firstEligible keys cursor remaining = none ↔
      querySet keys cursor remaining = ∅ := by
  classical
  by_cases hs : (querySet keys cursor remaining).Nonempty
  · simp [firstEligible, hs, Finset.nonempty_iff_ne_empty.mp hs]
  · simp [firstEligible, hs, Finset.not_nonempty_iff_eq_empty.mp hs]

/-- The maintained index returns exactly the first allowed canonical child. -/
theorem first_child_spec {n : ℕ} (G : Gene n) (w : Fin n → ℕ)
    (f : Fin n → Path) (cursor : ℕ) (bound : ℤ) (v : Fin n) :
    firstEligible (G.key w f) cursor (bound - G.cost w f) = some v ↔
      (cursor ≤ v.val ∧ G.CanRaise f v ∧ G.cost w (Gene.raised f v) ≤ bound) ∧
      ∀ x, (cursor ≤ x.val ∧ G.CanRaise f x ∧
        G.cost w (Gene.raised f x) ≤ bound) → v ≤ x := by
  classical
  have hset : querySet (G.key w f) cursor (bound - G.cost w f) =
      G.eligible w f cursor bound := rfl
  rw [firstEligible_some_iff, hset]
  simp only [G.eligible_iff]

/-- Potential decreases on every legal forward edge, including zero-cost edges. -/
theorem potential_drop {n : ℕ} (f : Fin n → Path) (u : Fin n) (hu : f u ≠ []) :
    Gene.potential (Gene.raised f u) + 1 = Gene.potential f := by
  classical
  rcases path_cases (f u) with h | ⟨p, b, h⟩
  · exact (hu h).elim
  · have hlen : (up (f u)).length + 1 = (f u).length := by simp [h]
    have hsum : (∑ v ∈ (Finset.univ : Finset (Fin n)).erase u,
        (Gene.raised f u v).length) =
        ∑ v ∈ (Finset.univ : Finset (Fin n)).erase u, (f v).length := by
      apply Finset.sum_congr rfl
      intro v hv
      have hne := (Finset.mem_erase.mp hv).1
      simp [Gene.raised, hne]
    have ha := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
      (fun v => (Gene.raised f u v).length) (Finset.mem_univ u)
    have hb := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
      (fun v => (f v).length) (Finset.mem_univ u)
    rw [hsum] at ha
    rw [show Gene.raised f u u = up (f u) by simp [Gene.raised]] at ha
    unfold Gene.potential
    omega

namespace VisitForest

theorem query_balance (t : VisitForest) : t.queries + t.roots = 2 * t.nodes := by
  induction t with
  | nil => simp [queries, roots, nodes]
  | cons k children tail hc ht =>
    simp only [queries, roots, nodes]
    omega

theorem repairs_le (t : VisitForest) (h : t.Bounded) : t.repairs ≤ 5 * t.nodes := by
  revert h
  induction t with
  | nil => intro _; simp [repairs, nodes]
  | cons k children tail hc ht =>
    intro h
    obtain ⟨hk, hchildren, htail⟩ := h
    have hc' := hc hchildren
    have ht' := ht htail
    simp only [repairs, nodes]
    omega

/-- Exact query count and uniform repair bound for a complete single-root DFS.
The two directions of each edge use the same repair set. -/
theorem traversal_counters (children : VisitForest) (h : children.Bounded) :
    let t := cons 0 children nil
    t.queries = 2 * t.nodes - 1 ∧ 2 * t.repairs ≤ 10 * (t.nodes - 1) := by
  dsimp only
  have hq := query_balance (cons 0 children nil)
  have hr := repairs_le children h
  simp only [roots, queries, nodes, repairs] at hq ⊢
  omega

end VisitForest
end SuccinctGDL
