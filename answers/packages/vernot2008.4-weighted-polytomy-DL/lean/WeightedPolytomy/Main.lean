module

public import WeightedPolytomy.Defs

@[expose] public section

namespace WeightedPolytomy

variable {S : Type} [DecidableEq S]

private theorem intersection_nonempty {one two side : Finset S} (h : one.Nonempty)
    (hside : one ⊆ side) : ((one ∪ two) ∩ side).Nonempty := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, hside hx⟩⟩

theorem separation_spans (g : GeneVertex S) {left right : Finset S}
    (h : separates g left right) : crosses g left right := by
  have first {a b : Finset S} (hl : g.first ⊆ a) (hr : g.second ⊆ b) :
      crosses g a b := by
    refine ⟨Finset.union_subset (hl.trans Finset.subset_union_left)
      (hr.trans Finset.subset_union_right), intersection_nonempty g.first_nonempty hl, ?_⟩
    simpa [support, Finset.union_comm] using (intersection_nonempty (two := g.first) g.second_nonempty hr)
  rcases h with h | h
  · exact first h.1 h.2
  · have e := first h.1 h.2
    exact ⟨by simpa [Finset.union_comm] using e.1, e.2.2, e.2.1⟩

theorem split_speciation_flags (g : GeneVertex S) {left right : Finset S}
    (disjoint : Disjoint left right) (h : separates g left right) :
    edgeHits g left + edgeHits g right = 2 := by
  classical
  have one {a b : Finset S} (dj : Disjoint a b) (hl : g.first ⊆ a) (hr : g.second ⊆ b) :
      edgeHits g a = 1 ∧ edgeHits g b = 1 := by
    have wrong_first : ¬ g.first ⊆ b := by
      obtain ⟨x, hx⟩ := g.first_nonempty
      exact fun t => (Finset.disjoint_left.mp dj (hl hx)) (t hx)
    have wrong_second : ¬ g.second ⊆ a := by
      obtain ⟨x, hx⟩ := g.second_nonempty
      exact fun t => (Finset.disjoint_left.mp dj (t hx)) (hr hx)
    simp [edgeHits, support, Finset.union_subset_iff, hl, hr, wrong_first, wrong_second]
  rcases h with h | h
  · obtain ⟨ha, hb⟩ := one disjoint h.1 h.2
    rw [ha, hb]
  · obtain ⟨hb, ha⟩ := one disjoint.symm h.1 h.2
    rw [ha, hb]

theorem loss_offset_nonnegative (genes : List (GeneVertex S)) {left right : Finset S}
    (disjoint : Disjoint left right) :
    2 * nSpec genes left right ≤ nHits genes left + nHits genes right := by
  classical
  induction genes with
  | nil => simp [nSpec, nHits]
  | cons g rest ih =>
    by_cases h : separates g left right
    · have cost := split_speciation_flags g disjoint h
      simp only [nSpec, List.filter_cons, decide_eq_true_eq, ite_eq_left h, List.length_cons,
        nHits, List.map_cons, List.sum_cons] at ih ⊢
      omega
    · have cond : decide (separates g left right) = false := decide_eq_false h
      simp only [nSpec, List.filter_cons, cond, Bool.false_eq_true, ite_false,
        nHits, List.map_cons, List.sum_cons] at ih ⊢
      omega

theorem loss_conservation (genes : List (GeneVertex S)) {left right : Finset S}
    (disjoint : Disjoint left right) :
    nLoss genes left right + 2 * nSpec genes left right =
      nHits genes left + nHits genes right := by
  unfold nLoss
  exact Nat.sub_add_cancel (loss_offset_nonnegative genes disjoint)

theorem add_costs (d₁ l₁ d₂ l₂ : ℕ) :
    costMonomial d₁ l₁ * costMonomial d₂ l₂ =
      costMonomial (d₁ + d₂) (l₁ + l₂) := by
  simp [costMonomial, Polynomial.monomial_mul_monomial]

theorem four_lineage_probabilities :
    kingman 4 2 * kingman 2 1 * kingman 2 1 = 1 / 9 ∧
    kingman 4 1 * kingman 3 1 * kingman 2 1 = 1 / 18 := by
  norm_num [kingman, Nat.choose]

/-- Evaluation at unit variables removes both score shifts and returns total
mixture mass. -/
theorem local_measure_mass (terms : List (ℚ × ℕ × ℕ)) :
    Polynomial.eval 1 (Polynomial.eval 1 (localMeasure terms)) =
      (terms.map fun entry => entry.1).sum := by
  induction terms with
  | nil => simp [localMeasure]
  | cons item rest ih =>
    obtain ⟨p, d, l⟩ := item
    simp only [localMeasure, List.map_cons, List.sum_cons] at ih ⊢
    rw [Polynomial.eval_add, Polynomial.eval_add, ih]
    simp [costMonomial]

end WeightedPolytomy
