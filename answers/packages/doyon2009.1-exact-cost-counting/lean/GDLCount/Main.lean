module

public import GDLCount.Cost

@[expose] public section

namespace GDLCount.SpeciesTree

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

private theorem card_filter_sum {A : Type*} (u : Finset A) (p : A → Prop)
    [DecidablePred p] :
    (u.filter p).card = ∑ a ∈ u, if p a then (1 : ℕ) else 0 := by
  simpa using (Finset.natCast_card_filter (R := ℕ) p u)

/-- The concrete cell-model DP counts exactly the globally valid reconciliations
at each total duplication/loss cost. -/
theorem histogram_coeff (s : SpeciesTree) (D L : ℕ)
    (t : Tree) (c : s.State) (k : ℕ) :
    (s.histogram D L t c).coeff k = s.numberAtCost D L t c k := by
  classical
  unfold histogram
  rw [Tree.dp_eq_specification s.allowed
    (fun c d : s.State => compatible c.val d.val)
    (fun {a b c} h1 h2 => compatible_trans h1 h2)]
  unfold Tree.specification numberAtCost
  rw [Polynomial.finsetSum_coeff]
  rw [card_filter_sum]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : Tree.Global s.allowed (fun c d => compatible c.val d.val) t a ∧
      Tree.root t a = c
  · simp only [h, ite_true, Tree.weight_X_eq, Polynomial.coeff_X_pow]
    by_cases hk : Tree.cost (vertexCost D) (s.edgeCost L) t a = k
    · simp [h.1, h.2, hk]
    · simp [h.1, h.2, hk, Ne.symm hk]
  · have hh : ¬ (Tree.Global s.allowed (fun c d => compatible c.val d.val) t a ∧
      Tree.root t a = c ∧ Tree.cost (vertexCost D) (s.edgeCost L) t a = k) := by
      intro ha
      exact h ⟨ha.1, ha.2.1⟩
    simp [h,hh]

/-- Summing coefficients through a budget counts exactly all reconciliations
whose actual duplication/loss cost is within that budget. -/
theorem histogram_budget (s : SpeciesTree) (D L : ℕ)
    (t : Tree) (c : s.State) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (s.histogram D L t c).coeff k) =
      (Finset.univ.filter fun a : Tree.Assignment s.State t =>
        Tree.Global s.allowed (fun c d => compatible c.val d.val) t a ∧
        Tree.root t a = c ∧ Tree.cost (vertexCost D) (s.edgeCost L) t a ≤ K).card := by
  classical
  simp_rw [histogram_coeff]
  unfold numberAtCost
  simp_rw [card_filter_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hg : Tree.Global s.allowed (fun c d => compatible c.val d.val) t a
  <;> by_cases hr : Tree.root t a = c
  <;> simp [hg, hr, Finset.sum_ite_eq', Nat.lt_succ_iff]

/-- No coefficient beyond the polynomial input-size bound can be nonzero. -/
theorem histogram_coeff_eq_zero (s : SpeciesTree) (D L : ℕ)
    (t : Tree) (c : s.State) (k : ℕ)
    (hk : t.internal * (D + 2 * (L * s.vertices.card)) < k) :
    (s.histogram D L t c).coeff k = 0 := by
  classical
  rw [histogram_coeff]
  unfold numberAtCost
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have h := (Finset.mem_filter.mp ha).2
  have hb := reconciliation_cost_bound s D L t a h.1
  omega

end GDLCount.SpeciesTree
