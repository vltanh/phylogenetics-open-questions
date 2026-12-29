module

public import GeneratorEnumeration.Defs

@[expose] public noncomputable section

set_option autoImplicit false

namespace GeneratorEnumeration

open scoped Classical BigOperators

theorem degree_balance (G : Core) :
    (∑ v : Fin G.size, indeg G v) = ∑ v : Fin G.size, outdeg G v := by
  sorry

theorem exact_vertex_count {n : ℕ} {N : Net n}
    (hD : netDegrees N.core) (hN : Function.Injective N.leaf)
    (hL : Finset.univ.image N.leaf = leafVertices N.core) :
    N.core.size + 1 = 2*n + 2*rank N.core + (hybridSinks N.core).card := by
  sorry

theorem vertex_bound {n : ℕ} {N : Net n} (h : valid N) :
    N.core.size ≤ 2*n+3*rank N.core := by
  sorry

theorem moving_side_empty {ι α : Type*} [DecidableEq α] (σ : Equiv.Perm ι)
    (labels : ι → Finset α) (hdisjoint : ∀ i j, i ≠ j → Disjoint (labels i) (labels j))
    (hfix : ∀ i, labels (σ i) = labels i) (i : ι) (hmove : σ i ≠ i) :
    labels i = ∅ := by
  sorry

theorem leaf_labels_on_side_cycle (f : Poly) (j n r : ℕ) (hj : 1 < j) :
    cycleP f j n r = if n = 0 ∧ j ∣ r then f 0 (r/j) else 0 := by
  sorry

theorem fixed_count_average {G X : Type*} [Group G] [MulAction G X]
    [Fintype G] [∀ g : G, Fintype (MulAction.fixedBy X g)]
    [Fintype (MulAction.orbitRel.Quotient G X)] :
    ((∑ g : G, (Fintype.card (MulAction.fixedBy X g) : ℚ)) /
      (Fintype.card G : ℚ)) = Fintype.card (MulAction.orbitRel.Quotient G X) := by
  sorry

theorem two_sink_core_swap :
    preserves twoSinkCore twoSinkCore twoSinkSwap ∧
      twoSinkSwap 3 = 3 ∧ twoSinkSwap 4 = 4 ∧ twoSinkSwap 1 ≠ 1 := by
  sorry

theorem fixed_sink_count (g : TwoSinkAction) :
    Fintype.card (fixedSinkAssignments g) = if g.2 = 1 then 2 else 0 := by
  sorry

theorem two_sink_head_coefficient :
    (((∑ a : TwoSinkAction, (Fintype.card (fixedSinkAssignments a) : ℚ)) /
      (Fintype.card TwoSinkAction : ℚ)) / (2 : ℕ).factorial = 1/2) ∧
    ((Fintype.card (fixedSinkAssignments (1 : TwoSinkAction)) : ℚ) /
      (Fintype.card TwoSinkAction : ℚ) / (2 : ℕ).factorial = 1/4) := by
  sorry

theorem reduced_head_rank_bound (k : ℕ) (T : ReducedHeads) (hT : T.levelBound k) :
    T.totalRank ≤ k * (T.leaves - 1) := by
  sorry

theorem rank_three_cleared_numerator :
    (rankThreeSignatures.map clearedSignature).sum = numeratorPolynomial := by
  sorry

end GeneratorEnumeration
