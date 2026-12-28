module
public import DecodingAttribution.Chain

@[expose] public noncomputable section
namespace DecodingAttribution

theorem conflict_bound {m : ℕ} {ι : Type} [DecidableEq ι]
    (lengths : Counts m) (E : Alignment m) (h : Valid lengths E)
    (a b : Fin m) (S : Finset ι) (x y rank : ι → ℕ) (K : ℕ)
    (bounded : ∀ t ∈ S, rank t < K)
    (separate : ∀ t ∈ S, ∀ u ∈ S, rank t = rank u →
      ((x t < x u ∧ y t < y u) ∨ (x t = x u ∧ y t = y u) ∨
        (x u < x t ∧ y u < y t)) → t = u) :
    S.card - K ≤
      (S.filter fun t => ((a, x t), (b, y t)) ∉ pairs E).card := by
  let P := fun t => ((a, x t), (b, y t)) ∈ pairs E
  have cap : (S.filter P).card ≤ (Finset.range K).card := by
    apply Finset.card_le_card_of_injOn rank
    · intro t ht
      exact Finset.mem_range.mpr (bounded t (Finset.mem_filter.mp ht).1)
    intro t ht u hu he
    obtain ⟨ht, pt⟩ := Finset.mem_filter.mp ht
    obtain ⟨hu, pu⟩ := Finset.mem_filter.mp hu
    exact separate t ht u hu he (pair_order lengths E h a b _ _ _ _ pt pu)
  rw [Finset.card_range] at cap
  have mass := Finset.card_filter_add_card_filter_not (s := S) P
  change S.card - K ≤ (S.filter fun t => ¬ P t).card
  omega

end DecodingAttribution
