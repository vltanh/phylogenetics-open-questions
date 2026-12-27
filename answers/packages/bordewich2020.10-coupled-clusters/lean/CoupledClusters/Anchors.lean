module
public import CoupledClusters.Counting

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace CoupledClusters

/-- The distinct families of proper clades of all switchings. -/
def switchedFamilies (N : Graph) (X : Finset ℕ) : Finset Row :=
  (N.arcs.powerset.filter (switching N)).image (fun A => clades N A X)

theorem switched_families_count {N : Graph} {X : Finset ℕ} (h : net N X) :
    (switchedFamilies N X).card ≤ 2 ^ rank N :=
  card_image_le.trans (switching_count h)

/-- Any displayed anchored row fills one switching when proper clades of all
    switchings obey the binary-tree cardinality cap. -/
theorem anchor_mem_switchings {P : Profile} {N : Graph}
    (display : ∀ t ∈ P.rows, Displays N P.taxa t)
    (cap : ∀ A, switching N A → (clades N A P.taxa).card ≤ P.taxa.card - 2) :
    anchors P ⊆ switchedFamilies N P.taxa := by
  intro t ht
  obtain ⟨hRow, hCard⟩ := mem_filter.mp ht
  obtain ⟨A, hSwitch, hDisplay⟩ := display t hRow
  have eq := eq_of_subset_of_card_le hDisplay (hCard ▸ cap A hSwitch)
  exact mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_powerset.mpr hSwitch.1, hSwitch⟩, eq.symm⟩

theorem anchor_cap_of {P : Profile} {k : ℕ} (h : Feasible P k)
    (cap : ∀ N, net N P.taxa → ∀ A, switching N A →
      (clades N A P.taxa).card ≤ P.taxa.card - 2) :
    (anchors P).card ≤ 2 ^ k := by
  obtain ⟨N, hNet, hBudget, display⟩ := h
  exact (card_le_card (anchor_mem_switchings display (cap N hNet))).trans
    ((switched_families_count hNet).trans (Nat.pow_le_pow_right (by decide) hBudget))

/-- With all but one switchings occupied by fully resolved inputs, the
    unresolved inputs still needing a witness share a single clade family. -/
theorem residual_common_switching_of {P : Profile} {k : ℕ} (h : Feasible P k)
    (near : 2 ^ k - 1 ≤ (anchors P).card)
    (cap : ∀ N, net N P.taxa → ∀ A, switching N A →
      (clades N A P.taxa).card ≤ P.taxa.card - 2) :
    ∃ (N : Graph) (T : Row), net N P.taxa ∧ rank N ≤ k ∧
      (∀ t ∈ P.rows, Displays N P.taxa t) ∧
      (∀ t ∈ P.rows, (∀ u ∈ anchors P, ¬ t ⊆ u) → t ⊆ T) ∧
      (T = ∅ ∨ T ∈ switchedFamilies N P.taxa) := by
  obtain ⟨N, hNet, hBudget, display⟩ := h
  let remaining := switchedFamilies N P.taxa \ anchors P
  have bound := (switched_families_count hNet).trans (Nat.pow_le_pow_right (by decide) hBudget)
  have separated := card_sdiff_add_card_eq_card (anchor_mem_switchings display (cap N hNet))
  change remaining.card + (anchors P).card = (switchedFamilies N P.taxa).card at separated
  have small : remaining.card ≤ 1 := by omega
  have find (t : Row) (ht : t ∈ P.rows) (unmatched : ∀ u ∈ anchors P, ¬ t ⊆ u) :
      ∃ row ∈ remaining, t ⊆ row := by
    obtain ⟨A, sw, covers⟩ := display t ht
    exact ⟨clades N A P.taxa, mem_sdiff.mpr
      ⟨mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_powerset.mpr sw.1, sw⟩, rfl⟩,
        fun ha => unmatched _ ha covers⟩, covers⟩
  rcases remaining.eq_empty_or_nonempty with empty | ⟨T, hT⟩
  · refine ⟨N, ∅, hNet, hBudget, display, fun t ht unmatched => ?_, Or.inl rfl⟩
    obtain ⟨row, hr, _⟩ := find t ht unmatched
    simp [empty] at hr
  · refine ⟨N, T, hNet, hBudget, display, fun t ht unmatched => ?_, Or.inr (mem_sdiff.mp hT).1⟩
    obtain ⟨row, hr, hsub⟩ := find t ht unmatched
    simpa only [card_le_one_iff.mp small hr hT] using hsub

end CoupledClusters
