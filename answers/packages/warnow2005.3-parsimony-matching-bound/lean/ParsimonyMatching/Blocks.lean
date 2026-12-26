module

public import ParsimonyMatching.Coupling

@[expose] public noncomputable section

open ParsimonyMatching Finset

namespace ParsimonyMatchingProof

/-- `prop:block` A residual split priced at the matching bound suffices for exactness. -/
theorem block_exact {X : Type} [Fintype X] [DecidableEq X]
    (weight : Finset X → ℚ) (edges : Finset (Finset X)) (s : Finset X)
    (hx : 5 ≤ Fintype.card X) (hedge : ∀ p ∈ edges, p.card = 2)
    (hw : 0 ≤ weight s) (hs : nontrivial s)
    (hcross : ∀ p ∈ edges, ¬compatible s p)
    (price : X → ℚ) (odds : Finset (Finset X)) (fee : Finset X → ℚ)
    (hcover : covers edges weight price odds fee)
    (hcost : matchingDualCost price odds fee ≤ weight s) :
    (∀ full, binarySystem full →
      2 * weightOf weight edges + weight s ≤
        binaryScore weight edges full + binaryScore weight {s} full) ∧
    ∃ full, binarySystem full ∧ displays full s ∧
      binaryScore weight edges full + binaryScore weight {s} full =
        2 * weightOf weight edges + weight s := by
  classical
  constructor
  · intro full hf
    let m := edges.filter (displays full)
    have hm : isMatching m :=
      ⟨fun _ h => hedge _ (mem_filter.mp h).1,
        fun _ h _ h' hne => pair_compatible hx (hedge _ (mem_filter.mp h).1)
          (hedge _ (mem_filter.mp h').1) hne
          (display_comp hf.1 (mem_filter.mp h).2 (mem_filter.mp h').2)⟩
    let charge := fun _ : Finset X => weight
    have hz : weightOf (discounted weight {s} charge) m ≤ 0 := by
      simp [discounted,charge,weightOf]
    have hb : ∀ t ∈ ({s} : Finset (Finset X)), weightOf (charge t) m ≤ weight t := by
      intro t ht
      rw [mem_singleton.mp ht]
      exact (coverage_matching hm (filter_subset _ _) hcover).trans hcost
    have hn : ∀ t ∈ ({s} : Finset (Finset X)), ∀ a ∈ m, compatible t a → charge t a = 0 := by
      intro t ht p hp
      rw [mem_singleton.mp ht]
      exact fun h => (hcross _ (mem_filter.mp hp).1 h).elim
    have h := coupled_bound weight {s} m full edges charge hf
      (fun _ h => (mem_filter.mp h).2) (by simp [hw,hs]) hn hb
      (binary_score_eq weight edges full hx hedge) _ hz
    simpa [weightOf] using h
  have hc : compatibleFamily ({s} : Finset (Finset X)) := by
    simp only [compatibleFamily,mem_singleton,forall_eq]; exact comp_refl s
  obtain ⟨full,hf,he⟩ := binary_completion {s} (by omega) hc (by simpa)
  have hd := he _ (mem_singleton_self _)
  have hn : edges.filter (displays full) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    exact hcross _ (mem_filter.mp hp).1 (display_comp hf.1 hd (mem_filter.mp hp).2)
  refine ⟨_,hf,hd,?_⟩
  rw [binary_score_eq weight edges full hx hedge]
  simp [doubletonCost,cherryWeight,weightOf,hn,binaryScore,(length_one_iff full s hs).mpr hd]

end ParsimonyMatchingProof
