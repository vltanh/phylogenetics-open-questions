module

public import GhostTransfer.Witness

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

theorem frequency_total : (∑ s ∈ shared I, (frequency I s - 1)) =
    Fintype.card (Leaf I) - Fintype.card S := by
  have eq : (∑ s ∈ shared I, (frequency I s - 1)) = ∑ s, (frequency I s - 1) := by
    refine sum_subset (subset_univ _) ?_
    intro s _ h
    have : ¬ 2 ≤ frequency I s := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
    omega
  have ef : (∑ s, (frequency I s - 1)) + Fintype.card S = Fintype.card (Leaf I) := by
    calc
      _ = ∑ s, (frequency I s - 1 + 1) := by simp [sum_add_distrib]
      _ = ∑ s, frequency I s := by
        refine sum_congr rfl ?_
        intro s _
        obtain ⟨u,hu,hs⟩ := I.species_surjective s
        exact Nat.sub_add_cancel (card_pos.mpr ⟨⟨u,hu⟩,mem_filter.mpr ⟨mem_univ _,hs⟩⟩)
      _ = _ := by
        simpa [frequency] using (sum_fiberwise (univ : Finset (Leaf I)) (fun l => I.species l.val)
          (fun _ => (1 : ℕ)))
  omega

/-- `lem:sharp` Diversity and saturation force at least one hybrid per repeated species and excess at least the copy surplus. -/
theorem sharp_lower (d : Diverse I) (h : Saturated I) {W : Type} [Fintype W] (N : Host W S)
    (μ : V → Locus W)
    (ok : N.Endpoints) (faith : ExactSupport I N μ) :
    (shared I).card ≤ N.hybrids.card ∧ Fintype.card (Leaf I) - Fintype.card S ≤ N.excess := by
  have gen : ∀ s, ∃ R : Finset V, s ∈ shared I → Witness I s R ∧ frequency I s ≤ R.card := by
    intro s
    by_cases hs : s ∈ shared I
    · obtain ⟨R,w⟩ := h s hs
      exact ⟨R,fun _ => w⟩
    · exact ⟨∅,fun e => (hs e).elim⟩
  obtain ⟨R,hR⟩ := Classical.axiomOfChoice gen
  have b := lower_bound d ok faith (shared I) R (fun s hs => (hR s hs).1)
    (fun s hs => (mem_filter.mp hs).2.trans (hR s hs).2)
  rw [← frequency_total I]
  exact ⟨b.1,le_trans (sum_le_sum fun s hs => Nat.sub_le_sub_right (hR s hs).2 1) b.2⟩

/-- `thm:optimal` For safe, diverse, saturated inputs the sketch minimizes hybrid count and excess with exact support. -/
theorem optimal (hs : 2 ≤ Fintype.card S) (h : Safe I) (d : Diverse I) (sat : Saturated I) :
    ∃ A : Sketch I, A.host.Regular ∧ Dated I A.host A.image (geneTime I) A.incoming ∧
      ExactSupport I A.host A.image ∧ A.host.hybrids.card = (shared I).card ∧
      A.host.excess = Fintype.card (Leaf I) - Fintype.card S ∧
      ∀ (W : Type) [Fintype W] (N : Host W S) (μ : V → Locus W),
        N.Endpoints → ExactSupport I N μ →
        A.host.hybrids.card ≤ N.hybrids.card ∧ A.host.excess ≤ N.excess := by
  obtain ⟨A,ok,r,f,p,b⟩ := simple_extension I hs h d
  obtain ⟨x,y⟩ := sharp_lower I d sat _ _ ok.endpoints f
  refine ⟨A,ok,r,f,le_antisymm p x,le_antisymm b y,?_⟩
  intro W ft N μ ok' f'
  obtain ⟨c,e⟩ := sharp_lower I d sat _ _ ok' f'
  exact ⟨p.trans c,b.trans e⟩

end
end GhostTransfer
