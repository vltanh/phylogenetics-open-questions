module

public import ParsimonyMatching.Changes
public import ParsimonyMatching.Dual

@[expose] public noncomputable section

open ParsimonyMatching Finset

namespace ParsimonyMatchingProof

variable {X : Type} [Fintype X] [DecidableEq X]
variable {s t u : Finset X} {f g : Finset (Finset X)}

lemma coverage_matching {m e : Finset (Finset X)} {w : Finset X → ℚ}
    {price : X → ℚ} {odds : Finset (Finset X)} {fee : Finset X → ℚ}
    (hm : isMatching m) (he : m ⊆ e) (hc : covers e w price odds fee) :
    weightOf w m ≤ matchingDualCost price odds fee :=
  dual_upper_bound m odds w price fee hm hc.1 hc.2.1 hc.2.2.1
    (fun _ h => hc.2.2.2 _ (he h))

lemma residual_payment (weight : Finset X → ℚ) (residual m full : Finset (Finset X))
    (charge : Finset X → Finset X → ℚ) (hb : binarySystem full)
    (hd : ∀ p ∈ m, displays full p)
    (hw : ∀ s ∈ residual, 0 ≤ weight s ∧ nontrivial s)
    (hn : ∀ s ∈ residual, ∀ p ∈ m, compatible s p → charge s p = 0)
    (hbudget : ∀ s ∈ residual, weightOf (charge s) m ≤ weight s) :
    weightOf weight residual + (∑ p ∈ m, ∑ s ∈ residual, charge s p) ≤
      binaryScore weight residual full := by
  rw [sum_comm,weightOf,← sum_add_distrib]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hws,hns⟩ := hw s hs
  by_cases h : displays full s
  · have hz : (∑ p ∈ m, charge s p) = 0 := sum_eq_zero fun p hp =>
      hn s hs p hp (display_comp hb.1 h (hd p hp))
    simp [hz,(length_one_iff full s hns).mpr h]
  have h₁ := length_pos full hns
  have h₂ := mt (length_one_iff full s hns).mp h
  have hbound : (2:ℚ) ≤ binaryLength full s := by
    exact_mod_cast (show 2 ≤ binaryLength full s by omega)
  exact (add_le_add le_rfl (hbudget s hs)).trans
    (by rw [← mul_two]; exact mul_le_mul_of_nonneg_left hbound hws)

lemma coupled_bound (weight : Finset X → ℚ) (residual m full edges : Finset (Finset X))
    (charge : Finset X → Finset X → ℚ) (hb : binarySystem full)
    (hd : ∀ p ∈ m, displays full p)
    (hw : ∀ s ∈ residual, 0 ≤ weight s ∧ nontrivial s)
    (hn : ∀ s ∈ residual, ∀ p ∈ m, compatible s p → charge s p = 0)
    (hbudget : ∀ s ∈ residual, weightOf (charge s) m ≤ weight s)
    (hs : binaryScore weight edges full = 2 * weightOf weight edges - weightOf weight m)
    (u : ℚ) (hupper : weightOf (discounted weight residual charge) m ≤ u) :
    2 * weightOf weight edges + weightOf weight residual - u ≤
      binaryScore weight edges full + binaryScore weight residual full := by
  have he : weightOf (discounted weight residual charge) m =
      weightOf weight m - ∑ p ∈ m, ∑ s ∈ residual, charge s p := by
    simp only [weightOf,discounted,sum_sub_distrib]
  rw [he] at hupper
  linarith [residual_payment weight residual m full charge hb hd hw hn hbudget]

/-- `thm:payments` Matching duals jointly certify residual charges and the discounted savings. -/
theorem mixed_dual_certificate {X : Type} [Fintype X] [DecidableEq X]
    (weight : Finset X → ℚ) (edges residual required : Finset (Finset X))
    (y : Finset X) (p : Finset (Finset ↥y)) (hx : 5 ≤ Fintype.card X)
    (hedge : ∀ a ∈ edges, a.card = 2)
    (hw : ∀ s ∈ residual, 0 ≤ weight s ∧ nontrivial s)
    (charge : Finset X → Finset X → ℚ)
    (hn : ∀ s ∈ residual, ∀ a ∈ allowed edges required y p, compatible s a → charge s a = 0)
    (hbudget : ∀ s ∈ residual, ∃ price odds fee,
      covers (allowed edges required y p) (charge s) price odds fee ∧
        matchingDualCost price odds fee ≤ weight s)
    (price : X → ℚ) (odds : Finset (Finset X)) (fee : Finset X → ℚ)
    (hcover : covers (allowed edges required y p)
      (discounted weight residual charge) price odds fee)
    (full : Finset (Finset X)) (hf : feasible required y p full) :
    2 * weightOf weight edges + weightOf weight residual - matchingDualCost price odds fee ≤
      binaryScore weight edges full + binaryScore weight residual full := by
  classical
  obtain ⟨ha,hm⟩ := feasible_matching hx hedge hf
  refine coupled_bound weight residual (edges.filter (displays full)) full edges charge hf.1
    (fun _ h => (mem_filter.mp h).2) hw (fun s h a h' => hn _ h _ (ha h')) ?_
    (binary_score_eq weight edges full hx hedge) _ (coverage_matching hm ha hcover)
  intro s hs
  obtain ⟨_,_,_,hc,hc'⟩ := hbudget _ hs
  exact (coverage_matching hm ha hc).trans hc'

end ParsimonyMatchingProof
