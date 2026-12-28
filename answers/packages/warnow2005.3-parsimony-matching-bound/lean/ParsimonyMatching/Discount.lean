module

public import ParsimonyMatching.TwoCherries

@[expose] public noncomputable section

open ParsimonyMatching Finset

namespace ParsimonyMatchingProof

variable {X : Type} [Fintype X] [DecidableEq X]
variable {s p t : Finset X} {f m j : Finset (Finset X)}

lemma crossing_credit (hf : binarySystem f) (hm : isMatching m)
    (hd : ∀ p ∈ m, displays f p) (hs : nontrivial s)
    (w : ℚ) (hw : 0 ≤ w) (a : Finset X → ℚ)
    (hz : ∀ p ∈ m, compatible s p → a p = 0)
    (ha : ∀ p ∈ m, ¬ compatible s p →
      a p ≤ w * (1 - 1 / (min s.card (opposite s).card : ℕ))) :
    w + weightOf a m ≤ w * binaryLength f s := by
  classical
  let c := m.filter fun p => ¬ compatible s p
  have hsub : c ⊆ m := filter_subset _ _
  have hc : isMatching c := ⟨fun p hp => hm.1 _ (hsub hp),
    fun p hp q hq => hm.2 p (hsub hp) q (hsub hq)⟩
  obtain ⟨hl,hex⟩ := crossing_changes f c s hf hc
    (fun p hp => hd p (hsub hp)) (fun _ h => (mem_filter.mp h).2)
  let r := min s.card (opposite s).card
  have hr : 0 < (r : ℚ) := by
    exact_mod_cast (show 0 < r from lt_of_lt_of_le (by decide : 0 < 2) (le_min hs.1 hs.2))
  have hm' : weightOf a m = ∑ p ∈ c, a p :=
    (sum_filter_of_ne (p := fun p => ¬ compatible s p) (s := m) (f := a) fun p hp hn h => hn (hz _ hp h)).symm
  have ha' : weightOf a m ≤ (c.card : ℚ) * (w * (1 - 1 / (r : ℚ))) := by
    rw [hm']
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s := c) (fun p hp => ha p (hsub hp) (mem_filter.mp hp).2))
  have hnum : 1 + (c.card : ℚ) * (1 - 1 / (r : ℚ)) ≤ binaryLength f s := by
    by_cases h : c.card < r
    · have h' : (c.card : ℚ) + 1 ≤ binaryLength f s := by exact_mod_cast hex h
      nlinarith [show 0 ≤ (c.card : ℚ) * (1 / (r : ℚ)) by positivity]
    have h' : (r : ℚ) ≤ c.card := by exact_mod_cast le_of_not_gt h
    have hg : (c.card : ℚ) ≤ binaryLength f s := by exact_mod_cast hl
    have hdiv := (one_le_div hr).mpr h'
    rw [mul_sub,mul_one,← mul_div_assoc,mul_one]
    linarith
  linarith [mul_le_mul_of_nonneg_left hnum hw]

/-- `thm:discount` Uniform crossing credit and a price shift for unavoidable cherries. -/
theorem crossing_certificate {X : Type} [Fintype X] [DecidableEq X]
    (weight : Finset X → ℚ) (edges residual required : Finset (Finset X))
    (y : Finset X) (p : Finset (Finset ↥y)) (hx : 5 ≤ Fintype.card X)
    (hedge : ∀ a ∈ edges, a.card = 2)
    (hw : ∀ s ∈ residual, 0 ≤ weight s ∧ nontrivial s)
    (charge : Finset X → Finset X → ℚ)
    (hz : ∀ s ∈ residual, ∀ a ∈ allowed edges required y p, compatible s a → charge s a = 0)
    (ha : ∀ s ∈ residual, ∀ a ∈ allowed edges required y p, ¬ compatible s a →
      charge s a ≤ weight s * (1 - 1 / (min s.card (opposite s).card : ℕ)))
    (z : ℚ) (hpos : 0 ≤ z) (hall : z ≠ 0 → ∀ a : Finset X, a.card = 2 → a ∈ edges)
    (price : X → ℚ) (odds : Finset (Finset X)) (fee : Finset X → ℚ)
    (hcover : covers (allowed edges required y p)
      (fun a => discounted weight residual charge a + z) price odds fee)
    (full : Finset (Finset X)) (hf : feasible required y p full) :
    2 * weightOf weight edges + weightOf weight residual + 2 * z -
        matchingDualCost price odds fee ≤
      binaryScore weight edges full + binaryScore weight residual full := by
  classical
  let m := edges.filter (displays full)
  obtain ⟨hsub,hm⟩ := feasible_matching hx hedge hf
  have hc : 2 * z ≤ (m.card : ℚ) * z := by
    by_cases h : z = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast two_cherries hx full edges hf.1 (hall h)) hpos
  have hl : weightOf weight residual + (∑ a ∈ m, ∑ s ∈ residual, charge s a) ≤
      binaryScore weight residual full := by
    rw [sum_comm,weightOf,← sum_add_distrib]
    exact sum_le_sum fun s hs => crossing_credit hf.1 hm (fun _ h => (mem_filter.mp h).2)
      (hw _ hs).2 (weight s) (hw _ hs).1 (charge s) (fun _ h => hz _ hs _ (hsub h))
      (fun _ h => ha _ hs _ (hsub h))
  have hu : weightOf weight m - (∑ a ∈ m, ∑ s ∈ residual, charge s a) +
      (m.card : ℚ) * z ≤ matchingDualCost price odds fee := by
    have hd := coverage_matching hm hsub hcover
    simp only [weightOf,discounted,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at hd
    exact hd
  rw [binary_score_eq weight edges full hx hedge]
  change _ ≤ 2 * weightOf weight edges - weightOf weight m + _
  linarith

end ParsimonyMatchingProof
