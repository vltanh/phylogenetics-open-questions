import CompleteCoverage.Bootstrap

namespace CompleteCoverage
open scoped BigOperators
variable {α : Type*} [DecidableEq α] [Fintype α]

noncomputable def Law.point (t : Tree α) (hv : Valid t)
    (hf : leaves t = Finset.univ) : Law α :=
  Law.ofFunction (ι := Unit) (fun _ => t) (fun _ => 1)
    (by intro i; norm_num) (by simp) (fun _ => hv) (fun _ => hf)

@[simp] theorem Law.point_expect (t : Tree α) (hv : Valid t)
    (hf : leaves t = Finset.univ) (f : Tree α → ℝ) :
    (Law.point t hv hf).expect f = f t := by
  rw [Law.point, Law.ofFunction_expect]
  simp

theorem Law.indicator_bounds (P : Law α) (C : Finset α) :
    0 ≤ P.expect (fun t => indicator (Clade C t)) ∧
      P.expect (fun t => indicator (Clade C t)) ≤ 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (P.nonneg i)
    simp only [indicator]
    split_ifs <;> norm_num
  · calc
      P.expect (fun t => indicator (Clade C t)) ≤ ∑ i, P.weight i * 1 := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (P.nonneg i)
        simp only [indicator]
        split_ifs <;> norm_num
      _ = 1 := by simpa using P.total

theorem bicomb_false_has (c d : List α)
    (hc : 2 ≤ c.toFinset.card) (hd : d ≠ []) (hcd : List.Disjoint c d) :
    Clade c.toFinset (bicomb c d (fun _ => false)) := by
  exact (bicomb_clade_rule c d _ hc hd hcd).2 (Or.inr (by simp))

theorem bicomb_true_lacks (c d : List α)
    (hc : 2 ≤ c.toFinset.card) (hd : d ≠ []) (hcd : List.Disjoint c d) :
    ¬Clade c.toFinset (bicomb c d (fun _ => true)) := by
  rw [bicomb_clade_rule c d _ hc hd hcd]
  rintro (h | h)
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil d hd
    have he := h.2 x hx
    cases he
  · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < c.toFinset.card by omega)
    have he := h x (List.mem_toFinset.mp hx)
    cases he

/-- The indistinguishable pair can straddle 1/2, so ambiguity can change the
majority-consensus conclusion rather than merely a reported decimal. -/
theorem centered_witness (c d : List α)
    (hn : (c ++ d).Nodup) (hc : 2 ≤ c.toFinset.card) (hd : d ≠ [])
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) (w : (α → Bool) → ℝ)
    (hw : w (fun _ => true) = 0) :
    ∃ P Q : Law α,
      (∀ f, P.observe w f = Q.observe w f) ∧
      P.expect (fun t => indicator (Clade c.toFinset t)) =
        1/2+1/(2*denominator α) ∧
      Q.expect (fun t => indicator (Clade c.toFinset t)) =
        1/2-1/(2*denominator α) := by
  classical
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil d hd
  have hcd : List.Disjoint c d := hn.disjoint
  let s := sign (targetMask c.toFinset)
  have hs : s = 1 ∨ s = -1 := sign_cases _
  have hns : -s = 1 ∨ -s = -1 := by rcases hs with h | h <;> simp [h]
  let A := parityLaw c d hn hcover x s hs
  let B := parityLaw c d hn hcover x (-s) hns
  let F : Tree α → ℝ := fun t => indicator (Clade c.toFinset t)
  let ph := A.expect F
  let pl := B.expect F
  have hg : ph-pl = 2/denominator α := by
    change A.expect F-B.expect F = _
    rw [parityLaw_expect, parityLaw_expect]
    exact clade_gap c d hc hd hcd hcover
  have hph : 0 ≤ ph ∧ ph ≤ 1 := A.indicator_bounds _
  have hpl : 0 ≤ pl ∧ pl ≤ 1 := B.indicator_bounds _
  obtain ⟨ha0,ha1,hhi,hlo⟩ := center_gap ph pl hph hpl (2/denominator α) hg
  have heps : (2/denominator α)/4 = 1/(2*denominator α) := by
    field_simp [denominator_ne_zero (α := α)]
    <;> ring
  rw [heps] at hhi hlo
  let a := 1-(ph+pl)/2
  have ha : 0 ≤ a ∧ a ≤ 1 := ⟨ha0,ha1⟩
  have hfull (b : α → Bool) : leaves (bicomb c d b) = Finset.univ := by
    rw [leaves_bicomb]
    ext y
    simp [hcover y]
  let Y := Law.point (bicomb c d (fun _ => false)) (valid_bicomb c d hn _) (hfull _)
  let N := Law.point (bicomb c d (fun _ => true)) (valid_bicomb c d hn _) (hfull _)
  let R := Y.mix N a ha
  have hR : R.expect F = a := by
    rw [Law.mix_expect, Law.point_expect, Law.point_expect]
    simp [F, indicator, bicomb_false_has c d hc hd hcd,
      bicomb_true_lacks c d hc hd hcd]
  have hh : (0 : ℝ) ≤ 1/2 ∧ (1 : ℝ)/2 ≤ 1 := by norm_num
  refine ⟨A.mix R (1/2) hh, B.mix R (1/2) hh, ?_, ?_, ?_⟩
  · intro f
    rw [Law.mix_observe, Law.mix_observe]
    have he : A.observe w f = B.observe w f := by
      rw [parityLaw_observe, parityLaw_observe]
      apply proper_joint_experiments_equal c d w _ s f
      intro keep hk
      by_contra he
      have heq : keep = (fun _ => true) := by
        funext y
        have hy : keep y ≠ false := by intro h; exact he ⟨y,h⟩
        cases hy' : keep y <;> simp_all
      exact hk (heq ▸ hw)
    rw [he]
  · change (A.mix R (1/2) hh).expect F = _
    rw [Law.mix_expect, hR]
    change (1/2)*ph+(1-1/2)*a = _
    dsimp [a]
    linarith [hhi]
  · change (B.mix R (1/2) hh).expect F = _
    rw [Law.mix_expect, hR]
    change (1/2)*pl+(1-1/2)*a = _
    dsimp [a]
    linarith [hlo]

/-- Finite bootstrap separation; this concerns the explicitly defined
completion-then-majority procedure, not every possible bootstrap method. -/
theorem bootstrap_separation (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε)
    (hp : 0 ≤ 1/2-ε ∧ 1/2+ε ≤ 1) :
    majoritySupport m (1/2+ε) - majoritySupport m (1/2-ε) ≥
      1-1/(2*m*ε^2) := by
  have hl := majority_low_bound m hm (1/2-ε) ε
    ⟨hp.1,by linarith⟩ hε (le_refl _)
  have hh := majority_high_bound m hm (1/2+ε) ε
    ⟨by linarith,hp.2⟩ hε (le_refl _)
  have he : (1 : ℝ)/(2*m*ε^2) = 2*(1/(4*m*ε^2)) := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    field_simp [hm', ne_of_gt hε]
    <;> ring
  linarith

end CompleteCoverage
