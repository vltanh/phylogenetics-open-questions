module

public import SplitRecall.Splits

open scoped Classical

@[expose] public section

namespace SplitRecallResult

open SplitRecall Finset

theorem report_packing (r p h : ℕ) (hr : 0 < r) (rho : ℝ)
    (hρ : 0 < rho) (_hρ' : rho ≤ 1)
    (hm : ((2 * r * 2 ^ h : ℕ) : ℝ) ≤ rho * splitBudget r p h / 2)
    (report : Finset (Finset (Leaf r p h))) (hreport : report.card ≤ splitBudget r p h) :
    ((Finset.univ.filter fun bits : Fin r → Bool =>
        rho * splitBudget r p h ≤ (report ∩ fullSplits bits).card).card : ℝ) ≤
      2 / rho := by
  let N := splitBudget r p h
  let S := univ.filter fun bits : Fin r → Bool =>
    rho * N ≤ ((report ∩ fullSplits bits).card : ℝ)
  let C (s : Fin r → Bool) := report ∩ centralSplits s
  have dis : (S : Set (Fin r → Bool)).PairwiseDisjoint C := fun i _ j _ n =>
    (central_disjoint p h n).mono inter_subset_right inter_subset_right
  have high : ∑ s ∈ S, (C s).card ≤ N := by
    rw [← card_biUnion dis]
    exact (card_le_card (biUnion_subset.mpr (fun _ _ => inter_subset_left))).trans hreport
  have low (s : Fin r → Bool) (hs : s ∈ S) : rho * N / 2 ≤ ((C s).card : ℝ) := by
    obtain ⟨sub,sz,fc⟩ := (central_split_family r p h hr).1 s
    have e : (fullSplits (p := p) (h := h) s \ centralSplits s).card = 2*r*2^h := by
      rw [card_sdiff_of_subset sub,fc,sz,splitBudget]; omega
    have u : report ∩ fullSplits s ⊆ C s ∪ (fullSplits s \ centralSplits s) := by
      intro B hb
      obtain ⟨b,k⟩ := mem_inter.mp hb
      by_cases x : B ∈ centralSplits s
      · exact mem_union_left _ (mem_inter.mpr ⟨b,x⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨k,x⟩)
    have t := (card_le_card u).trans (card_union_le _ _)
    rw [e] at t
    have k := (mem_filter.mp hs).2.trans (Nat.cast_le (α := ℝ) |>.mpr t)
    rw [Nat.cast_add] at k
    change _ ≤ rho * (N : ℝ) / 2 at hm
    linarith
  have lower := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at lower
  have q := lower.trans (Nat.cast_le.mpr high)
  change (S.card : ℝ) ≤ _
  have pos : (0 : ℝ) < N := by unfold N splitBudget; positivity
  apply (le_div_iff₀ hρ).mpr
  apply le_of_mul_le_mul_right _ pos
  linarith

theorem hard_family_parameters (rho : ℝ) (hρ : 0 < rho) (hρ' : rho ≤ 1) :
    ∃ r : ℕ, 0 < r ∧ 8 / rho ≤ (2 : ℝ) ^ r ∧
      ∀ n : ℕ, 16 * r / rho ≤ (n : ℝ) →
        ∃ p h : ℕ, n = p + 4 + 2 * r * 2 ^ h ∧
          ((2 * r * 2 ^ h : ℕ) : ℝ) ≤ rho * splitBudget r p h / 2 ∧
          rho * n / (32 * r) ≤ (2 : ℝ) ^ h := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (8/rho) (by norm_num : (1 : ℝ) < 2)
  have rp : 0 < r := Nat.pos_of_ne_zero fun e => by
    rw [e,pow_zero] at hr
    have k := (div_lt_iff₀ hρ).mp hr
    linarith
  refine ⟨r,rp,hr.le,?_⟩
  intro n big
  have ri : (1 : ℝ) ≤ r := by exact_mod_cast rp
  have rr : (0 : ℝ) < r := by linarith
  have sz := (div_le_iff₀ hρ).mp big
  have u : (1 : ℝ) ≤ rho * n / (16 * r) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨h,a,b⟩ := exists_nat_pow_near u (by norm_num : (1 : ℝ) < 2)
  let m := 2*r*2^h
  have ma : (m : ℝ) * 8 ≤ rho*n := by
    unfold m; push_cast
    linarith [(le_div_iff₀ (by positivity)).mp a]
  have n1 : (rho * n) ≤ n := by nlinarith
  have t : 4 + m ≤ n := by
    have e : 4 + (m : ℝ) ≤ n := by linarith
    exact_mod_cast e
  let p := n-4-m
  have eq : n = p+4+m := by unfold p; omega
  refine ⟨p,h,eq,?_,?_⟩
  · have e : (n : ℝ) = splitBudget r p h + (3 : ℝ) := by
      exact_mod_cast (show n = splitBudget r p h + 3 from by unfold splitBudget; unfold m at eq; omega)
    change (m : ℝ) ≤ _
    nlinarith [congrArg (rho * ·) e]
  have el := (div_lt_iff₀ (by positivity)).mp b
  rw [pow_succ] at el
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

end SplitRecallResult
