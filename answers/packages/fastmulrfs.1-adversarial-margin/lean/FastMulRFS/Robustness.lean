module
public import FastMulRFS.Splits

@[expose] public section

namespace FastMulRFS
open scoped BigOperators
variable {β : Type*} [DecidableEq β]

@[simp] theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  classical
  simp only [indicator]
  split_ifs <;> norm_num

@[simp] theorem indicator_le_one (P : Prop) : indicator P ≤ 1 := by
  classical
  simp only [indicator]
  split_ifs <;> norm_num

/-- The full-family certificate, one observation at a time. -/
theorem full_pointwise (A B : Finset β) (hcard : A.card = B.card)
    (o : Observation β) :
    ((A \ B).card : ℝ) *
      (indicator (FullWitness A o) - indicator (¬ Compatible A o)) ≤
    (score A o : ℝ) - score B o := by
  classical
  by_cases hw : FullWitness A o
  · have hc := full_witness_compatible A o hw
    simp only [indicator,if_pos hw,if_neg (not_not.mpr hc),sub_zero,mul_one]
    exact le_of_eq (full_witness_gap A B o hw).symm
  · by_cases hc : Compatible A o
    · simpa [indicator,hw,hc] using compatible_gap_nonneg A B o hc
    · have hg := score_gain_le A B o
      rw [← sdiff_card_eq_of_card_eq A B hcard] at hg
      have hgr : (score B o : ℝ) ≤ score A o + (A \ B).card := by exact_mod_cast hg
      simp only [indicator,if_neg hw,if_pos hc,not_false_eq_true,if_true]
      linarith

/-- Exact weighted profile certificate; there is no factor depending on species count. Formal part of `thm:full`. -/
theorem full_profile_margin {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (o : ι → Observation β) (A B : Finset β) (hcard : A.card = B.card)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    ((A \ B).card : ℝ) * (fullMass I w o A - badMass I w o A) ≤
    profileScore I w o A - profileScore I w o B := by
  have h := Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (full_pointwise A B hcard (o i)) (hw i hi)
  simpa only [profileScore,fullMass,badMass,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_sub,mul_left_comm] using h

/-- Formal part of `thm:full`. -/
theorem full_profile_unique {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (o : ι → Observation β) (A B : Finset β) (hcard : A.card = B.card)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hneq : A ≠ B)
    (hm : badMass I w o A < fullMass I w o A) :
    profileScore I w o B < profileScore I w o A := by
  have hd : (0 : ℝ) < (A \ B).card := by
    exact_mod_cast sdiff_pos_of_ne A B hcard hneq
  have hp := mul_pos hd (sub_pos.mpr hm)
  have hh := full_profile_margin I w o A B hcard hw
  linarith

/-- The stronger certificate charges each missing true split separately. -/
theorem split_pointwise (A B : Finset β) (hcard : A.card = B.card)
    (o : Observation β) :
    (∑ s ∈ A \ B, indicator (SplitWitness A o s)) -
      (A \ B).card * indicator (¬ Compatible A o) ≤
    (score A o : ℝ) - score B o := by
  classical
  by_cases hc : Compatible A o
  · by_cases hf : Complete o
    · have hg := complete_compatible_gap A B o hf hc
      simpa [SplitWitness,indicator,hc,hf,Finset.filter_mem_eq_inter] using hg.ge
    · have hg := compatible_gap_nonneg A B o hc
      simpa [SplitWitness,indicator,hc,hf] using hg
  · have hg := score_gain_le A B o
    rw [← sdiff_card_eq_of_card_eq A B hcard] at hg
    have hgr : (score B o : ℝ) ≤ score A o + (A \ B).card := by exact_mod_cast hg
    simp only [SplitWitness,hc,and_false,false_and,indicator,if_false,not_false_eq_true,
      if_true,Finset.sum_const_zero,mul_one,zero_sub]
    linarith

/-- Formal part of `thm:split`. -/
theorem split_profile_margin {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (o : ι → Observation β) (A B : Finset β) (hcard : A.card = B.card)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∑ s ∈ A \ B, splitMass I w o A s) -
      (A \ B).card * badMass I w o A ≤
    profileScore I w o A - profileScore I w o B := by
  have h := Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (split_pointwise A B hcard (o i)) (hw i hi)
  simp only [profileScore,splitMass,badMass,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_sub] at *
  rw [Finset.sum_comm] at h
  simpa only [mul_left_comm] using h

/-- Every equal-cardinality competitor loses whenever every true split has
more complete clean witness mass than the total bad mass. Formal part of `thm:split`. -/
theorem split_profile_unique {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (o : ι → Observation β) (A B : Finset β) (hcard : A.card = B.card)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hneq : A ≠ B)
    (hcover : ∀ s ∈ A, badMass I w o A < splitMass I w o A s) :
    profileScore I w o B < profileScore I w o A := by
  have hd : (A \ B).Nonempty := Finset.card_pos.mp (sdiff_pos_of_ne A B hcard hneq)
  have hs : (A \ B).card * badMass I w o A < ∑ s ∈ A \ B, splitMass I w o A s := by
    calc
      (A \ B).card * badMass I w o A = ∑ _s ∈ A \ B, badMass I w o A := by simp
      _ < ∑ s ∈ A \ B, splitMass I w o A s :=
        Finset.sum_lt_sum_of_nonempty hd (fun s hs => hcover s (Finset.mem_sdiff.mp hs).1)
  have hg := split_profile_margin I w o A B hcard hw
  linarith

theorem badMass_nonneg {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (o : ι → Observation β) (A : Finset β) (hw : ∀ i ∈ I, 0 ≤ w i) :
    0 ≤ badMass I w o A := by
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (indicator_nonneg _)

/-- The splitwise certificate itself places the truth inside FastMulRFS's
constrained search space. No separate complete-true-family event is needed. Formal part of `thm:split`. -/
theorem truth_in_search_space {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (o : ι → Observation β) (A «Σ» : Finset β)
    (hw : ∀ i ∈ I, 0 ≤ w i) («hΣ» : ContainsComplete I o «Σ»)
    (hcover : ∀ s ∈ A, badMass I w o A < splitMass I w o A s) : A ⊆ «Σ» := by
  classical
  intro s hs
  have hp : 0 < splitMass I w o A s := lt_of_le_of_lt (badMass_nonneg I w o A hw) (hcover s hs)
  by_contra hn
  have hz : splitMass I w o A s = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hnot : ¬ SplitWitness A (o i) s := by
      rintro ⟨hc,_,hmem⟩
      exact hn («hΣ» i hi hc hmem)
    simp [indicator,hnot]
  linarith

/-- The complete-tree version implies every splitwise witness inequality. Formal part of `thm:split`. -/
theorem fullMass_le_splitMass {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (o : ι → Observation β) (A : Finset β) (s : β) (hs : s ∈ A)
    (hw : ∀ i ∈ I, 0 ≤ w i) : fullMass I w o A ≤ splitMass I w o A s := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  by_cases h : FullWitness A (o i)
  · have hsplit : SplitWitness A (o i) s :=
      ⟨h.1,full_witness_compatible A (o i) h,by simpa [h.2] using hs⟩
    simp [indicator,h,hsplit]
  · simpa [indicator,h] using indicator_nonneg (SplitWitness A (o i) s)

end FastMulRFS
