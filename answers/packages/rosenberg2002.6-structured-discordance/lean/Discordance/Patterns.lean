module

public import Discordance.PanelDefs

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

variable {I : Type*} [DecidableEq I]

lemma contrast_insert (f : Finset I → ℝ) (i : I) (S : Finset I) (hi : i ∉ S) :
    contrast f (insert i S) = contrast (fun B => f (insert i B) - f B) S := by
  unfold contrast
  rw [sum_powerset_insert hi, ← sum_add_distrib]
  refine sum_congr rfl fun B hB => ?_
  have hb : i ∉ B := fun h => hi (mem_powerset.mp hB h)
  have hd : i ∉ S \ B := fun h => hi (mem_sdiff.mp h).1
  rw [insert_sdiff_of_notMem S hb, card_insert_of_notMem hd, pow_succ, insert_sdiff_insert,
    sdiff_insert_of_notMem hi]
  ring

/-- `lem:contrast` All response probabilities can be read back from their interaction contrasts. -/
theorem recover_response (f : Finset I → ℝ) (B : Finset I) :
    subsetSum (contrast f) B = f B := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [subsetSum, contrast]
  | @insert i B hi ih =>
    unfold subsetSum
    rw [sum_powerset_insert hi]
    have h : (∑ S ∈ B.powerset, contrast f (insert i S)) =
        subsetSum (contrast (fun T => f (insert i T) - f T)) B := by
      exact sum_congr rfl fun S hS => contrast_insert f _ S (fun h => hi (mem_powerset.mp hS h))
    rw [h, ih]
    change subsetSum (contrast f) B + _ = _
    rw [ih]
    ring

lemma subset_insert (f : Finset I → ℝ) (i : I) (B : Finset I) (hi : i ∉ B) :
    subsetSum f (insert i B) - subsetSum f B = subsetSum (fun S => f (insert i S)) B := by
  unfold subsetSum
  rw [sum_powerset_insert hi, add_sub_cancel_left]

/-- `lem:contrast` Prescribing contrasts by subset summation realizes them exactly. -/
theorem recover_contrast (f : Finset I → ℝ) (S : Finset I) :
    contrast (subsetSum f) S = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [contrast, subsetSum]
  | @insert i S hi ih =>
    rw [contrast_insert _ _ _ hi]
    refine Eq.trans ?_ (ih (fun B => f (insert i B)))
    refine sum_congr rfl fun B hB => ?_
    dsimp only
    rw [subset_insert f i B (fun h => hi (mem_powerset.mp hB h))]

variable [Fintype I]

lemma pattern_total (p : I → ℝ) : ∑ B, patternMass p B = 1 := by
  have h := prod_add p (fun i => 1 - p i) univ
  simp only [powerset_univ, add_sub_cancel, prod_const_one] at h
  exact h.symm

/-- `thm:expansion` The conditional pattern weights form a probability law. -/
theorem pattern_prob (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : probLaw (patternMass p) :=
  ⟨fun _ => mul_nonneg (prod_nonneg fun i _ => (hp i).1)
    (prod_nonneg fun i _ => sub_nonneg.mpr (hp i).2), pattern_total _⟩

lemma mandatory_product (p : I → ℝ) (S : Finset I) :
    (∑ B, if S ⊆ B then patternMass p B else 0) = ∏ i ∈ S, p i := by
  let d := fun i => if i ∈ S then (0 : ℝ) else 1 - p i
  have hleft : (∏ i, (p i + d i)) = ∏ i ∈ S, p i := by
    calc
      _ = ∏ i ∈ S, (p i + d i) := by
        symm
        apply prod_subset (subset_univ _)
        intro i _ hi
        simp [d, hi]
      _ = _ := prod_congr rfl (fun i hi => by simp [d, hi])
  rw [← hleft, prod_add, powerset_univ]
  refine sum_congr rfl fun B _ => ?_
  by_cases h : S ⊆ B
  · rw [ite_eq_left h]
    unfold patternMass
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have hn : i ∉ S := fun he => (mem_sdiff.mp hi).2 (h he)
    simp [d, hn]
  · rw [ite_eq_right h]
    obtain ⟨i, hi, hm⟩ := not_subset.mp h
    have h₁ : (∏ j ∈ univ \ B, d j) = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i, hm⟩) (by simp [d, hi])
    rw [h₁, mul_zero]

lemma sum_of_subsets (B : Finset I) (c : Finset I → ℝ) :
    subsetSum c B = ∑ S, if S ⊆ B then c S else 0 := by
  rw [← sum_filter]
  have he : univ.filter (fun S => S ⊆ B) = B.powerset := by ext; simp
  rw [he]
  rfl

/-- `thm:expansion` Products of survival probabilities weight the interaction contrasts. -/
theorem expected_contrast (p : I → ℝ) (f : Finset I → ℝ) :
    expected p f = ∑ S, (∏ i ∈ S, p i) * contrast f S := by
  calc
    _ = ∑ B, ∑ S, (if S ⊆ B then patternMass p B else 0) * contrast f S := by
      refine sum_congr rfl fun B _ => ?_
      conv_lhs => rhs; rw [← recover_response f B, sum_of_subsets]
      rw [mul_sum]
      refine sum_congr rfl fun S _ => ?_
      by_cases h : S ⊆ B <;> simp [h]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul, mandatory_product]

end Discordance.Proof
