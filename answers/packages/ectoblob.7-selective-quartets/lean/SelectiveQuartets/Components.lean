module

public import SelectiveQuartets.ComponentDefs
public import SelectiveQuartets.Calibration

@[expose] public noncomputable section

open SelectiveQuartets Finset
open scoped Classical

namespace SelectiveQuartetsProof

theorem row_null {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (star : Bool)
    (r : ChoiceRow A B C) : quartetNull star (rowMass star r) := by
  refine ⟨fun x => ?_, ?_⟩
  · rcases r with a | ⟨a,b,c⟩ <;> rcases x with x | y | z <;>
      cases star <;> simp [rowMass] <;> split <;> norm_num
  · rcases r with a | ⟨a,b,c⟩ <;> cases star <;> simp [rowMass]

lemma coeff_nonneg {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {star : Bool}
    (q : Observation A B C → ℝ) (hq : quartetNull star q) (r : ChoiceRow A B C) :
    0 ≤ rowCoeff q r := by
  have ha := sum_nonneg (s := univ) fun a _ => hq.1 (.inl a)
  have hb := sum_nonneg (s := univ) fun b _ => hq.1 (.inr (.inl b))
  rcases r with a | ⟨a,b,c⟩
  · refine mul_nonneg (sub_nonneg.mpr ?_) (hq.1 _)
    rcases ha.eq_or_lt with h | h
    · rw [← h, div_zero]
      norm_num
    · rw [div_le_iff₀ h, one_mul]
      exact hq.2.2.1
  · exact div_nonneg (mul_nonneg (mul_nonneg (hq.1 _) (hq.1 _)) (hq.1 _)) (mul_nonneg ha hb)

theorem row_decomposition {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (star : Bool) (q : Observation A B C → ℝ) (hq : quartetNull star q)
    (x : Observation A B C) :
    q x = ∑ r, rowCoeff q r * rowMass star r x := by
  have hb := sum_nonneg (s := univ) fun b _ => hq.1 (.inr (.inl b))
  have he := hq.2.1
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hz : (∑ i, q (.inr (.inl i))) = 0 → star = true → ∀ a, q (.inl a) = 0 := by
    intro h hstar a
    exact (sum_eq_zero_iff_of_nonneg (fun i _ => hq.1 (.inl i))).mp
      ((hq.2.2.2 hstar).symm.trans h) a (mem_univ _)
  rcases x with x | y | z
  · simp [rowCoeff, rowMass, mul_ite, ← sum_div, ← mul_sum, ← sum_mul, ← he]
    rcases hb.eq_or_lt with h | h
    · rw [← h]
      by_cases hs : star = true
      · simp [hs, hz h.symm hs x]
      · simp [hs]
    have h₁ := h.trans_le hq.2.2.1
    split
    · next hs =>
      rw [hq.2.2.2 hs, zero_add]
      field_simp
    · field_simp
      ring
  · simp [rowCoeff, rowMass, mul_ite, ← sum_div, ← mul_sum, ← sum_mul, ← he]
    rcases hb.eq_or_lt with h | h
    · have hy := (sum_eq_zero_iff_of_nonneg (fun i _ => hq.1 (.inr (.inl i)))).mp
        h.symm y (mem_univ _)
      simp [hy]
    have h₁ := h.trans_le hq.2.2.1
    field_simp
  · simp [rowCoeff, rowMass, mul_ite, ← sum_div, ← mul_sum, ← sum_mul]
    rcases hb.eq_or_lt with h | h
    · have hzz := (sum_eq_zero_iff_of_nonneg (fun i _ => hq.1 (.inr (.inr i)))).mp
        (he.symm.trans h.symm) z (mem_univ _)
      simp [hzz]
    have h₁ := h.trans_le hq.2.2.1
    field_simp

lemma expansion_sum {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {n : ℕ}
    (star : Bool) (q : Fin n → Observation A B C → ℝ) (hq : ∀ i, quartetNull star (q i))
    (E : Finset (Fin n → Observation A B C)) :
    (∑ x ∈ E, productMass q x) = ∑ r, (∏ i, rowCoeff (q i) (r i)) *
        (∑ x ∈ E, component star r x) := by
  simp_rw [mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun x _ => ?_
  unfold productMass
  simp_rw [fun i => row_decomposition star (q i) (hq i) (x i)]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun r _ => prod_mul_distrib

theorem component_criterion {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {n : ℕ}
    (star : Bool) (R E : Finset (Fin n → Observation A B C)) (α : ℝ) :
    (∀ q : Fin n → Observation A B C → ℝ, (∀ i, quartetNull star (q i)) →
       (∑ x ∈ R, productMass q x) ≤ α * ∑ x ∈ E, productMass q x) ↔
    (∀ r, (∑ x ∈ R, component star r x) ≤ α * ∑ x ∈ E, component star r x) := by
  constructor
  · exact fun h r => h _ (fun i => row_null star (r i))
  intro h q hq
  rw [expansion_sum star q hq, expansion_sum star q hq, mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [mul_left_comm α]
  exact mul_le_mul_of_nonneg_left (h r) (prod_nonneg fun i _ => coeff_nonneg _ (hq i) _)

lemma component_nonneg {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {n : ℕ}
    (star : Bool) (r : Fin n → ChoiceRow A B C) (x : Fin n → Observation A B C) :
    0 ≤ component star r x :=
  prod_nonneg (s := univ) (fun i _ => (row_null star (r i)).1 (x i))

theorem selective_calibration {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {n : ℕ}
    (star : Bool) (stat : (Fin n → Observation A B C) → ℝ)
    (E : Finset (Fin n → Observation A B C)) (α : ℝ) (hα : 0 ≤ α)
    (q : Fin n → Observation A B C → ℝ) (hq : ∀ i, quartetNull star (q i)) :
    (∑ x ∈ E.filter (fun x => selectiveTail star stat E x ≤ α), productMass q x) ≤
      α * ∑ x ∈ E, productMass q x := by
  refine (component_criterion star _ E α).mpr ?_ q hq
  intro r
  have hn := component_nonneg star r
  rcases (sum_nonneg (s := E) fun x _ => hn x).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ E) (fun i _ _ => hn i))
      h.ge
  refine le_trans ?_ (discrete_conditional_calibration _ stat E α hn h hα)
  rw [sum_filter, sum_filter]
  refine sum_le_sum fun x _ => ?_
  have hh : fairTail (component star r) stat E x ≤ selectiveTail star stat E x ∨
      component star r x = 0 := by
    rcases (hn x).eq_or_lt with hx | hx
    · exact Or.inr hx.symm
    refine Or.inl (le_csSup ?_ (Set.mem_insert_of_mem 0 ?_))
    · exact ((Set.toFinite _).image _ |>.insert _).bddAbove
    · exact Set.mem_image_of_mem _ hx
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact (hh.resolve_left (fun v => h₂ (v.trans h₁))).le
  · exact hn x
  · exact le_rfl

end SelectiveQuartetsProof
