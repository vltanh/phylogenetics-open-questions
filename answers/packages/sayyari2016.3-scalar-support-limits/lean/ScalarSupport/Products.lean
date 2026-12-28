import ScalarSupport.Defs

namespace ScalarSupport

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

theorem factor_bounds {a x : ℝ} (ha : 1 ≤ a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 ≤ factor a x ∧ factor a x ≤ a := by
  unfold factor
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) hx0]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hx1)]

theorem complement_factor_identity (a x : ℝ) :
    factor a x * factor a (1 - x) = a + (a - 1)^2 * x * (1 - x) := by
  unfold factor
  ring

theorem product_bounds (s : Finset ι) (a x : ι → ℝ)
    (ha : Ratios s a) (hx : Cube s x) :
    1 ≤ leftProduct s a x ∧ leftProduct s a x ≤ totalProduct s a ∧
    1 ≤ rightProduct s a x ∧ rightProduct s a x ≤ totalProduct s a := by
  have hleft : ∀ i ∈ s, 1 ≤ factor (a i) (x i) ∧ factor (a i) (x i) ≤ a i :=
    fun i hi => factor_bounds (ha i hi) (hx i hi).1 (hx i hi).2
  have hright : ∀ i ∈ s, 1 ≤ factor (a i) (1 - x i) ∧
      factor (a i) (1 - x i) ≤ a i := by
    intro i hi
    apply factor_bounds (ha i hi) <;> linarith [(hx i hi).1, (hx i hi).2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.one_le_prod₀ (fun i hi => (hleft i hi).1)
  · exact Finset.prod_le_prod₀ (fun i hi => le_trans zero_le_one (hleft i hi).1)
      (fun i hi => (hleft i hi).2)
  · exact Finset.one_le_prod₀ (fun i hi => (hright i hi).1)
  · exact Finset.prod_le_prod₀ (fun i hi => le_trans zero_le_one (hright i hi).1)
      (fun i hi => (hright i hi).2)

/-- Lemma 2.1: the two alternative evidence products have product at least P. -/
theorem alternative_product_lower (s : Finset ι) (a x : ι → ℝ)
    (ha : Ratios s a) (hx : Cube s x) :
    totalProduct s a ≤ leftProduct s a x * rightProduct s a x := by
  unfold totalProduct leftProduct rightProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun i hi => le_trans zero_le_one (ha i hi))
  intro i hi
  rw [complement_factor_identity]
  have hn : 0 ≤ (a i - 1)^2 * x i * (1 - x i) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hx i hi).1) (sub_nonneg.mpr (hx i hi).2)
  linarith

/-- Lemma 2.1: the upper sum bound is attained by aligned alternative probabilities. -/
theorem alternative_sum_upper (s : Finset ι) (a x : ι → ℝ)
    (ha : Ratios s a) (hx : Cube s x) :
    otherEvidence s a x ≤ totalProduct s a + 1 := by
  induction s using Finset.induction_on with
  | empty => simp [otherEvidence, leftProduct, rightProduct, totalProduct]
  | @insert i s hi ih =>
    have hai : 1 ≤ a i := ha i (Finset.mem_insert_self _ _)
    have hxi := hx i (Finset.mem_insert_self _ _)
    have has : Ratios s a := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hxs : Cube s x := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hb := product_bounds s a x has hxs
    have hm : x i * leftProduct s a x + (1 - x i) * rightProduct s a x ≤
        totalProduct s a := by
      have h1 := mul_le_mul_of_nonneg_left hb.2.1 hxi.1
      have h2 := mul_le_mul_of_nonneg_left hb.2.2.2 (sub_nonneg.mpr hxi.2)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hai)
    have his := ih has hxs
    simp only [otherEvidence, leftProduct, rightProduct, totalProduct,
      Finset.prod_insert hi] at *
    simp only [factor] at *
    nlinarith

theorem aligned_evidence (s : Finset ι) (a : ι → ℝ) :
    otherEvidence s a (fun _ => 0) = totalProduct s a + 1 := by
  simp [otherEvidence, leftProduct, rightProduct, factor, totalProduct, add_comm]

theorem cube_corner (s : Finset ι) (b : ι → Bool) : Cube s (corner b) := by
  intro i hi
  cases h : b i <;> simp [corner, h]

theorem corner_products (s : Finset ι) (a : ι → ℝ) (b : ι → Bool) :
    leftProduct s a (corner b) = (∏ i ∈ s.filter (fun i => b i = true), a i) ∧
    rightProduct s a (corner b) = (∏ i ∈ s.filter (fun i => b i = false), a i) := by
  constructor
  · rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i hi
    cases h : b i <;> simp [factor, corner, h]
  · rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i hi
    cases h : b i <;> simp [factor, corner, h]

theorem corner_product_identity (s : Finset ι) (a : ι → ℝ) (b : ι → Bool) :
    leftProduct s a (corner b) * rightProduct s a (corner b) = totalProduct s a := by
  unfold leftProduct rightProduct totalProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  cases h : b i <;> simp [factor, corner, h]

theorem left_corner_update {s : Finset ι} {i : ι} (hi : i ∉ s)
    (a : ι → ℝ) (b : ι → Bool) (v : Bool) :
    leftProduct s a (corner (Function.update b i v)) = leftProduct s a (corner b) := by
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := by rintro rfl; exact hi hj
  simp [corner, Function.update_of_ne hji]

theorem right_corner_update {s : Finset ι} {i : ι} (hi : i ∉ s)
    (a : ι → ℝ) (b : ι → Bool) (v : Bool) :
    rightProduct s a (corner (Function.update b i v)) = rightProduct s a (corner b) := by
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := by rintro rfl; exact hi hj
  simp [corner, Function.update_of_ne hji]

/-- A convex combination is at least one of its endpoints, without sign hypotheses. -/
theorem choose_endpoint (A B t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ v : Bool, (if v then B else A) ≤ (1 - t) * A + t * B := by
  by_cases h : A ≤ B
  · refine ⟨false, ?_⟩
    change A ≤ (1 - t) * A + t * B
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr h)]
  · refine ⟨true, ?_⟩
    change B ≤ (1 - t) * A + t * B
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (le_of_not_ge h))]

/-- Lemma 2.2: every real completion can be rounded to a no-worse vertex.
The weighted form makes the induction exact and also permits unequal topology priors. -/
theorem corner_min_weighted (s : Finset ι) (a x : ι → ℝ)
    (hx : Cube s x) (c d : ℝ) :
    ∃ b : ι → Bool,
      c * leftProduct s a (corner b) + d * rightProduct s a (corner b) ≤
      c * leftProduct s a x + d * rightProduct s a x := by
  induction s using Finset.induction_on generalizing c d with
  | empty => exact ⟨fun _ => false, by simp [leftProduct, rightProduct]⟩
  | @insert i s hi ih =>
    have hxi := hx i (Finset.mem_insert_self _ _)
    have hxs : Cube s x := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    obtain ⟨b, hb⟩ := ih hxs (c * factor (a i) (x i))
      (d * factor (a i) (1 - x i))
    let L := leftProduct s a (corner b)
    let R := rightProduct s a (corner b)
    obtain ⟨v, hv⟩ := choose_endpoint (c * L + d * a i * R)
      (c * a i * L + d * R) (x i) hxi.1 hxi.2
    refine ⟨Function.update b i v, ?_⟩
    have hround :
        c * leftProduct (insert i s) a (corner (Function.update b i v)) +
          d * rightProduct (insert i s) a (corner (Function.update b i v)) =
        (if v then c * a i * L + d * R else c * L + d * a i * R) := by
      simp only [leftProduct, rightProduct, Finset.prod_insert hi]
      change c * (factor (a i) (corner (Function.update b i v) i) *
          leftProduct s a (corner (Function.update b i v))) +
        d * (factor (a i) (1 - corner (Function.update b i v) i) *
          rightProduct s a (corner (Function.update b i v))) = _
      rw [left_corner_update hi, right_corner_update hi]
      cases v <;> simp [corner, factor, L, R] <;> ring
    rw [hround]
    calc
      _ ≤ (1 - x i) * (c * L + d * a i * R) +
          x i * (c * a i * L + d * R) := hv
      _ = c * factor (a i) (x i) * L +
          d * factor (a i) (1 - x i) * R := by unfold factor; ring
      _ ≤ c * factor (a i) (x i) * leftProduct s a x +
          d * factor (a i) (1 - x i) * rightProduct s a x := hb
      _ = _ := by
        simp only [leftProduct, rightProduct, Finset.prod_insert hi]
        ring

theorem corner_min (s : Finset ι) (a x : ι → ℝ) (hx : Cube s x) :
    ∃ b : ι → Bool, otherEvidence s a (corner b) ≤ otherEvidence s a x := by
  simpa [otherEvidence] using corner_min_weighted s a x hx 1 1

end ScalarSupport
