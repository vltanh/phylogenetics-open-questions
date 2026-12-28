import UnconditionalPD.Defs

open scoped Classical

namespace UnconditionalPD
open Finset
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

/-- Product-law factorization, proved by the finite distributive law. -/
theorem expectation_product (w : Ω → ℝ) (g : I → Ω → ℝ) :
    expectation w (fun x => ∏ i, g i (x i)) = ∏ i, ∑ z, w z * g i z := by
  letI : DecidableEq I := fun _ _ => Classical.propDecidable _
  simp only [expectation, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => w z * g i z)).symm

theorem expectation_const (w : Ω → ℝ) (hw : ∑ z, w z = 1) (c : ℝ) :
    expectation (I := I) w (fun _ => c) = c := by
  unfold expectation
  rw [← sum_mul]
  letI : DecidableEq I := fun _ _ => Classical.propDecidable _
  have h : (∑ x : I → Ω, ∏ i, w (x i)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hw]
  rw [h, one_mul]

theorem expectation_sum {J : Type*} (w : Ω → ℝ) (s : Finset J)
    (f : J → (I → Ω) → ℝ) :
    expectation w (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, expectation w (f j) := by
  simp only [expectation, Finset.mul_sum]
  exact sum_comm

theorem expectation_sub (w : Ω → ℝ) (f g : (I → Ω) → ℝ) :
    expectation w (fun x => f x - g x) = expectation w f - expectation w g := by
  simp [expectation, mul_sub, sum_sub_distrib]

theorem expectation_smul (w : Ω → ℝ) (c : ℝ) (f : (I → Ω) → ℝ) :
    expectation w (fun x => c * f x) = c * expectation w f := by
  unfold expectation
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x hx
  ring

theorem expectation_div (w : Ω → ℝ) (f : (I → Ω) → ℝ) (c : ℝ) :
    expectation w (fun x => f x / c) = expectation w f / c := by
  simp [expectation, mul_div_assoc, sum_div]

/-- A selected set has the actual independent avoidance probability. -/
theorem expectation_avoid (w : Ω → ℝ) (hw : ∑ z, w z = 1)
    (A : Finset Ω) (S : Finset I) :
    expectation w (avoid A S) = outsideMass w A ^ S.card := by
  let g : I → Ω → ℝ := fun i z => if i ∈ S then (if z ∉ A then 1 else 0) else 1
  have hf : (fun x => ∏ i, g i (x i)) = avoid A S := by
    funext x
    simp [g, avoid, Finset.prod_ite_mem_eq]
  rw [← hf, expectation_product]
  have hg : ∀ i, (∑ z, w z * g i z) = if i ∈ S then outsideMass w A else 1 := by
    intro i
    by_cases hi : i ∈ S <;> simp [g, hi, outsideMass, hw]
  simp_rw [hg]
  simp [Finset.prod_ite_mem_eq]

/-- Independence is derived for disjoint selected sets, regardless of overlap of cuts. -/
theorem expectation_disjoint_product (w : Ω → ℝ) (hw : ∑ z, w z = 1)
    (A B : Finset Ω) (S T : Finset I) (hST : Disjoint S T) :
    expectation w (fun x => avoid A S x * avoid B T x) =
      outsideMass w A ^ S.card * outsideMass w B ^ T.card := by
  let g : I → Ω → ℝ := fun i z =>
    (if i ∈ S then (if z ∉ A then 1 else 0) else 1) *
    (if i ∈ T then (if z ∉ B then 1 else 0) else 1)
  have hf : (fun x => ∏ i, g i (x i)) = (fun x => avoid A S x * avoid B T x) := by
    funext x
    simp only [g, prod_mul_distrib]
    simp [Finset.prod_ite_mem_eq, avoid]
  rw [← hf, expectation_product]
  have hg : ∀ i, (∑ z, w z * g i z) =
      (if i ∈ S then outsideMass w A else 1) *
      (if i ∈ T then outsideMass w B else 1) := by
    intro i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T
    · exact False.elim ((Finset.disjoint_left.mp hST) hs ht)
    · simp [g, hs, ht, outsideMass]
    · simp [g, hs, ht, outsideMass]
    · simp [g, hs, ht, hw]
  simp_rw [hg]
  rw [prod_mul_distrib]
  simp [Finset.prod_ite_mem_eq]

/-- The mean avoidance estimate is exactly unbiased. -/
theorem expected_meanAvoid (w : Ω → ℝ) (hw : ∑ z, w z = 1)
    (U : Finset I) (m : ℕ) (hm : m ≤ U.card) (A : Finset Ω) :
    expectation w (meanAvoid U m A) = outsideMass w A ^ m := by
  unfold meanAvoid
  rw [expectation_div, expectation_sum]
  have hh : ∀ S ∈ U.powersetCard m, expectation w (avoid A S) = outsideMass w A ^ m := by
    intro S hS
    rw [expectation_avoid w hw, (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl hh]
  have hc : (U.card.choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hm))
  simp only [sum_const, card_powersetCard, nsmul_eq_mul]
  field_simp <;> ring

/-- The disjoint statistic estimates the product of means, even when the two cuts overlap. -/
theorem expected_disjointAvoid (w : Ω → ℝ) (hw : ∑ z, w z = 1)
    (U : Finset I) (m k : ℕ) (hmk : m+k ≤ U.card) (A B : Finset Ω) :
    expectation w (disjointAvoid U m k A B) = outsideMass w A ^ m * outsideMass w B ^ k := by
  have hm : m ≤ U.card := by omega
  have hk : k ≤ U.card-m := by omega
  have hm0 : (U.card.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hm))
  have hk0 : ((U.card-m).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hk))
  unfold disjointAvoid
  rw [expectation_div, expectation_sum]
  have hout : ∀ S ∈ U.powersetCard m,
      expectation w (fun x => ∑ T ∈ (U \ S).powersetCard k, avoid A S x * avoid B T x) =
      ((U.card-m).choose k : ℝ) * (outsideMass w A ^ m * outsideMass w B ^ k) := by
    intro S hS
    rcases mem_powersetCard.mp hS with ⟨hSU, hSm⟩
    rw [expectation_sum]
    have hin : ∀ T ∈ (U \ S).powersetCard k,
        expectation w (fun x => avoid A S x * avoid B T x) =
        outsideMass w A ^ m * outsideMass w B ^ k := by
      intro T hT
      rcases mem_powersetCard.mp hT with ⟨hTU, hTk⟩
      have hd : Disjoint S T := disjoint_of_subset_right hTU disjoint_sdiff_self_right
      rw [expectation_disjoint_product w hw A B S T hd, hSm, hTk]
    rw [sum_congr rfl hin]
    simp [card_sdiff_of_subset hSU, hSm]
  rw [sum_congr rfl hout]
  simp only [sum_const, card_powersetCard, nsmul_eq_mul]
  field_simp <;> ring

end UnconditionalPD
