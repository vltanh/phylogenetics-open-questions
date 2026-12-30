module

public import CalibratedDates.BayesDefs
public import CalibratedDates.Geometric

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

variable {I C : Type*} [Fintype I] [Fintype C]
variable {ρ π : C → ℝ} {a : C → I → ℕ → ℝ}

omit [Fintype I] in
private theorem product_gap {f g : I → ℝ} {δ : ℝ} (hf : InRange f)
    (hg : ∀ i, 0 ≤ g i ∧ f i - g i ∈ Set.Icc 0 δ) (s : Finset I) :
    0 ≤ ∏ i ∈ s, g i ∧ (∏ i ∈ s, g i) ≤ (∏ i ∈ s, f i) ∧
    (∏ i ∈ s, f i) ≤ 1 ∧ (∏ i ∈ s, f i) - (∏ i ∈ s, g i) ≤ s.card*δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨h₀,h₁,h₂,h₃⟩ := ih
    have hga := (hg a).1
    have hfa := (hf a).1
    have he := sub_nonneg.mp (hg a).2.1
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    refine ⟨mul_nonneg hga h₀, mul_le_mul he h₁ h₀ hfa,
      (mul_le_of_le_one_right hfa h₂).trans (hf a).2, ?_⟩
    have hi := mul_le_of_le_one_left (sub_nonneg.mpr h₁) (hf a).2
    have hj := mul_le_of_le_one_right (sub_nonneg.mpr he) (h₁.trans h₂)
    linarith [(hg a).2.2]

theorem likelihood_positive {r : ℝ} {b : I → ℕ → ℝ} (h : ErrorRate r)
    (ha : ∀ i, InRange (b i)) (hv : ∀ i, ∃ k, 0 < b i k) :
    0 < likelihood r b :=
  prod_pos fun i _ => (tilted_positive h (ha i)).mpr (hv i)

theorem likelihood_bounds {r : ℝ} {b : I → ℕ → ℝ} (h : ErrorRate r)
    (ha : ∀ i, InRange (b i)) (m : ℕ) :
    0 ≤ restricted r b m ∧ restricted r b m ≤ likelihood r b ∧ likelihood r b ≤ 1 ∧
    likelihood r b - restricted r b m ≤ Fintype.card I * r^m :=
  product_gap (fun i => tilted_range h (ha i)) (fun i => truncation h (ha i) m) univ

private theorem posterior_change {u v F : C → ℝ} (hv : ∀ x, 0 ≤ v x) (he : ∀ x, v x ≤ u x)
    (hz : 0 < ∑ x, v x) (hf : InRange F) :
    |posterior u F - posterior v F| ≤ ((∑ x, u x) - ∑ x, v x)/(∑ x, u x) := by
  have hu : 0 < ∑ x, u x := hz.trans_le (sum_le_sum fun x _ => he x)
  have h₀ : 0 ≤ posterior v F := div_nonneg
    (sum_nonneg (fun x _ => mul_nonneg (hv x) (hf x).1)) hz.le
  have h₁ : posterior v F ≤ 1 := (div_le_one hz).mpr
    (sum_le_sum fun x _ => mul_le_of_le_one_right (hv x) (hf x).2)
  have hl : (∑ x, v x * F x) ≤ ∑ x, u x * F x :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (he x) (hf x).1
  have hh : (∑ x, u x * F x) - (∑ x, v x * F x) ≤ (∑ x, u x) - ∑ x, v x := by
    rw [← sum_sub_distrib,← sum_sub_distrib]
    exact sum_le_sum fun x _ => by
      rw [← sub_mul]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (he x)) (hf x).2
  have hq : 0 ≤ (∑ x, u x) - ∑ x, v x := sub_nonneg.mpr (sum_le_sum fun x _ => he x)
  have ht : posterior v F * (∑ x, v x) = ∑ x, v x*F x := div_mul_cancel₀ _ hz.ne'
  have ht' : posterior u F * (∑ x, u x) = ∑ x, u x*F x := div_mul_cancel₀ _ hu.ne'
  rw [le_div_iff₀ hu, ← abs_of_pos hu, ← abs_mul, abs_of_pos hu,abs_le]
  constructor
  · linarith [mul_le_of_le_one_left hq h₁]
  · linarith [mul_nonneg h₀ hq]

theorem posterior_bound (hπ : ∀ x, 0 ≤ π x) (hr : ∀ x, ErrorRate (ρ x))
    (ha : ∀ x i, InRange (a x i)) (m : ℕ)
    (hz : 0 < ∑ x, finiteJoint π ρ a m x) {F : C → ℝ} (hf : InRange F) :
    |posterior (joint π ρ a) F - posterior (finiteJoint π ρ a m) F| ≤
      remainder I π ρ m / ∑ x, finiteJoint π ρ a m x := by
  have hb (x : C) := likelihood_bounds (hr x) (ha x) m
  have h₀ (x : C) : 0 ≤ finiteJoint π ρ a m x := mul_nonneg (hπ x) (hb x).1
  have h₁ (x : C) : finiteJoint π ρ a m x ≤ joint π ρ a x :=
    mul_le_mul_of_nonneg_left (hb x).2.1 (hπ x)
  have h₂ := sum_le_sum (s := univ) (fun x _ => h₁ x)
  refine (posterior_change h₀ h₁ hz hf).trans
    (div_le_div₀ ?_ ?_ hz h₂)
  · exact sum_nonneg fun x _ => mul_nonneg (hπ x)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hr x).1.le _))
  · rw [← sum_sub_distrib]
    exact sum_le_sum fun x _ => by
      unfold joint finiteJoint
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (hb x).2.2.2 (hπ x)

end CalibratedDates
