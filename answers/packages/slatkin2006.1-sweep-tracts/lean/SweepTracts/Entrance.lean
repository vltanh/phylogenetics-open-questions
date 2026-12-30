module

public import SweepTracts.Trace
public import SweepTracts.RowPairs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [DecidableEq I] [DecidableEq A]

private theorem switch_bound (s r : List (A → I)) (a b : A) (x y : I → A) :
    switches (entry s r a b x) (entry s r a b y) ≤
      ∑ i ∈ traceRows x s a ∪ traceRows x r b, if x i = y i then (0:ℝ) else 1 := by
  let U := traceRows x s a ∪ traceRows x r b
  by_cases h : ∀ i ∈ U, y i = x i
  · have h₁ := trace_preserve x y s a (fun i hi => h i (Finset.mem_union_left _ hi))
    have h₂ := trace_preserve x y r b (fun i hi => h i (Finset.mem_union_right _ hi))
    simp only [switches, entry, h₁, h₂, ↓reduceIte]
    exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    refine le_trans (b := if x i = y i then (0:ℝ) else 1) ?_ ?_
    · simp [Ne.symm hne, switches]
      split <;> norm_num
    · exact Finset.single_le_sum (f := fun j => if x j = y j then (0:ℝ) else 1)
        (fun _ _ => by split <;> norm_num) hi

/-- `lem:grid` Chance of a change to the entrance pair across a segment. -/
theorem switch_probability [Fintype I] [Fintype A] (w : I → A → ℝ)
    (hw₀ : ∀ i a, 0 ≤ w i a) (hw : ∀ i, ∑ a, w i a = 1) (d : ℝ) (hd : 0 ≤ d)
    (s r : List (A → I)) (a b : A) (x : I → A) :
    future w (fun y => switches (entry s r a b x) (entry s r a b y)) d x ≤
      (s.length + (r.length : ℝ)) * d := by
  let U := traceRows x s a ∪ traceRows x r b
  have hres := (reset_reversible w hw₀ d hd).2.1 x
  have hrow (i : I) : (∑ y, reset w d x y * (if x i = y i then (0:ℝ) else 1)) ≤ d := by
    have h := marginal (retained w d x) (retained_total w hw d x) i
      (fun a => if x i = a then (0:ℝ) else 1)
    change (∑ y, reset w d x y * (if x i = y i then (0:ℝ) else 1)) = _ at h
    rw [h]
    have heq (a' : A) : retained w d x i a' * (if x i = a' then 0 else 1) =
        retained w d x i a' - (if a' = x i then retained w d x i a' else 0) := by
      split <;> simp_all only [eq_comm (a := a'), ↓reduceIte, mul_one, mul_zero, sub_self, sub_zero]
    simp_rw [heq, Finset.sum_sub_distrib, retained_total w hw]
    rw [Fintype.sum_ite_eq']
    simp only [retained, ↓reduceIte]
    linarith [Real.add_one_le_exp (-d), mul_nonneg
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd))) (hw₀ i (x i))]
  refine le_trans (b := ∑ y, reset w d x y *
      ∑ i ∈ U, if x i = y i then (0:ℝ) else 1) ?_ ?_
  · exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (switch_bound s r a b x y) (hres y)
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hU : U.card ≤ s.length + r.length := le_trans (Finset.card_union_le ..)
      (Nat.add_le_add (trace_size ..) (trace_size ..))
    refine le_trans (Finset.sum_le_card_nsmul _ _ d (fun i _ => hrow i)) ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU) hd

theorem visited_size (f : ℕ → A × A) (n : ℕ) :
    ((visited f n).card : ℝ) ≤ 1 + ∑ i ∈ Finset.range n, switches (f i) (f (i+1)) := by
  induction n with
  | zero => simp [visited]
  | succ n ih =>
    have h : visited f (n+1) = insert (f (n+1)) (visited f n) := by
      rw [visited, visited, Finset.range_add_one, Finset.image_insert]
    rw [h, Finset.sum_range_succ, ← add_assoc]
    apply le_trans _ (add_le_add_left ih _)
    unfold switches
    split
    next he =>
      have hm : f (n+1) ∈ visited f n := Finset.mem_image.mpr ⟨n, by simp, he⟩
      simp [Finset.card_insert_of_mem hm]
    next => exact_mod_cast Finset.card_insert_le (f (n+1)) (visited f n)

variable {W : Type*} [Fintype W]

/-- `lem:grid` Expected visits for an arbitrary finite law on a nonuniform grid. -/
theorem visited_mean (w : W → ℝ) (f : W → ℕ → A × A) (δ : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (c : ℝ)
    (hs : ∀ i < n, (∑ j, w j * switches (f j i) (f j (i+1))) ≤ c * δ i) :
    (∑ j, w j * (visited (f j) n).card) ≤ 1 + c * ∑ i ∈ Finset.range n, δ i := by
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (visited_size (f j) n) (hw j)) ?_
  simp_rw [mul_add, mul_one, Finset.mul_sum, Finset.sum_add_distrib, hw₁]
  rw [Finset.sum_comm]
  exact add_le_add_right (Finset.sum_le_sum fun i hi => hs i (Finset.mem_range.mp hi)) _

end SweepTracts
