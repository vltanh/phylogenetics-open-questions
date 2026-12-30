module

public import SweepTracts.GridDefs
public import SweepTracts.Entrance

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
variable (w : I → A → ℝ) (r t : List (A → I)) (a b : A) (δ : ℝ)

theorem visits_step (n : ℕ) (x : I → A) (f : Finset (A × A) → ℝ) :
    mean (visits w r t a b δ (n+1) x) f =
      future w (fun y => mean (visits w r t a b δ n y)
        (fun E => f (insert (entry r t a b x) E))) δ x := by
  simp only [mean, visits, future, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [mul_ite, ite_mul, mul_assoc]

theorem visits_support (n : ℕ) (x : I → A) (E : Finset (A × A))
    (h : visits w r t a b δ n x E ≠ 0) : entry r t a b x ∈ E := by
  by_contra hh
  cases n with
  | zero =>
    by_cases he : {entry r t a b x} = E
    · exact hh (he ▸ Finset.mem_singleton_self _)
    · simp [visits, he] at h
  | succ n =>
    have he (F) : insert (entry r t a b x) F ≠ E := fun e => hh (e ▸ Finset.mem_insert_self ..)
    simp [visits, he, future] at h

theorem visits_mass (hw : ∀ i, ∑ c, w i c = 1) (n : ℕ) (x : I → A) :
    ∑ E, visits w r t a b δ n x E = 1 := by
  induction n generalizing x with
  | zero => simp [visits]
  | succ n ih =>
    have he := visits_step w r t a b δ n x (fun _ => 1)
    simpa [mean, future, ih, reset_mass w hw] using he

theorem visits_nonneg (hw : ∀ i c, 0 ≤ w i c) (hδ : 0 ≤ δ)
    (n : ℕ) (x : I → A) (E : Finset (A × A)) :
    0 ≤ visits w r t a b δ n x E := by
  induction n generalizing x E with
  | zero => simp only [visits]; split <;> norm_num
  | succ n ih =>
    rw [visits]
    exact Finset.sum_nonneg fun y _ => mul_nonneg
      ((reset_reversible w hw δ hδ).2.1 _ _) (Finset.sum_nonneg fun F _ =>
        mul_nonneg (ih _ _) (by split <;> norm_num))

/-- `lem:grid` Expected number of distinct entrance pairs on a grid. -/
theorem visits_bound (hw : ∀ i c, 0 ≤ w i c) (hw' : ∀ i, ∑ c, w i c = 1) (hδ : 0 ≤ δ)
    (n : ℕ) (x : I → A) :
    mean (visits w r t a b δ n x) (fun E => (E.card:ℝ)) ≤
      1 + (r.length + (t.length:ℝ)) * (n * δ) := by
  induction n generalizing x with
  | zero => simp [mean, visits, ite_mul]
  | succ n ih =>
    rw [visits_step]
    let m := 1 + (r.length + (t.length:ℝ)) * (n * δ)
    let e := entry r t a b
    have hm (y) :
        mean (visits w r t a b δ n y) (fun E => ((insert (e x) E).card:ℝ)) ≤
          m + switches (e x) (e y) := by
      have hu := visits_mass w r t a b δ hw' n y
      have hz : ∑ E, visits w r t a b δ n y E * switches (e x) (e y) =
          switches (e x) (e y) := by rw [← Finset.sum_mul, hu, one_mul]
      refine le_trans ?_ (add_le_add (ih y) hz.le)
      simp only [mean, ← Finset.sum_add_distrib, ← mul_add]
      refine Finset.sum_le_sum fun E _ => ?_
      by_cases h : visits w r t a b δ n y E = 0
      · simp [h]
      apply mul_le_mul_of_nonneg_left _ (visits_nonneg w r t a b δ hw hδ n y E)
      unfold switches
      split
      next he => simp [he, Finset.card_insert_of_mem (show e y ∈ E from
        visits_support w r t a b δ n y E h)]
      next => exact_mod_cast Finset.card_insert_le (e x) E
    refine le_trans (b := future w (fun y => m + switches (e x) (e y)) δ x) ?_ ?_
    · exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hm y)
        ((reset_reversible w hw δ hδ).2.1 _ _)
    · unfold future
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, reset_mass w hw', one_mul]
      have hs := switch_probability w hw hw' δ hδ r t a b x
      change m + future w (fun y => switches (e x) (e y)) δ x ≤ _
      unfold e m
      push_cast
      linarith only [hs]

end SweepTracts
