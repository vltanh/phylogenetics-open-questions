module

public import SweepTracts.Visits

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

theorem future_ignore (w : I → A → ℝ) (hw : ∀ i, ∑ c, w i c = 1) (δ : ℝ)
    (x : I → A) (i : I) (c : A) (f : (I → A) → ℝ)
    (hf : ∀ y d, f (Function.update y i d) = f y) :
    future w f δ (Function.update x i c) = future w f δ x := by
  have h := retained_total w hw δ
  have he (j) (hji : j ≠ i) :
      retained w δ x j = retained w δ (Function.update x i c) j := by
    ext d
    simp [retained, Function.update_of_ne hji]
  have hmean := mean_replace _ _ i (h x i) he f
  simp only [hf, ← Finset.sum_mul, h, one_mul] at hmean
  exact hmean

theorem fixed_rows (w : I → A → ℝ) (hw : ∀ i, ∑ c, w i c = 1) (δ : ℝ)
    (x : I → A) (T : Finset I) (f : (I → A) → ℝ)
    (hf : ∀ i ∈ T, ∀ y c, f (Function.update y i c) = f y) :
    future w (fun y => f y * if ∀ i ∈ T, y i = x i then 1 else 0) δ x =
      future w f δ x * ∏ i ∈ T, retained w δ x i (x i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    let g (y : I → A) := f y * if ∀ j ∈ T, y j = x j then 1 else 0
    have h (y : I → A) :
        f y * (if ∀ j ∈ insert i T, y j = x j then (1:ℝ) else 0) =
          g y * if y i = x i then 1 else 0 := by
      by_cases he : y i = x i <;> simp [g, he]
    have hig (y : I → A) (a : A) : g (Function.update y i a) = g y := by
      have he : (∀ j ∈ T, Function.update y i a j = x j) ↔ ∀ j ∈ T, y j = x j := by
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
      simp only [g, he, hf i (Finset.mem_insert_self ..)]
    simp_rw [h]
    have hT : future w g δ x = future w f δ x * ∏ j ∈ T, retained w δ x j (x j) :=
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, mul_comm (retained ..), ← mul_assoc, ← hT]
    let v := retained w δ x
    change mean (productLaw v) _ = _
    rw [mean_update v i (retained_total w hw δ x _)]
    simp [hig, mul_ite, mean, ← mul_assoc]
    change _ = (∑ y, productLaw v y * g y) * v i (x i)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

omit [Fintype I] [Fintype A] [DecidableEq A] in
theorem trace_support (x : I → A) (s : List (A → I)) (a : A) (i : I)
    (hi : i ∈ traceRows x s a) : ∃ j ∈ s, ∃ c, i = j c := by
  induction s generalizing a with
  | nil => simp [traceRows] at hi
  | cons j s ih =>
    rw [traceRows, Finset.mem_insert] at hi
    rcases hi with h | h
    · exact ⟨j, List.mem_cons_self, a, h⟩
    · obtain ⟨k,hk,c,he⟩ := ih _ h
      exact ⟨k,List.mem_cons_of_mem _ hk,c,he⟩

omit [Fintype I] [Fintype A] [DecidableEq A] in
private theorem ignore_step (x : I → A) (r : List (A → I)) (a : A)
    (i : I) (c : A) (hi : ∀ j ∈ r, ∀ b, i ≠ j b) :
    ancestor (Function.update x i c) r a = ancestor x r a := by
  refine trace_preserve x _ r a fun k hk => Function.update_of_ne ?_ _ _
  obtain ⟨j,hj,b,rfl⟩ := trace_support x r a k hk
  exact (hi j hj b).symm

theorem visits_ignore (w : I → A → ℝ) (hw : ∀ i, ∑ c, w i c = 1) (δ : ℝ)
    (r t : List (A → I)) (a b : A) (n : ℕ) (x : I → A) (E : Finset (A × A))
    (i : I) (c : A) (hi : ∀ j ∈ r ++ t, ∀ d, i ≠ j d) :
    visits w r t a b δ n (Function.update x i c) E = visits w r t a b δ n x E := by
  have he (y d) : entry r t a b (Function.update y i d) = entry r t a b y := by
    unfold entry
    rw [ignore_step y r a i d (fun j hj => hi j (List.mem_append_left _ hj)),
      ignore_step y t b i d (fun j hj => hi j (List.mem_append_right _ hj))]
  induction n generalizing x E c with
  | zero => simp [visits, he]
  | succ n ih =>
    rw [visits, visits, he]
    apply future_ignore _ hw
    intro y d
    simp_rw [ih]

end SweepTracts
