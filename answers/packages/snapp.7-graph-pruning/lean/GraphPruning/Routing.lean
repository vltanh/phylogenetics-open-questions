module

public import GraphPruning.Generator
public import GraphPruning.MomentDefs

@[expose] public noncomputable section

namespace GraphPruning.Proof
open Finset

theorem count_total (m : ℕ) (x : ℝ) :
    (∑ k ∈ range (m+1), (m.choose k : ℝ) * block k (m-k) x) = 1 := by
  unfold block
  simp_rw [mul_comm ((m.choose _ : ℕ) : ℝ)]
  rw [← add_pow, add_sub_cancel, one_pow]

theorem all_counts {D : Type*} [Fintype D] [DecidableEq D] (n : D → ℕ) (x : D → ℝ) :
    (∑ k : (i : D) → Fin (n i+1), ∏ i,
      ((n i).choose (k i) : ℝ) * block (k i) (n i-k i) (x i)) = 1 := by
  rw [← Fintype.prod_sum (κ := fun i => Fin (n i+1))
    (fun i k => ((n i).choose k : ℝ) * block k (n i-k) (x i))]
  apply prod_eq_one
  intro i _
  simpa only [← Fin.sum_univ_eq_sum_range] using count_total (n i) (x i)

theorem pulse_labels {L I J : Type*} [Fintype L] [DecidableEq L] [Fintype J]
    (w : I → J → ℝ) (hw : ∀ i, ∑ j, w i j = 1)
    (pop : L → I) (b : L → Bool) (x : J → ℝ) :
    (∏ a, bern (∑ j, w (pop a) j * x j) (b a)) =
      ∑ f : L → J, (∏ a, w (pop a) (f a)) * ∏ a, bern (x (f a)) (b a) := by
  have e (i : I) (v : Bool) : bern (∑ j, w i j * x j) v =
      ∑ j, w i j * bern (x j) v := by
    cases v
    · simp only [bern, Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one,
        sum_sub_distrib, hw]
    · rfl
  simp_rw [e]
  rw [Fintype.prod_sum (κ := fun _ => J) (fun a j => w (pop a) j * bern (x j) (b a))]
  simp_rw [prod_mul_distrib]

theorem pulse_order {L I J : Type*} [Fintype L] [Fintype J] [DecidableEq L]
    (w : I → J → ℝ) (hw : ∀ i j, 0 ≤ w i j) (pop : L → I)
    (v p : (L → J) → ℝ) (hv : ∀ f, 0 ≤ v f ∧ v f ≤ p f) :
    0 ≤ (∑ f : L → J, (∏ a, w (pop a) (f a)) * v f) ∧
    (∑ f : L → J, (∏ a, w (pop a) (f a)) * v f) ≤
      ∑ f : L → J, (∏ a, w (pop a) (f a)) * p f := by
  have nn (f : L → J) : 0 ≤ ∏ a, w (pop a) (f a) :=
    prod_nonneg fun _ _ => hw _ _
  exact ⟨sum_nonneg fun f _ => mul_nonneg (nn f) (hv f).1,
    sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hv f).2 (nn f)⟩

end GraphPruning.Proof
