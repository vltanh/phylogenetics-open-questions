module

public import SweepTracts.TreeDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [DecidableEq I]

theorem overlap_nonneg (E F : Finset (I × I)) : 0 ≤ overlap E F := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem triangle_card (i j k : I) (h : distinct i j k) :
    (triangle i j k).card = 3 := by
  simp [triangle, h.1, h.2.2]

theorem triangle_overlap (E : Finset (I × I)) (a b c : I) (h : distinct a b c) :
    overlap E (triangle a b c) ≤ (E.card:ℝ) := by
  unfold overlap
  refine le_trans (Finset.sum_le_card_nsmul _ _ (1:ℝ) fun e _ => ?_) (by simp)
  rw [Finset.sum_boole]
  norm_cast
  rw [Finset.card_le_one]
  intro u hu v hv
  simp only [Finset.mem_filter, triangle, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases h with ⟨h₁,h₂,h₃⟩
  rcases hu with ⟨(rfl | rfl | rfl), h⟩ <;>
    rcases hv with ⟨(rfl | rfl | rfl), h'⟩ <;> first | rfl | (simp only at h h'; grind)

theorem single_overlap (i j k l : I) :
    overlap {(i,j)} {(k,l)} ≤ 1 := by
  simp only [overlap, Finset.sum_singleton]
  split <;> norm_num

variable [DecidableEq A]

omit [DecidableEq I] in
theorem continued_nonneg (E F : Finset (I × I)) (x y : I → A) :
    0 ≤ continued E F x y := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    unfold agreement
    split <;> norm_num

theorem overlap_children (E F : Finset (I × I)) (x y : I → A) (j : A → I)
    (hj : Function.Injective j) :
    overlap (E.image (fun e => (j (x e.1),j (x e.2))))
      (F.image (fun f => (j (y f.1),j (y f.2)))) ≤ continued E F x y := by
  unfold overlap continued
  refine le_trans (Finset.sum_image_le_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split <;> norm_num) ?_
  refine Finset.sum_le_sum fun e _ => ?_
  refine le_trans (Finset.sum_image_le_of_nonneg fun _ _ => by split <;> norm_num) ?_
  simp only [hj.eq_iff, agreement]
  exact le_rfl

theorem triangle_children (i j k i' j' k' : I) (x y : I → A) (f : A → I)
    (hf : Function.Injective f) :
    overlap (triangle (f (x i)) (f (x j)) (f (x k)))
      (triangle (f (y i')) (f (y j')) (f (y k'))) ≤
      continued (triangle i j k) (triangle i' j' k') x y := by
  simpa [triangle] using overlap_children (triangle i j k) (triangle i' j' k') x y f hf

omit [DecidableEq I] in
theorem distinct_map {J : Type*} (j : J → I) (hj : Function.Injective j) (a b c : J)
    (h : distinct a b c) : distinct (j a) (j b) (j c) := by
  exact ⟨hj.ne h.1, hj.ne h.2.1, hj.ne h.2.2⟩

variable [Fintype A]

omit [DecidableEq A] in
theorem triangle_legal (w : I → A → ℝ) (i j k : I) (h : distinct i j k)
    (hi : ∀ a, w i a = uniformCell A) (hj : ∀ a, w j a = uniformCell A)
    (hk : ∀ a, w k a = uniformCell A) :
    legal w (triangle i j k) := by
  intro e he
  simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨h.1, hi, hj⟩
  · exact ⟨h.2.1, hi, hk⟩
  · exact ⟨h.2.2, hj, hk⟩

end SweepTracts
