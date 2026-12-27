module

public import LinkedNetwork.Grid
public import LinkedNetwork.Regions

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

variable {n b v r : ℕ} {a c : ℝ} {R : Rectangle n b v}

lemma mesh_pos (r : ℕ) : 0 < mesh r := by unfold mesh; positivity

lemma node_bound (j : Fin (r+1)) : (nextNode j : ℝ) - node j = mesh r := by
  simp [nextNode,node,mesh,← sub_div]

lemma index_exists (r : ℕ) (t : Fraction) :
    ∃ j : Fin (r+1), (node j : ℝ) ≤ t ∧ (t:ℝ) ≤ nextNode j := by
  let y := (t:ℝ) * (r+1:ℝ)
  have hy : 0 ≤ y := mul_nonneg t.property.1 (by positivity)
  have hz : y ≤ (r+1:ℝ) := mul_le_of_le_one_left (by positivity) t.property.2
  let k := min r ⌊y⌋₊
  have e : 0 < (r+1:ℝ) := by positivity
  refine ⟨⟨k,Nat.lt_succ_of_le (min_le_left ..)⟩,(div_le_iff₀ e).mpr ?_,(le_div_iff₀ e).mpr ?_⟩
  · exact le_trans (Nat.cast_le.mpr (min_le_right ..)) (Nat.floor_le hy)
  · by_cases h : r ≤ ⌊y⌋₊
    · simpa only [k,min_eq_left h] using hz
    · simpa only [k,min_eq_right (le_of_not_ge h)] using (Nat.lt_floor_add_one y).le

lemma blend_mono (h : a ≤ c) {s t : Fraction} (e : (s:ℝ) ≤ t) :
    blend a c s ≤ blend a c t :=
  add_le_add_right (mul_le_mul_of_nonneg_right e (sub_nonneg.mpr h)) _

lemma blend_limits (h : a ≤ c) (s : Fraction) : a ≤ blend a c s ∧ blend a c s ≤ c := by
  unfold blend
  exact ⟨le_add_of_nonneg_right (mul_nonneg s.property.1 (sub_nonneg.mpr h)),
    by linarith [mul_le_of_le_one_left (sub_nonneg.mpr h) s.property.2]⟩

lemma blend_gap (a c : ℝ) (j : Fin (r+1)) :
    blend a c (nextNode j) - blend a c (node j) = mesh r * (c-a) := by
  unfold blend
  rw [← node_bound j]
  ring

lemma rate_blend (R : Rectangle n b v) (z : Point b v) (e : Event n b) :
    rate R.l.dna e ≤ rate (R.atPoint z).dna e ∧ rate (R.atPoint z).dna e ≤ rate R.u.dna e := by
  rcases e with _ | (⟨i,j⟩ | (⟨i,g⟩ | ⟨i,j⟩))
  · exact blend_limits R.refresh _
  · exact ⟨le_rfl,le_rfl⟩
  · exact blend_limits (R.gap g) _
  · have e := blend_limits R.refresh (z (.inl ()))
    exact ⟨div_le_div_of_nonneg_right e.1 (by norm_num : (0:ℝ) ≤ 4),
      div_le_div_of_nonneg_right e.2 (by norm_num : (0:ℝ) ≤ 4)⟩

lemma bounds (R : Rectangle n b v) (z : Point b v) : enclosed R.l (R.atPoint z) R.u :=
  ⟨rfl,rate_blend _ _,fun i p => blend_limits (R.time i p) _,fun i => blend_limits (R.gamma i) _⟩

lemma rectangle_mono (R : Rectangle n b v) (p z q : Point b v)
    (h : ∀ i, (p i : ℝ) ≤ z i ∧ (z i : ℝ) ≤ q i) :
    enclosed (R.atPoint p) (R.atPoint z) (R.atPoint q) := by
  have a : ∀ i a c, a ≤ c →
      blend a c (p i) ≤ blend a c (z i) ∧ blend a c (z i) ≤ blend a c (q i) :=
    fun i _ _ h' => ⟨blend_mono h' (h i).1,blend_mono h' (h i).2⟩
  refine ⟨rfl,?_,fun i t => a _ _ _ (R.time i t),fun i => a _ _ _ (R.gamma i)⟩
  intro e
  rcases e with _ | (⟨i,j⟩ | (⟨i,g⟩ | ⟨i,j⟩))
  · exact a _ _ _ R.refresh
  · exact ⟨le_rfl,le_rfl⟩
  · exact a _ _ _ (R.gap g)
  · have u := a (.inl ()) _ _ R.refresh
    exact ⟨div_le_div_of_nonneg_right u.1 (by norm_num : (0:ℝ) ≤ 4),
      div_le_div_of_nonneg_right u.2 (by norm_num : (0:ℝ) ≤ 4)⟩

/-- `lem:cover` The explicit product grid covers the continuous parameter rectangle. -/
theorem Proof.grid_cover {n b v : ℕ} (R : Rectangle n b v) (z : Point b v) (r : ℕ) :
    ∃ j : Index b v r, enclosed (R.left j) (R.atPoint z) (R.right j) := by
  choose j h using fun i => index_exists r (z i)
  exact ⟨j,rectangle_mono _ _ _ _ h⟩

lemma right_order (R : Rectangle n b v) (j : Index b v r) : enclosed (R.left j) (R.left j) (R.right j) :=
  rectangle_mono _ _ _ _ (fun i => ⟨le_rfl, sub_nonneg.mp ((mesh_pos r).le.trans_eq
    (node_bound (j i)).symm)⟩)

lemma delta_clock (R : Rectangle n b v) (j : Index b v r) :
    clock (R.right j).dna - clock (R.left j).dna =
      mesh r * (clock R.u.dna - clock R.l.dna) := by
  unfold clock
  rw [← sum_sub_distrib,← sum_sub_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro e _
  rcases e with _ | (⟨i,a⟩ | (⟨i,g⟩ | ⟨i,a⟩))
  · exact blend_gap _ _ (j (.inl ()))
  · simp [rate]
  · exact blend_gap _ _ (j (.inr (.inl g)))
  · simp only [rate,Rectangle.right,Rectangle.left,Rectangle.atPoint,Function.comp_apply]
    rw [← sub_div,← sub_div,blend_gap,mul_div_assoc']

end
end LinkedNetwork
