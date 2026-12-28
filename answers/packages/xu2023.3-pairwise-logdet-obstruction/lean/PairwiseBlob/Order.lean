module

public import PairwiseBlob.Criterion
public import PairwiseBlob.OrderDefs

@[expose] public section

namespace PairwiseBlob

variable {k f g a b c d : ℝ} {i j m n : Fin 4}

private theorem ordered_product (h : distinct i j m n) :
    triangleReduced k f g a b c d (slot i j) * triangleReduced k f g a b c d (slot m n) =
      if i.val+j.val = 3 then a*b*c*d*k else a*b*c*d*(f*g) := by
  have check : ∀ i j m n, distinct i j m n →
      (i.val+j.val = 3 ∧ ((slot i j = 2 ∧ slot m n = 3) ∨ (slot i j = 3 ∧ slot m n = 2))) ∨
      (i.val+j.val ≠ 3 ∧ ((slot i j = 0 ∧ slot m n = 5) ∨ (slot i j = 5 ∧ slot m n = 0) ∨
        (slot i j = 1 ∧ slot m n = 4) ∨ (slot i j = 4 ∧ slot m n = 1))) := by
    unfold distinct
    decide +kernel
  rcases check _ _ _ _ h with ⟨hi, ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩ |
      ⟨hi, ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩ <;>
    simp [hi, h₁, h₂, triangleReduced] <;> ring

private theorem ordered_products (h : distinct i j m n) :
    let p := products (rearrange (triangleReduced k f g a b c d) i j m n)
    p 0 = (if i.val+j.val = 3 then a*b*c*d*k else a*b*c*d*(f*g)) ∧
    p 1 = (if i.val+m.val = 3 then a*b*c*d*k else a*b*c*d*(f*g)) ∧
    p 2 = (if i.val+n.val = 3 then a*b*c*d*k else a*b*c*d*(f*g)) := by
  have ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exact ⟨ordered_product h,
    ordered_product (i := i) (j := m) (m := j) (n := n) ⟨h₂,h₁,h₃,h₄.symm,h₆,h₅⟩,
    ordered_product (i := i) (j := n) (m := j) (n := m) ⟨h₃,h₁,h₂,h₅.symm,h₆.symm,h₄⟩⟩

private theorem matching_order (h : distinct i j m n) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d)
    (fit : cycleFit (rearrange (triangleReduced k f g a b c d) i j m n)) :
    i.val+n.val = 3 ∧ k < f*g := by
  obtain ⟨x,y,z,w,γ,A,B,C,D,⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hz,_⟩,⟨hw,_⟩,⟨hγ,hγ'⟩,
    ⟨hA,_⟩,⟨hB,_⟩,⟨hC,_⟩,⟨hD,_⟩,he⟩ := fit
  have hx₂ := sub_pos.mpr ((sq_lt_one_iff₀ hx.le).mpr hx')
  have hy₂ := sub_pos.mpr ((sq_lt_one_iff₀ hy.le).mpr hy')
  have hg := sub_pos.mpr hγ'
  obtain ⟨h₀,h₁⟩ := cycle_product_gaps x y z w γ A B C D
  have e₀ : 0 < A*B*C*D*(1-γ)*x*w*(1-y^2) := by positivity
  have e₁ : 0 < A*B*C*D*γ*y*z*(1-x^2) := by positivity
  rw [← h₀, he] at e₀
  rw [← h₁, he] at e₁
  obtain ⟨h₂,h₃,h₄⟩ := ordered_products (k := k) (f := f) (g := g) (a := a) (b := b)
    (c := c) (d := d) h
  rw [h₂, h₄] at e₀
  rw [h₃, h₄] at e₁
  have ho : i.val+n.val = 3 := by
    by_contra hn
    rw [ite_eq_right hn] at e₀ e₁
    by_cases hj : i.val+j.val = 3
    · have hm : i.val+m.val ≠ 3 := fun eq =>
        h.2.2.2.1 (Fin.ext (by omega))
      simp [hm] at e₁
    simp [hj] at e₀
  have hj : i.val+j.val ≠ 3 := fun eq => h.2.2.2.2.1 (Fin.ext (by omega))
  rw [ite_eq_left ho, ite_eq_right hj] at e₀
  exact ⟨ho, (mul_lt_mul_iff_of_pos_left (show 0 < a*b*c*d by positivity)).mp
    (sub_pos.mp e₀)⟩

theorem all_order_fourth_gap {x y z w γ A B C D : ℝ}
    (h : distinct i j m n) (ho : i.val+n.val = 3)
    (he : cycleKernel x y z w γ A B C D = rearrange (triangleReduced k f g a b c d) i j m n) :
    cycleFourth x y z w γ A B C D - triangleFourth k a b c d = 2*a*b*c*d*(f*g-k) := by
  have hh := fourth_identity x y z w γ A B C D
  have hj : i.val+j.val ≠ 3 := fun eq => h.2.2.2.2.1 (Fin.ext (by omega))
  have hm : i.val+m.val ≠ 3 := fun eq => h.2.2.2.2.2 (Fin.ext (by omega))
  obtain ⟨h₂,h₃,h₄⟩ := ordered_products (k := k) (f := f) (g := g) (a := a) (b := b)
    (c := c) (d := d) h
  dsimp only at hh
  rw [hh, he, h₂, h₃, h₄, ite_eq_left ho, ite_eq_right hj, ite_eq_right hm]
  unfold triangleFourth
  ring


set_option synthInstance.maxSize 512 in
private theorem opposite_forms (h : distinct i j m n) (ho : i.val+n.val = 3)
    (u : ℝ) (hu : 0 < u) (he : u^2*k = f*g) :
    rearrange (triangleReduced k f g a b c d) i j m n =
    if i = 0 ∨ i = 3 then
      triangleReduced k (if j = 1 then f else g) (if m = 1 then f else g)
        (if i = 0 then a else d) (if j = 1 then b else c)
        (if m = 1 then b else c) (if n = 0 then a else d)
    else
      triangleReduced 1 u u (if i = 1 then b*f/u else c*g/u)
        (if j = 0 then a else d) (if m = 0 then a else d)
        (if n = 1 then b*f/u else c*g/u) := by
  have check : ∀ i j m n, distinct i j m n → i.val+n.val = 3 →
      (i = 0 ∧ j = 1 ∧ m = 2 ∧ n = 3) ∨ (i = 0 ∧ j = 2 ∧ m = 1 ∧ n = 3) ∨
      (i = 3 ∧ j = 1 ∧ m = 2 ∧ n = 0) ∨ (i = 3 ∧ j = 2 ∧ m = 1 ∧ n = 0) ∨
      (i = 1 ∧ j = 0 ∧ m = 3 ∧ n = 2) ∨ (i = 1 ∧ j = 3 ∧ m = 0 ∧ n = 2) ∨
      (i = 2 ∧ j = 0 ∧ m = 3 ∧ n = 1) ∨ (i = 2 ∧ j = 3 ∧ m = 0 ∧ n = 1) := by
    unfold distinct
    decide +kernel
  have eq : b*f/u*(c*g/u) = b*c*k := by
    field_simp
    linear_combination -b*c * he
  have eq' : c*g/u*(b*f/u) = b*c*k := (mul_comm _ _).trans eq
  rcases check _ _ _ _ h ho with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals
    funext t
    fin_cases t <;> norm_num [rearrange, slot, triangleReduced, eq, eq'] <;>
      field_simp <;> ring_nf <;> simp

theorem order_criterion (h : distinct i j m n) (hk : 0 < k)
    (hf : interior f) (hg : interior g) (ha : interior a) (hb : interior b)
    (hc : interior c) (hd : interior d) :
    cycleFit (rearrange (triangleReduced k f g a b c d) i j m n) ↔
      orderCriterion k f g a b c d i j m n := by
  by_cases hh : i.val+n.val = 3 ∧ k < f*g
  · obtain ⟨ho,hF⟩ := hh
    let u := shapeU k (f*g)
    obtain ⟨hu,_,_,he,_,_⟩ := shape_parameters k (f*g) hk hF
    rw [opposite_forms h ho u hu he]
    simp only [orderCriterion, ho, hF, true_and]
    by_cases hi : i = 0 ∨ i = 3
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact fixed_criterion hk (by split; exact hf.1; exact hg.1)
        (by split; exact hf.1; exact hg.1) (by split; exact ha.1; exact hd.1)
        (by split; exact hb.1; exact hc.1) (by split; exact hb.1; exact hc.1)
        (by split; exact ha; exact hd)
    rw [ite_eq_right hi, ite_eq_right hi]
    have hu' : 1 < u := by
      have h' : 1 < u^2 := (mul_lt_mul_iff_of_pos_right hk).mp (by rw [he, one_mul]; exact hF)
      exact (one_lt_sq_iff₀ (show 0 ≤ u from hu.le)).mp h'
    have small {x y : ℝ} (hx : interior x) (hy : interior y) : interior (x*y/u) :=
      ⟨div_pos (mul_pos hx.1 hy.1) hu, (div_lt_one hu).mpr
        ((mul_lt_of_lt_one_right hx.1 hy.2).trans (hx.2.trans hu'))⟩
    exact fixed_criterion one_pos hu hu (by split; exact (small hb hf).1; exact (small hc hg).1)
      (by split; exact ha.1; exact hd.1) (by split; exact ha.1; exact hd.1)
      (by split; exact (small hb hf); exact (small hc hg))
  exact iff_of_false (fun he => hh (matching_order h ha.1 hb.1 hc.1 hd.1 he))
    (fun he => hh ⟨he.1, he.2.1⟩)


set_option maxHeartbeats 1500000 in
theorem fixed_examples :
    hasMatch (1/196) (5/14) (5/14) (1/20) (1/2) (1/2) (4/5) ∧
    (∀ t : ℝ, interior t → 1 < (4/5) / ((1/7)*t*5)) ∧
    ∀ i j m n, distinct i j m n →
      ¬cycleFit (rearrange
        (triangleReduced (1/196) (5/14) (5/14) (1/20) (1/2) (1/2) (19/20)) i j m n) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fixed_criterion (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [interior])]
    norm_num [fixedCriterion, barrier, score]
  · intro t ht
    exact (one_lt_div (show 0 < (1/7)*t*5 from by have := ht.1; positivity)).mpr
      (by linarith [ht.2])
  intro i j m n h
  rw [order_criterion h (by norm_num) (by norm_num [interior]) (by norm_num [interior])
    (by norm_num [interior]) (by norm_num [interior]) (by norm_num [interior]) (by norm_num [interior])]
  have h₁ : ¬(i = 0 ∧ n = 0) := fun he => h.2.2.1 (he.1.trans he.2.symm)
  have h₂ : ¬(j = 0 ∧ m = 0) := fun he => h.2.2.2.1 (he.1.trans he.2.symm)
  have h₃ : shapeU (1/196) (5/14*(5/14)) = 5 := by
    norm_num [shapeU]
  simp only [orderCriterion, h₃, ite_self]
  split_ifs <;> first | solve_by_elim [False.elim, And.intro] | norm_num [fixedCriterion, barrier, score]

end PairwiseBlob
