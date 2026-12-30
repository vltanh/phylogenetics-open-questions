module

public import Bicomb.SignedLaw

@[expose] public noncomputable section

namespace Bicomb.Lift

open scoped Classical

variable {w : ℕ → ℕ → ℝ} {p q : Law} {x a b c : Labels} {t u : Hierarchy}

/-- Empty allocations suppress the root. -/
def route (w : ℕ → ℕ → ℝ) (p q : Law) : Law := fun x h =>
  branch w p q x h + w x.card 0 * unit q * p x h + w 0 x.card * unit p * q x h

theorem cut_route (w : ℕ → ℕ → ℝ) (p q : Law) (hd : Disjoint x c) (t : Hierarchy) :
    cut (route w p q) c x t =
      cut (branch w p q) c x t + w (x.card+c.card) 0 * unit q * cut p c x t +
      w 0 (x.card+c.card) * unit p * cut q c x t := by
  simp only [cut,route,Finset.card_union_of_disjoint hd,Finset.sum_add_distrib,Finset.mul_sum]

theorem route_tip (hw : Allocation w) (hp : Tilt p) (hq : Tilt q)
    (ht : Binary x t) {i : ℕ} (hi : i ∉ x) :
    cut (route w p q) {i} x t = route w p q x t := by
  have hd := Finset.disjoint_singleton_right.mpr hi
  rw [cut_route w p q hd,hp.tip ht hi,hq.tip ht hi,route,
    hw.down x.card 0,hw.down 0 x.card,Finset.card_singleton]
  cases ht with
  | leaf j =>
    rw [cut_branch_tip w p q j hd,branch_tip,Finset.card_singleton,hp.unit_leaf,hq.unit_leaf,
      hp.total_eq (Finset.singleton_nonempty i), hq.total_eq (Finset.singleton_nonempty i)]
    simp only [Finset.card_singleton]
    ring
  | @node a b t u ht hu hab =>
    obtain ⟨ha,hb⟩ := Finset.disjoint_union_left.mp hd
    have ia := Finset.disjoint_singleton_right.mp ha
    have ib := Finset.disjoint_singleton_right.mp hb
    rw [cut_branch w p q ht hu hab hd,branch_node w p q ht hu hab,
      hp.tip ht ia,hq.tip ht ia,hp.tip hu ib,hq.tip hu ib,Finset.card_singleton,
      hp.total_eq (Finset.singleton_nonempty i), hq.total_eq (Finset.singleton_nonempty i),
      Finset.card_union_of_disjoint hab]
    linear_combination -(p a t * q b u) * hw.down a.card b.card -
      (p b u * q a t) * hw.down b.card a.card

private theorem abs_term {u v r U V R : ℝ} (hu : |u| ≤ U) (hv : |v| ≤ V)
    (hr : |r| ≤ R) : |u * v * r| ≤ U * V * R := by
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)) hr
    (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hu) ((abs_nonneg _).trans hv))

theorem tilt_route (hw : Allocation w) (hp : Tilt p) (hq : Tilt q) : Tilt (route w p q) := by
  refine ⟨fun x t h => ?_,fun x hx t σ => ?_,fun {_ _} ht {_} hi => route_tip hw hp hq ht hi,?_⟩
  · simp [route,branch,h,hp.vanishes _ _ h,hq.vanishes _ _ h]
  · rw [route,route,branch_exchangeable w p q hp.exch hq.exch _ hx,
      Finset.card_image_of_injective _ σ.injective,hp.exch x hx,hq.exch x hx]
  obtain ⟨M,hM,hm⟩ := hw.bound
  obtain ⟨P,hP,h⟩ := hp.bound
  obtain ⟨Q,hQ,g⟩ := hq.bound
  refine ⟨4*M*P*Q,by positivity,?_⟩
  intro x t ht
  have hp₁ : |unit p| ≤ P := by simpa [unit,leaf_mass yule_probability] using h (Binary.leaf 0)
  have hq₁ : |unit q| ≤ Q := by simpa [unit,leaf_mass yule_probability] using g (Binary.leaf 0)
  have hβ (i j : ℕ) : |w i j| ≤ M :=
    (hm i j).trans (mul_le_of_le_one_right hM (beta_bound _ _))
  have ha := abs_term (hβ x.card 0) hq₁ (h ht)
  have hb := abs_term (hβ 0 x.card) hp₁ (g ht)
  have hc : |branch w p q x t| ≤ 2*M*P*Q*yuleLaw x t := by
    cases ht with
    | leaf i =>
      rw [branch_tip,abs_zero,leaf_mass yule_probability]
      positivity
    | @node a b t u hl hr hd =>
      have h₁ (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
          |w i j| ≤ M * GroupElimination.split GroupElimination.yule i j :=
        (hm i j).trans (mul_le_mul_of_nonneg_left (beta_split hi hj) hM)
      have h₂ := abs_term (h₁ _ _ (positive_size hl) (positive_size hr)) (h hl) (g hr)
      have h₃ := abs_term (h₁ _ _ (positive_size hr) (positive_size hl)) (h hr) (g hl)
      rw [GroupElimination.split_flip] at h₃
      rw [branch_node w p q hl hr hd,yule_kernel hl hr hd]
      exact (abs_add_le _ _).trans ((add_le_add h₂ h₃).trans (le_of_eq (by ring)))
  unfold route
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add hc ha)) hb).trans
    (le_of_eq (by ring))

end Bicomb.Lift
