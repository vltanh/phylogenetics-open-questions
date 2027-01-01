module

public import NNISPRGap.Product

@[expose] public noncomputable section

namespace NNISPRGap

open scoped Classical

theorem reads_word {E I : Type} [Fintype E] {s : E → I → Bool}
    (hs : ∀ e, ∃ i, s e i = true) : reads (word s) := by
  intro z e t u h
  obtain ⟨i, hi⟩ := hs e
  have hsplit (v : Letter) : word s (Function.update z e v) i =
      v + ∑ j ∈ Finset.univ.erase e, if s j i then z j else 0 := by
    rw [word, ← Finset.add_sum_erase _ _ (Finset.mem_univ e), Function.update_self,
      ite_eq_left hi]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  exact add_right_cancel ((hsplit t).symm.trans ((congrFun h i).trans (hsplit u)))

private theorem swap_weight {E : Type} [Fintype E] (a : E → ℝ)
    (z : E → Letter) (i : E) (t : Letter) :
    massAt a z * change (a i) t =
      massAt a (Function.update z i t) * change (a i) (z i) := by
  have hrest :
      (∏ j ∈ Finset.univ.erase i, change (a j) (Function.update z i t j)) =
        ∏ j ∈ Finset.univ.erase i, change (a j) (z j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  unfold massAt
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hrest, Function.update_self,
    mul_right_comm]

theorem resample {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    (i : E) (g : (E → Letter) → ℝ) :
    (∑ z, massAt a z * ∑ t, change (a i) t * g (Function.update z i t)) =
      ∑ z, massAt a z * g z := by
  let swap (p : (E → Letter) × Letter) :=
    (Function.update p.1 i p.2, p.1 i)
  have hinv : Function.Involutive swap := by
    rintro ⟨z, t⟩
    simp [swap]
  calc
    _ = ∑ z, ∑ t, massAt a z * change (a i) t * g z := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (hinv.toPerm swap) _ _ ?_
      rintro ⟨z, t⟩
      exact congrArg (· * g (Function.update z i t)) (swap_weight a z i t)
    _ = _ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, (change_valid (ha i)).1.2, mul_one]

theorem edge_bound {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} (hf : reads f) (x : X) (i : E) :
    site f a x ≤ 1 - a i := by
  let g (z : E → Letter) : ℝ := if f z = x then 1 else 0
  have hbound (z : E → Letter) :
      ∑ t, change (a i) t * g (Function.update z i t) ≤ 1 - a i := by
    by_cases h : ∃ t, f (Function.update z i t) = x
    · obtain ⟨t, ht⟩ := h
      rw [Finset.sum_eq_single t]
      · simpa [g, ht] using (change_valid (ha i)).2 t
      · intro u _ hne
        have hu : f (Function.update z i u) ≠ x :=
          fun he ↦ hne (hf z i (he.trans ht.symm))
        simp [g, hu]
      · simp
    · push Not at h
      simp only [g, ite_eq_right (h _), mul_zero, Finset.sum_const_zero]
      linarith [(ha i).2]
  calc
    site f a x = ∑ z, massAt a z * g z := by simp [site, g, mul_ite]
    _ = _ := (resample ha i g).symm
    _ ≤ ∑ z, massAt a z * (1 - a i) :=
      Finset.sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_left (hbound z) ((assignment_law ha).1 z)
    _ = _ := by rw [← Finset.sum_mul, (assignment_law ha).2, one_mul]

end NNISPRGap
