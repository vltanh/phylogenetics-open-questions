module

public import StarMoments.StarDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

theorem phase_sq (A : Subsets n) : phase A * phase A = 1 := by
  unfold phase
  rw [← mul_pow]
  norm_num

theorem interval_sum (A B : Subsets n) :
    ∑ S, phase S * contains S A * contains B S = if B = A then phase A else 0 := by
  by_cases hsub : A ⊆ B
  · by_cases he : B = A
    · subst B
      rw [Fintype.sum_eq_single A]
      · simp [contains]
      · intro S hne
        by_cases h : A ⊆ S
        · have h' : ¬ S ⊆ A := fun h' => hne (Finset.Subset.antisymm h' h)
          simp [contains,h']
        · simp [contains,h]
    rw [ite_eq_right he]
    obtain ⟨i,hi,hin⟩ := Finset.not_subset.mp
      (show ¬ B ⊆ A from fun h => he (Finset.Subset.antisymm h hsub))
    let F (S : Subsets n) := if i ∈ S then S.erase i else insert i S
    have hm (S) : i ∈ F S ↔ i ∉ S := by simp [F]; split <;> simp_all
    have hinv (S) : F (F S) = S := by
      by_cases h : i ∈ S
      · simp [F,h,Finset.insert_erase h]
      · simp [F,h,Finset.erase_insert h]
    have hflip (S) : phase (F S) = -phase S := by
      unfold phase
      by_cases h : i ∈ S
      · simp only [F,ite_eq_left h]
        conv => rhs; rw [← Finset.card_erase_add_one h,pow_succ]
        ring
      · rw [show F S = insert i S by simp [F,h],Finset.card_insert_of_notMem h,pow_succ]
        ring
    have hleft (S) : A ⊆ S → A ⊆ F S := by
      intro h
      unfold F
      split
      · exact Finset.subset_erase.mpr ⟨h,hin⟩
      · exact Finset.Subset.trans h (Finset.subset_insert _ _)
    have hright (S) : S ⊆ B → F S ⊆ B := by
      intro h
      unfold F
      split
      · exact Finset.Subset.trans (Finset.erase_subset _ _) h
      · exact Finset.insert_subset hi h
    apply Finset.sum_involution (fun S _ => F S)
    · intro S _
      have he1 : A ⊆ F S ↔ A ⊆ S :=
        ⟨fun h => hinv S ▸ hleft (F S) h,hleft S⟩
      have he2 : F S ⊆ B ↔ S ⊆ B :=
        ⟨fun h => hinv S ▸ hright (F S) h,hright S⟩
      simp only [contains,hflip,he1,he2,neg_mul,add_neg_cancel]
    · intro S _ _ h
      have ht := hm S
      rw [show F S = S from h] at ht
      exact iff_not_self ht
    · exact fun _ _ => Finset.mem_univ _
    · exact fun S _ => hinv S
  · rw [ite_eq_right (show B ≠ A by rintro rfl;exact hsub (Finset.Subset.refl _))]
    apply Finset.sum_eq_zero
    intro S _
    by_cases h : A ⊆ S
    · have h' : ¬ S ⊆ B := fun k => hsub (Finset.Subset.trans h k)
      simp [contains,h']
    · simp [contains,h]

/-- `lem:inversion` Signed inclusion sums invert the upper subset sums. -/
theorem inverse_upper (w : Profile n) : inverse (upper w) = w := by
  funext A
  simp only [inverse,upper,Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (B : Subsets n) :
      (∑ S, w B * contains B S * column S A) = if B = A then w A else 0 := by
    calc
      _ = (w B * phase A) * ∑ S, phase S * contains S A * contains B S := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        unfold column
        ring
      _ = _ := by
        rw [interval_sum]
        by_cases he : B = A
        · simp [he,mul_assoc,phase_sq]
        · simp [he]
  simp_rw [h]
  simp

/-- `lem:inversion` Reconstruction recovers all coordinates. -/
theorem upper_inverse (q : Profile n) : upper (inverse q) = q := by
  funext A
  simp only [upper,inverse,Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (B : Subsets n) :
      (∑ S, q B * column B S * contains S A) = if B = A then q A else 0 := by
    calc
      _ = (q B * phase B) * ∑ S, phase S * contains S A * contains B S := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        unfold column
        ring
      _ = _ := by
        rw [interval_sum]
        by_cases he : B = A
        · simp [he,mul_assoc,phase_sq]
        · simp [he]
  simp_rw [h]
  simp

theorem inverse_add_column (q : Profile n) (A : Subsets n) (t : ℝ) :
    inverse (fun B => q B + t * unitRow A B) =
      (fun S => inverse q S + t * column A S) := by
  funext S
  simp [inverse,add_mul,Finset.sum_add_distrib,unitRow]

end StarMoments
