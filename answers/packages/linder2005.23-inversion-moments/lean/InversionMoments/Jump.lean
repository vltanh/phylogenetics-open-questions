module

public import InversionMoments.VarianceDefs
public import InversionMoments.Path
public import InversionMoments.Weights

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


variable {n L k : ℕ} {eta : Fin L → ℝ} {X Y : Order n}

theorem unit_coord (k : ℕ) (X : Order n) (g : Fin n) :
    ‖coordinate k X g‖ = 1 := by
  unfold coordinate factor
  split <;> simp only [norm_neg,phase,Complex.norm_exp_ofReal_mul_I]

theorem bounded_moment (k : ℕ) (X Y : Order n) : ‖moment k X Y‖ ≤ 1 := by
  rw [moment,norm_div,Complex.norm_natCast]
  by_cases e : n=0
  · simp [e]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (norm_sum_le _ _).trans ?_
  simp [unit_coord]

theorem jump_bound (n k s l : ℕ) (hs : s<n) (X Y : Order n) (v : isOrder Y) :
    ‖moment k X (invert s l Y) - moment k X Y‖ ≤ 2*l/n := by
  let S := univ.filter fun i => offset n (Y i).1 s < l
  have card : S.card ≤ l := by
    rw [← card_range l]
    refine card_le_card_of_injOn (fun i => offset n (Y i).1 s)
      (fun i hi => mem_range.mpr (mem_filter.mp hi).2) ?_
    intro i _ j _ h
    apply v.injective
    apply Fin.ext
    dsimp only at h
    have w := undo_offset hs (Y i).1.isLt
    rw [h,undo_offset hs (Y j).1.isLt] at w
    exact w.symm
  let g := fun i => star (coordinate k X i) * coordinate k (invert s l Y) i -
    star (coordinate k X i) * coordinate k Y i
  have eq : ∑ i, g i = ∑ i ∈ S, g i := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro i h b
    have a : ¬offset n (Y i).1 s < l := fun u => b (mem_filter.mpr ⟨h,u⟩)
    have y : invert s l Y i = Y i := by
      simp [invert,action,invertPosition,invertSign,a]
    simp [g,coordinate,y]
  have z (i : Fin n) (_ : i ∈ S) : ‖g i‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    simp [unit_coord]
    norm_num
  rw [moment,moment,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast]
  change ‖∑ i, g i‖ / n ≤ _
  rw [eq]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ((sum_le_sum z).trans ?_))
    (Nat.cast_nonneg _)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  gcongr

theorem flat_step (eta : Fin L → ℝ) (h : exposure eta ≠ 0) (f : Order n → ℂ)
    (X : Order n) :
    randomEvent eta f X = ∑ e : Fin n × Fin L, (eventProbability eta e : ℂ) *
      f (invert e.1 (e.2.val+1) X) := by
  rw [randomEvent,ite_eq_right h,Fintype.sum_prod_type,sum_comm,sum_div]
  apply sum_congr rfl
  intro j _
  rw [uniformStart,← Fin.sum_univ_eq_sum_range (fun i => f (invert i (j.val+1) X))]
  simp only [sum_div,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold eventProbability
  push_cast; ring

end InversionMoments
