module

public import InversionMoments.ProcessDefs
public import InversionMoments.Action
public import InversionMoments.Perturbation

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


variable {n L k : ℕ}

private theorem uniform_coordinate (k l : ℕ) (hn : 0 < n)
    (hl : 1 ≤ l ∧ 2*l ≤ n) (X : Order n) (g : Fin n) :
    (∑ s ∈ range n, coordinate k (invert s l X) g) / n =
      ((1 - kernel l (angle n k) / n : ℝ) : ℂ) * coordinate k X g :=
  interval_character_average n k l (X g).1 (X g).2 hn hl (X g).1.isLt

theorem uniform_second (k l : ℕ) (hn : 0 < n)
    (hl : 1 ≤ l ∧ 2*l ≤ n) (X Y : Order n) :
    uniformStart l (moment k X) Y =
      ((1 - kernel l (angle n k) / n : ℝ) : ℂ) * moment k X Y := by
  simp only [uniformStart,moment,← sum_div]
  rw [sum_comm,← mul_div_assoc]
  congr 1
  rw [sum_div,mul_sum]
  exact sum_congr rfl fun g _ => by
    rw [← mul_sum,mul_div_assoc,uniform_coordinate _ _ hn hl,mul_left_comm]

theorem swap_moment (k : ℕ) (X Y : Order n) :
    moment k Y X = star (moment k X Y) := by
  simp only [moment,Complex.star_def,map_div₀,map_natCast,map_sum,map_mul,starRingEnd_self_apply]
  simp [mul_comm]

theorem uniform_first (k l : ℕ) (hn : 0 < n)
    (hl : 1 ≤ l ∧ 2*l ≤ n) (X Y : Order n) :
    uniformStart l (fun Z => moment k Z Y) X =
      ((1 - kernel l (angle n k) / n : ℝ) : ℂ) * moment k X Y := by
  have h := congrArg star (uniform_second k l hn hl Y X)
  rw [swap_moment k X Y] at h
  simp only [uniformStart,Complex.star_def,map_div₀,map_natCast,map_sum,map_mul,
    Complex.conj_ofReal,starRingEnd_self_apply] at h
  unfold uniformStart
  simp_rw [swap_moment k Y (invert _ _ _)]
  exact h

theorem eigen_event {f : Order n → ℂ} (k : ℕ)
    (h : ∀ j : Fin L, ∀ X, uniformStart (j.val+1) f X =
      ((1 - kernel (j.val+1) (angle n k) / n : ℝ) : ℂ) * f X)
    (eta : Fin L → ℝ) (X : Order n) :
    randomEvent eta f X = (rateFactor n k eta : ℂ) * f X := by
  unfold randomEvent rateFactor
  split
  next z => simp [z]
  next z =>
    simp_rw [h,← mul_assoc]
    rw [← sum_mul,mul_div_right_comm]
    congr 1
    simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,
      Complex.ofReal_mul,Complex.ofReal_natCast]
    simp_rw [mul_sub,mul_one,mul_div_assoc',mul_comm (eta _ : ℂ) (kernel _ _ : ℂ)]
    rw [sum_sub_distrib,← sum_div]
    simp only [intensity,exposure,Complex.ofReal_sum,Complex.ofReal_mul]
    have a : ∑ j, (eta j : ℂ) ≠ 0 := by exact_mod_cast z
    rw [sub_div,div_self a,div_div]

end InversionMoments
