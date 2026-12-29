module

public import RareRoute.InferenceDefs
public import RareRoute.Quartet

@[expose] public section

namespace RareRoute
open Finset Quartet

theorem centered_second_moment {X : Type*} [Fintype X]
    (p f : X → ℝ) (hp : IsLaw p) (hf : (∑ x, p x * f x) = 0) (m : ℕ) :
    (∑ w : Fin m → X, productMass p w * (∑ j, f (w j)) ^ 2) =
      m * ∑ x, p x * f x ^ 2 := by
  have step (t : ℝ) : (∑ x, p x * (f x + t)^2) =
      (∑ x, p x * f x ^ 2) + t^2 := by
    calc
      _ = ∑ x, (p x * f x ^ 2 + p x * f x * (2*t) + p x * t^2) :=
        sum_congr rfl (fun _ _ => by ring)
      _ = _ := by simp only [sum_add_distrib, ← sum_mul, hp.2, hf]; ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv (n:=m) (fun _ => X)).sum_comp, Fintype.sum_prod_type, sum_comm]
    have cons (x : X) (w : Fin m → X) :
        (Fin.consEquiv (n:=m) (fun _ => X)) (x,w) = Fin.cons x w := rfl
    have each (w : Fin m → X) :
        (∑ x, productMass p (Fin.cons x w : Fin (m+1) → X) *
          (∑ j, f ((Fin.cons x w : Fin (m+1) → X) j)) ^ 2) =
        productMass p w * (∑ x, p x * f x ^ 2) + productMass p w * (∑ j, f (w j)) ^ 2 := by
      have eqm (x : X) : productMass p (Fin.cons x w : Fin (m+1) → X) =
          productMass p w * p x := by
        simp [productMass, Fin.prod_univ_succ, mul_comm]
      simp only [eqm, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc,
        ← mul_sum, step, mul_add]
    simp only [cons, each, sum_add_distrib, ← sum_mul, productMass_total, hp.2, one_pow, ih]
    push_cast
    ring

theorem frequency_variance {X : Type*} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (hp : IsLaw p) (x : X) (m : ℕ) (hm : 0 < m) :
    (∑ w : Fin m → X, productMass p w * (empirical w x - p x)^2) =
      p x * (1 - p x) / m := by
  let f (z : X) := (if z = x then (1:ℝ) else 0) - p x
  have hf : ∑ z, p z * f z = 0 := by
    simp [f, mul_sub, mul_ite, sum_sub_distrib, ← sum_mul, hp.2]
  have hv : ∑ z, p z * f z ^ 2 = p x * (1-p x) := by
    calc
      _ = ∑ z, ((if z = x then p z * (1-2*p x) else 0) + p z * (p x)^2) :=
        sum_congr rfl (fun z _ => by by_cases hz : z = x <;> simp [f, hz]; ring)
      _ = _ := by simp [sum_add_distrib, ← sum_mul, hp.2]; ring
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have fe (w : Fin m → X) : empirical w x - p x = (∑ j, f (w j)) / m := by
    simp only [empirical, f, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  simp only [fe, div_pow, ← mul_div_assoc, ← sum_div, centered_second_moment p f hp hf, hv]
  field_simp

theorem empirical_risk {X : Type*} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (hp : IsLaw p) (m : ℕ) (hm : 0 < m) :
    (∑ w : Fin m → X, productMass p w * hellingerSq p (empirical w)) ≤
      ((Fintype.card X : ℝ) - 1) / m := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have mass (w : Fin m → X) : 0 ≤ productMass p w := prod_nonneg (fun i _ => hp.1 _)
  have en (w : Fin m → X) (x : X) : 0 ≤ empirical w x := by
    unfold empirical
    exact div_nonneg (sum_nonneg (fun _ _ => by split <;> norm_num)) mp.le
  have goal (x : X) : (∑ w : Fin m → X,
        productMass p w * (Real.sqrt (p x) - Real.sqrt (empirical w x))^2) ≤ (1 - p x) / m := by
    have hv := frequency_variance p hp x m hm
    rcases (hp.1 x).eq_or_lt with hz | hpos
    · have each (w : Fin m → X) : productMass p w * (empirical w x - p x)^2 = 0 := by
        have s := single_le_sum (s := univ) (f := fun y : Fin m → X =>
            productMass p y * (empirical y x - p x)^2)
            (fun y _ => mul_nonneg (mass y) (sq_nonneg _)) (mem_univ w)
        rw [hv, ← hz, zero_mul, zero_div] at s
        rw [← hz]
        exact le_antisymm s (mul_nonneg (mass w) (sq_nonneg _))
      have he (w : Fin m → X) :
          productMass p w * (Real.sqrt (p x) - Real.sqrt (empirical w x))^2 = 0 := by
        rcases mul_eq_zero.mp (each w) with h|h
        · rw [h, zero_mul]
        · rw [sub_eq_zero.mp (sq_eq_zero_iff.mp h), sub_self]; ring
      rw [sum_eq_zero (fun w _ => he w), ← hz, sub_zero]
      positivity
    · apply le_of_mul_le_mul_left _ hpos
      rw [mul_sum, ← mul_div_assoc, ← hv]
      apply sum_le_sum
      intro w _
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (mass w)
      have hf : empirical w x - p x = (Real.sqrt (empirical w x) + Real.sqrt (p x)) *
          (Real.sqrt (empirical w x) - Real.sqrt (p x)) := by
        nlinarith [Real.sq_sqrt (en w x), Real.sq_sqrt hpos.le]
      rw [hf, mul_pow, show (Real.sqrt (p x) - Real.sqrt (empirical w x))^2 = (Real.sqrt (empirical w x) - Real.sqrt (p x))^2 by ring]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [Real.sq_sqrt hpos.le,
        mul_nonneg (Real.sqrt_nonneg (empirical w x)) (Real.sqrt_nonneg (p x))]
  simp only [hellingerSq, mul_sum]
  rw [sum_comm]
  apply (sum_le_sum (fun x _ => goal x)).trans
  simp [← sum_div, sum_sub_distrib, hp.2]

end RareRoute
