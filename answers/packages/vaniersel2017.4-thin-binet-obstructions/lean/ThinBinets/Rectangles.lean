module

public import ThinBinets.Round

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {F : Type} [Field F] [Fintype F]

omit [Field F] in
theorem density_bounds [Nonempty F] (m : F → Option (Fin 3)) (c : Fin 3) :
    0 ≤ density m c ∧ density m c ≤ 1 := by
  have p := field_pos F
  constructor
  · exact div_nonneg (sum_nonneg fun z _ => by unfold bit; split <;> norm_num) p.le
  apply (div_le_iff₀ p).mpr
  refine (sum_le_sum (s:=univ) fun z _ =>
    show bit m c z ≤ 1 by unfold bit; split <;> norm_num).trans_eq ?_
  simp [FieldSize]

theorem abs_mass {J : Type} [Fintype J] {h : J → ℝ} {b : ℝ}
    (bound : ∀ i, |h i| ≤ b) : |∑ i, h i| ≤ FieldSize J * b := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun i _ => bound i).trans_eq ?_
  simp [FieldSize,nsmul_eq_mul]

theorem cloud_size (F : Type) [Fintype F] : FieldSize (Cloud F) = (FieldSize F)^2 := by
  simp [Cloud,FieldSize,pow_two]

theorem centred_rect {δ : ℝ} (pd : 0 < δ) (big : 4 ≤ FieldSize F * δ^2)
    (m : F → Option (Fin 3)) (c : Fin 3) (A B : Cloud F → Bool) :
    |∑ u, ∑ v, if A u && B v then bit m c (crossKey u v) - density m c else 0| ≤
      FieldSize (Cloud F)^2 * δ := by
  let p := FieldSize F
  have hp : 0 < p := field_pos F
  let b (i z j : F) := if B (i,j) then bit m c (z+j) - density m c else 0
  let a (i z : F) := p⁻¹ * ∑ j, b i z j
  have cent (i) : ∑ z, a i z = 0 := by
    unfold a
    rw [← mul_sum,sum_comm]
    have row (j : F) : (∑ z, b i z j) = 0 := by
      unfold b
      by_cases h : B (i,j)
      · simp only [h,ite_true,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
        have e := Equiv.sum_comp (Equiv.addRight j) (bit m c)
        change (∑ z, bit m c (z+j)) = _ at e
        rw [e,density]
        change _ - p * (_ / p) = 0
        field_simp
        ring
      simp [h]
    simp [row]
  have bound (i z) : |a i z| ≤ 2 := by
    have e : |∑ j, b i z j| ≤ p * 1 := by
      apply abs_mass
      intro j
      obtain ⟨l,q⟩ := density_bounds m c
      unfold b bit
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    unfold a
    rw [abs_mul,abs_inv,abs_of_pos hp,inv_mul_le_iff₀ hp]
    linarith
  have sum := absolute_bound univ a 2 δ pd cent bound (by
    rw [card_univ]
    norm_num
    exact big)
  have point (u : Cloud F) :
      |∑ v, if A u && B v then bit m c (crossKey u v) - density m c else 0| ≤
      p * |∑ i, a i (line u i)| := by
    by_cases h : A u
    · rw [Fintype.sum_prod_type]
      simp only [h,Bool.true_and,crossKey,a,← mul_sum]
      change |∑ i, ∑ j, b i (line u i) j| ≤ _
      rw [abs_mul,abs_inv,abs_of_pos hp,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
    simp only [h,Bool.false_and,Bool.false_eq_true,ite_false,sum_const_zero,abs_zero]
    positivity
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u _ => point u).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left sum hp.le).trans_eq ?_
  rw [card_univ,cloud_size]
  simp [p,FieldSize]
  ring

/-- `lem:rectangle` Rounded labels approximate their target weights on every rectangle. -/
theorem rectangle {δ : ℝ} (pd : 0 < δ) (big : 4 ≤ FieldSize F * δ^2)
    {w : Fin 3 → ℝ} {m : F → Option (Fin 3)} (h : rounded w m)
    (c : Fin 3) (A B : Cloud F → Bool) :
    |∑ u, ∑ v, if A u && B v then bit m c (crossKey u v) - w c else 0| ≤
      FieldSize (Cloud F)^2 * errorRate δ F := by
  have bias : |∑ u, ∑ v, if A u && B v then density m c - w c else 0| ≤
      FieldSize (Cloud F) * (FieldSize (Cloud F) * (1 / FieldSize F)) := by
    apply abs_mass
    intro u
    apply abs_mass
    intro v
    split
    · exact (h c).1
    rw [abs_zero]
    exact div_nonneg (by norm_num) (field_pos F).le
  have mid := centred_rect pd big m c A B
  refine le_trans ?_ (show FieldSize (Cloud F)^2 * δ +
      FieldSize (Cloud F) * (FieldSize (Cloud F) * (1 / FieldSize F)) ≤ _ from by
        unfold errorRate
        exact le_of_eq (by ring))
  refine le_trans ?_ (add_le_add mid bias)
  refine le_trans ?_ (abs_add_le _ _)
  rw [← sum_add_distrib]
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

theorem board_size (k : ℕ) : FieldSize (Board k) = (k:ℝ)^2 := by
  simp [Board,FieldSize,pow_two]

theorem grid_rect {δ : ℝ} (pd : 0 < δ) (big : 4 ≤ FieldSize F * δ^2)
    {w : Fin 3 → ℝ} {m : F → Option (Fin 3)} (h : rounded w m) {k : ℕ}
    (a b : Cloud F → Board k) :
    |∑ u, ∑ v, (bit m (classify (a u) (b v)) (crossKey u v) - w (classify (a u) (b v)))| ≤
      (k:ℝ)^4 * (FieldSize (Cloud F)^2 * errorRate δ F) := by
  let E (i j : Board k) (u v : Cloud F) :=
      if decide (a u = i) && decide (b v = j)
      then bit m (classify i j) (crossKey u v) - w (classify i j)
      else 0
  have g (u v) : bit m (classify (a u) (b v)) (crossKey u v) - w (classify (a u) (b v)) =
      ∑ i, ∑ j, E i j u v := by
    simp [E, Bool.and_eq_true, ite_and]
  have e (u) : ∑ v, ∑ i, ∑ j, E i j u v = ∑ i, ∑ j, ∑ v, E i j u v := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  simp only [g,e]
  rw [sum_comm]
  have e' (i) : ∑ u, ∑ j, ∑ v, E i j u v = ∑ j, ∑ u, ∑ v, E i j u v := sum_comm
  simp only [e']
  have h' : (k:ℝ)^4 = FieldSize (Board k) * FieldSize (Board k) := by
    rw [board_size]
    ring
  rw [h', mul_assoc]
  exact abs_mass fun i => abs_mass fun j => rectangle pd big h (classify i j)
    (fun u => decide (a u = i)) (fun v => decide (b v = j))

end
end ThinBinets
