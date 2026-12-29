module
public import FragmentRates.Root
@[expose] public noncomputable section
namespace FragmentRates
open Polynomial Finset

theorem class_sum (n : ℕ) (mass : Fin n → Bool → ℝ)
    (allow : Fin n → Bool → Bool) :
    (∏ i, ∑ c, if allow i c then mass i c else 0) =
      ∑ x : Fin n → Bool, ∏ i, if allow i (x i) then mass i (x i) else 0 := by
  exact Fintype.prod_sum (κ := fun _ => Bool)
    (fun i c => if allow i c then mass i c else 0)

theorem covering (n : ℕ) (mass : Fin n → Bool → ℝ)
    (focus : Fin n) (chosen : Bool) :
    (∏ i, ∑ c, if i = focus → c = chosen then mass i c else 0) =
      ∑ x : Fin n → Bool, if x focus = chosen then ∏ i, mass i (x i) else 0 := by
  rw [Fintype.prod_sum (κ := fun _ => Bool)]
  apply sum_congr rfl
  intro x _
  by_cases h : x focus = chosen
  · rw [ite_eq_left h]
    apply prod_congr rfl
    intro i _
    exact ite_eq_left (by rintro rfl; exact h)
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ focus) (by simp [h])

theorem posterior (n : ℕ) (prior : Fin n → ℝ)
    (w : Fin n → Bool → ℝ) (pos : 0 < ∑ i, prior i * ∑ c, w i c) :
    ∑ c, (∑ i, prior i * w i c) / (∑ i, prior i * ∑ j, w i j) = 1 := by
  rw [← sum_div, sum_comm, div_eq_one_iff_eq pos.ne']
  simp_rw [mul_sum]

theorem terminal (event p guess risk : ℝ) (he : 0 < event) (hp : 0 < p) (hq : p < 1)
    (lo : 0 ≤ guess) (hi : guess ≤ 1)
    (loss : event*(p*(1-guess)+(1-p)*guess) ≤ risk) :
    0 < event*min p (1-p) ∧ event*min p (1-p) ≤ risk := by
  constructor
  · exact mul_pos he (lt_min hp (sub_pos.mpr hq))
  apply le_trans _ loss
  apply mul_le_mul_of_nonneg_left _ he.le
  have l := mul_le_mul_of_nonneg_right (min_le_left p (1-p)) (sub_nonneg.mpr hi)
  have r := mul_le_mul_of_nonneg_right (min_le_right p (1-p)) lo
  linarith

theorem reference (b s u v t : ℝ) (hs : 0 < s) (hu : u < v) (ht : 0 < t) :
    b + s*(1/4+3/4*Real.exp (-4*v*t/3)) < b + s*(1/4+3/4*Real.exp (-4*u*t/3)) := by
  have h : -4*v*t/3 < -4*u*t/3 := by nlinarith [mul_lt_mul_of_pos_right hu ht]
  nlinarith [mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) hs]

theorem concentration (n : ℕ) (cov dep : Fin n → Fin n → ℝ)
    (C V q : ℝ) (hn : 0 < n) (hc : 0 ≤ C)
    (diag : ∀ i, cov i i ≤ V) (bound : ∀ i j, i ≠ j → cov i j ≤ C * dep i j)
    (total : ∑ i, ∑ j ∈ univ.erase i, dep i j ≤ (n:ℝ)^2*q) :
    (∑ i, ∑ j, cov i j) / (n:ℝ)^2 ≤ V/n + C*q := by
  have h : (∑ i, ∑ j, cov i j) ≤ ∑ i, (V + C * ∑ j ∈ univ.erase i, dep i j) := by
    apply sum_le_sum
    intro i _
    rw [← add_sum_erase _ (cov i) (mem_univ i), mul_sum]
    exact add_le_add (diag i) (sum_le_sum (fun j hj => bound i j (ne_of_mem_erase hj).symm))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)]
  refine h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left total hc)).trans ?_)
  field_simp
  exact le_of_eq (by ring)

end FragmentRates
