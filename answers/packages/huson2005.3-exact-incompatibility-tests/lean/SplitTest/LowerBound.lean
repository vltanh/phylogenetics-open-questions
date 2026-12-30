module

public import SplitTest.Covariance
public import SplitTest.RateDefs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {t u α β : ℝ} {m n : ℕ} {φ : (Fin n → Pattern m) → ℝ}

theorem forward_bound (hm : 0 < m) (h : Sparse t u) (ha : α ≤ 1/2) (hb : β ≤ 1/2)
    (unit : admissible φ) (level : avg (iid n (star m)) φ ≤ α)
    (power : ∀ j : Fin m, 1-β ≤ avg (iid n (change t u j)) φ) :
    m * (1-α-β)^2 ≤ α * (1-α) * ((1 + chi t u)^n - 1) := by
  let P := iid n (star m)
  let f (j : Fin m) (x : Fin n → Pattern m) := ratio t u j x - 1
  have l (j : Fin m) (_ : j ∈ univ) :
      1-α-β ≤ avg P (fun x => φ x * f j x) := by
    simp only [P,f,mul_sub,mul_one]
    rw [avg_sub,shifted_avg]
    linarith [power j]
  have low : (m:ℝ) * (1-α-β) ≤ avg P (fun x => φ x * ∑ j, f j x) := by
    simp only [mul_sum]
    rw [avg_sum P (fun j x => φ x * f j x)]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum l
  have zero : avg P (fun x => ∑ j, f j x) = 0 := by
    rw [avg_sum P f]
    exact sum_eq_zero fun j _ => ratio_zero h j
  have c := covariance ((star_law m).sample n) unit level ha zero
  rw [sum_variance _ f _ (fun i j => ratio_cov h i j),Fintype.card_fin] at c
  have b : 0 ≤ (m:ℝ) * (1-α-β) := mul_nonneg (by positivity) (by linarith)
  have e := (pow_le_pow_left₀ b low 2).trans c
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hm : (0:ℝ) < m)
  linarith

theorem reverse_bound (j : Fin m) (h : Sparse t u) (ha : α ≤ 1/2)
    (hb : β ≤ 1/2) (pos : 0 < β) (unit : admissible φ)
    (level : avg (iid n (star m)) φ ≤ α)
    (power : 1-β ≤ avg (iid n (change t u j)) φ) :
    (1-α-β)^2 ≤ β * (1-β) * ((1 + 2 * chi t u)^n - 1) := by
  let Q := iid n (change t u j)
  let f (x : Fin n → Pattern m) := 1 - φ x
  let g (x : Fin n → Pattern m) := (ratio t u j x)⁻¹ - 1
  have law : Law Q := (change_law h j).sample n
  have b : admissible f := by
    intro x
    unfold f
    exact ⟨sub_nonneg.mpr (unit x).2,sub_le_self _ (unit x).1⟩
  have l : avg Q f ≤ β := by
    unfold f
    rw [avg_sub,law.const]
    unfold Q
    linarith
  have zero : avg Q g = 0 := by
    unfold g
    rw [avg_sub,law.const,inverse_mean h,sub_self]
  have low : 1-α-β ≤ avg Q (fun x => f x * g x) := by
    simp only [g,mul_sub,mul_one]
    rw [avg_sub,inverse_avg h,show avg (iid n (star m)) f = 1 - avg (iid n (star m)) φ from
      (avg_sub _ _ _).trans (by rw [((star_law m).sample n).const])]
    linarith
  refine ((pow_le_pow_left₀ (by linarith : 0 ≤ 1-α-β) low 2).trans
    (covariance law b l hb zero)).trans ?_
  exact mul_le_mul_of_nonneg_left (inverse_variance h j) (mul_nonneg pos.le (by linarith))

theorem lower_log {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 ≤ 1+z)
    (bound : x ≤ y * ((1+z)^n-1)) :
    Real.log (1 + x/y) ≤ n*z := by
  have div := (div_le_iff₀ hy).mpr (by rw [mul_comm]; exact bound :
      x ≤ ((1+z)^n-1)*y)
  have b := Real.add_one_le_exp z
  have l : 1 + x/y ≤ Real.exp (n*z) := by
    rw [Real.exp_natCast_mul]
    exact le_trans (by linarith : 1 + x/y ≤ (1+z)^n)
      (pow_le_pow_left₀ hz (by linarith) n)
  exact (Real.log_le_iff_le_exp (by positivity)).mpr l

theorem necessary (hm : 0 < m) (h : Sparse t u)
    (ha : 0 < α) (sa : α ≤ 1/2) (hb : 0 < β) (sb : β ≤ 1/2)
    (unit : admissible φ) (level : avg (iid n (star m)) φ ≤ α)
    (power : ∀ j : Fin m, 1-β ≤ avg (iid n (change t u j)) φ) :
    demand m t α β ≤ n := by
  let j : Fin m := ⟨0,hm⟩
  have pos : 0 ≤ chi t u := by
    unfold chi
    nlinarith [sq_nonneg (t-u),sq_nonneg t,sq_nonneg u]
  have p := lower_log (by positivity) (mul_pos ha (by linarith)) (by positivity)
    (forward_bound hm h sa sb unit level power)
  have q := lower_log (by positivity) (mul_pos hb (by linarith)) (by positivity)
    (reverse_bound j h sa sb hb unit level (power j))
  have low := mul_le_mul_of_nonneg_left (chi_le h) (Nat.cast_nonneg (α:=ℝ) n)
  have tp := h.1
  unfold demand
  rw [div_le_iff₀ (by positivity),mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 9),max_le_iff]
  constructor <;> linarith

end SplitTest
