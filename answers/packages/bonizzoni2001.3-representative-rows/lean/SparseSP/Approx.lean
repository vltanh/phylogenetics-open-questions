module
public import SparseSP.Blocks
@[expose] public noncomputable section
namespace SparseSP
open Finset

theorem drop {A C : Type} [Fintype A] [DecidableEq A] [Fintype C]
    (d : A → A → ℝ) (m v : ℝ) (metric : Matrix d m)
    (x : C → A → ℝ) (gap : A) (non : ∀ i a, 0 ≤ x i a)
    (rare : ∀ i, Weight (dev gap (x i)) ≤ v) :
    ∑ i, Reward d gap (x i) ≤ 2*v*∑ i, Rad d gap (x i) := by
  rw [mul_sum]
  exact sum_le_sum (fun i _ => private_cost d m metric gap _ (non i) v (rare i))

theorem compare {A C : Type} [Fintype A] [DecidableEq A] [Fintype C]
    (d : A → A → ℝ) (m h k : ℝ) (metric : Matrix d m)
    (hm : 0 ≤ m) (hh : 0 ≤ h) (hk : 0 ≤ k) (e : C → A)
    (x y : C → A → ℝ) (nx : ∀ i a, 0 ≤ x i a) (ny : ∀ i a, 0 ≤ y i a)
    (matchUp : ∀ i a, a ≠ e i → x i a ≤ y i a + 2*h*k) :
    (∑ i, Reward d (e i) (x i)) - (∑ i, Reward d (e i) (y i)) ≤
      2*m*(2*h*k)*Fintype.card A*((∑ i, Rad d (e i) (x i)) + ∑ i, Rad d (e i) (y i)) := by
  rw [← sum_sub_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  exact lose d m _ metric hm (by positivity) _ _ _ (nx i) (ny i) (matchUp i)

theorem scheme (opt val answer s t k h m q kept trial lost : ℝ)
    (hk : 0 ≤ k) (hh : 0 < h) (hm : 0 ≤ m) (hq : 0 ≤ q)
    (best : opt ≤ val) (near : val + h*(k*s) ≤ opt + 10*h*opt)
    (bill : 2*val = 2*k*s - kept - lost)
    (privateBound : lost ≤ 2*(h*k)*s)
    (goal : kept - trial ≤ 2*m*(2*h*k)*q*(s+t))
    (budget : t ≤ s)
    (rounding : 2*answer ≤ 2*k*t - trial) :
    answer ≤ (1+(10+40*m*q)*h)*opt := by
  have rad : k*s ≤ 10*opt := by
    apply le_of_mul_le_mul_left _ hh
    linarith
  have le : k*t ≤ k*s := mul_le_mul_of_nonneg_left budget hk
  have pay := mul_le_mul_of_nonneg_left (add_le_add rad (le.trans rad))
    (show 0 ≤ 4*m*h*q by positivity)
  linarith

theorem quantize (v a b h k : ℝ) (bin : v ≤ a + h*k) (close : a ≤ b + h*k) :
    v ≤ b + 2*h*k := by linarith

theorem entries {I : Type} [Fintype I] (x : I → ℝ) (units : I → ℕ) (h k s : ℝ)
    (fit : ∀ i, (units i:ℝ)*(h*k) ≤ x i) (total : ∑ i, x i ≤ s) :
    ((∑ i, units i : ℕ) : ℝ)*(h*k) ≤ s := by
  rw [Nat.cast_sum,sum_mul]
  exact (sum_le_sum (fun i _ => fit i)).trans total

theorem row_cover (opt w k e score out eps : ℝ)
    (one : score ≤ opt+(k-1)*e) (two : out ≤ score+(k-1)*e)
    (pair : w ≤ opt) (non : 0 ≤ eps) (cert : 2*(k-1)*e ≤ eps*w) :
    out ≤ (1+eps)*opt := by
  linarith [mul_le_mul_of_nonneg_left pair non]

theorem star (w k opt s : ℝ) (hk : 0 < k)
    (upper : k*opt ≤ 2*(k-1)*w) (lower : 0 ≤ w)
    (best : k*s ≤ 2*opt) :
    k*s ≤ 4*w := by
  have le : opt ≤ 2*w := le_of_mul_le_mul_left (by linarith) hk
  linarith

end SparseSP
