module
public import CompleteMDC.Cycling
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

theorem prefixBound (m r x y : ℝ) (hm : 400 ≤ m) (hr : 0 ≤ r) (hx : r/m ≤ x)
    (hi : x ≤ 1)
    (first : y ≤ 4*(r/m) + (∏ i ∈ range 5, max (r-i) 0/(m-i))*(r/2)) :
    y ≤ r*(1/100 + x^5/2) := by
  have e := sample m r x (by linarith) hr hx hi
  have a : 4*(r/m) ≤ r*(1/100) := by
    have p : 0 < m := by linarith
    field_simp
    nlinarith
  linarith only [first,a,mul_le_mul_of_nonneg_right e hr]

theorem blockCounts (n a b : ℝ) (hn : 1024 ≤ n) :
    let A := a*(a-1)/(n*(n-1))
    let B := b*(b-1)/(n*(n-1))
    n/2 * ((A+B)/2) = base n a b ∧
    n/2 * ((A*(b/n)+B*(a/n))/2) = mixed n a b*((a+b-2)/(2*n)) ∧
    n/2 * (A*B) = mixed n a b*((a-1)*(b-1)/(n*(n-1))) := by
  have p : 0 < n := by linarith
  have t : 0 < n-1 := by linarith
  dsimp only
  unfold base mixed
  constructor
  · field_simp
    ring
  constructor <;> field_simp
  ring

theorem quartetBound (n a b : ℝ) (hn : 1024 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (cap : a+b ≤ 2*n) :
    (a-1)*(b-1)/(n*(n-1)) ≤ ((a+b)/(2*n))^2 := by
  have p : 0 < n := by linarith
  have t : 0 < n-1 := by linarith
  field_simp
  have sq : 4*((a-1)*(b-1)) ≤ (a+b-2)^2 := by nlinarith [sq_nonneg (a-b)]
  have k : (a+b)^2 ≤ 4*(a+b-1)*n := by
    nlinarith [mul_le_mul_of_nonneg_right cap (show 0 ≤ a+b by linarith),
      mul_nonneg (show 0 ≤ a+b-2 by linarith) p.le]
  linarith only [mul_le_mul_of_nonneg_right sq p.le,k]

theorem aggregate {I : Type} [Fintype I] (r y : I → ℝ) (m x : ℝ)
    (hm : 400 ≤ m) (hr : ∀ i, 0 ≤ r i) (hx : ∀ i, r i/m ≤ x) (hi : x ≤ 1)
    (tails : ∀ i, y i ≤ 4*(r i/m) +
      (∏ j ∈ range 5, max (r i-j) 0/(m-j))*(r i/2)) :
    (∑ i, y i)/Fintype.card I ≤ (∑ i, r i)/Fintype.card I * (1/100+x^5/2) := by
  have t := sum_le_sum (s := univ) fun i _ =>
    prefixBound m _ x _ hm (hr i) (hx i) hi (tails i)
  rw [← sum_mul] at t
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right t (by positivity)

end CompleteMDC
