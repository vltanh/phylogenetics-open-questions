module

public import SplitRecall.Common

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Real

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
variable {p q : A → ℝ} {K L : I → A → ℝ} {u v : I → ℝ} {pi : A → ℝ} {P : A → A → ℝ}


noncomputable def fluctuation (p f : A → ℝ) {k : ℕ} (x : Fin k → A) :=
  ∑ i, (f (x i) - avg p f)

theorem center_square (hp : validLaw p) (f : A → ℝ) :
    avg p (fun a => (f a - avg p f)^2) ≤ avg p (fun a => f a ^ 2) := by
  let m := avg p f
  have eq (a : A) : (f a - avg p f)^2 = f a ^ 2 - (2*m) * f a + m^2 := by unfold m; ring
  simp_rw [eq]
  rw [avg_add,avg_sub,avg_mul,avg_const hp]
  unfold m
  nlinarith [sq_nonneg (avg p f)]

theorem uncorrelated (hp : validLaw p) (f : A → ℝ) {k : ℕ} (i j : Fin k) (ne : i ≠ j) :
    avg (productLaw (fun _ : Fin k => p))
      (fun x => (f (x i) - avg p f) * (f (x j) - avg p f)) = 0 := by
  let F (a : Fin k) (z : A) :=
    (if a=i then f z - avg p f else 1) * (if a=j then f z - avg p f else 1)
  have e (x : Fin k → A) :
      (∏ a, F a (x a)) = (f (x i) - avg p f) * (f (x j) - avg p f) := by
    simp only [F,prod_mul_distrib]
    simp
  have t := avg_product (fun _ => p) F
  simp_rw [e] at t
  rw [t]
  apply prod_eq_zero (mem_univ i)
  simp only [F,ite_true,ne,ite_false,mul_one]
  rw [avg_sub,avg_const hp,sub_self]

theorem sample_variance (hp : validLaw p) (f : A → ℝ) (k : ℕ) :
    avg (productLaw (fun _ : Fin k => p)) (fun x => fluctuation p f x ^ 2) ≤
      (k : ℝ) * avg p (fun a => f a ^ 2) := by
  let K := productLaw (fun _ : Fin k => p)
  let F (x : Fin k → A) (i : Fin k) := f (x i) - avg p f
  have e (x : Fin k → A) : fluctuation p f x ^ 2 = ∑ i, ∑ j, F x i * F x j := by
    simp only [fluctuation,F,sq,sum_mul,mul_sum]
    rw [sum_comm]
  simp_rw [e]
  rw [avg_sum]
  have row (i : Fin k) :
      avg K (fun x => ∑ j, F x i * F x j) ≤ avg p (fun a => f a ^ 2) := by
    rw [avg_sum,sum_eq_single i]
    · have h := avg_coord (fun _ : Fin k => p) (fun _ => hp) i
        (fun a => (f a - avg p f)^2)
      simpa only [sq] using (h.trans_le (center_square hp f))
    · intro j _ n
      exact uncorrelated hp f i j n.symm
    simp
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s := univ) fun i _ => row i)

end SplitRecall
