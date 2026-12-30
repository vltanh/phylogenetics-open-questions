module

public import DistanceMoments.Reports
public import DistanceMoments.Bayes

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {A : Type} [Fintype A] {P : A → ℝ} {n : ℕ}

lemma iid_product (P : A → ℝ) (f : Fin n → A → ℝ) :
    (∑ d : Fin n → A, likelihood P d * ∏ i, f i (d i)) =
      ∏ i, ∑ a, P a * f i a := by
  simpa only [likelihood,prod_mul_distrib] using
    (Fintype.prod_sum (κ := fun _ : Fin n => A) (fun i a => P a * f i a)).symm

lemma iid_var (h : PositiveMass P) (g : A → ℝ) (i : Fin n) :
    (∑ d : Fin n → A, likelihood P d * (g (d i))^2) = ∑ a, P a * (g a)^2 := by
  have x := iid_product P (fun j a => if j = i then (g a)^2 else 1)
  simp only [Fintype.prod_ite_eq'] at x
  rw [x,prod_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ d
  simp [d,h.2]

lemma iid_cross (P : A → ℝ) (g : A → ℝ) (z : ∑ a, P a * g a = 0) {i j : Fin n} (u : i ≠ j) :
    (∑ d : Fin n → A, likelihood P d * (g (d i) * g (d j))) = 0 := by
  have x := iid_product P (fun k a => (if k = i then g a else 1) * if k = j then g a else 1)
  simp only [prod_mul_distrib,Fintype.prod_ite_eq'] at x
  rw [x]
  exact prod_eq_zero (mem_univ i) (by simp [u,z])

lemma iid_sq (h : PositiveMass P) (g : A → ℝ) (z : ∑ a, P a * g a = 0) (n : ℕ) :
    (∑ d : Fin n → A, likelihood P d * (∑ i, g (d i))^2) = n * ∑ a, P a * (g a)^2 := by
  have m (d : Fin n → A) : (∑ i, g (d i))^2 = ∑ i, ∑ j, g (d i) * g (d j) := by
    rw [sq,sum_mul];simp only [mul_sum]
  simp only [m,mul_sum]
  rw [sum_comm]
  have t (i : Fin n) :
      (∑ d : Fin n → A, ∑ j, likelihood P d * (g (d i) * g (d j))) =
        ∑ a, P a * (g a)^2 := by
    rw [sum_comm,sum_eq_single_of_mem i (mem_univ _)]
    · simp only [← sq,iid_var h g]
    intro j _ v
    exact iid_cross P g z v.symm
  simp [t,mul_sum]

/-- `thm:sample` A finite-sample bound for selecting a rival by its empirical squared loss. -/
theorem Proof.sample_bound {A : Type} [Fintype A] [DecidableEq A]
    (P Q : A → ℝ) (h : PositiveMass P) (d : P ≠ Q) (n : ℕ) (a : 0 < n) :
    let δ := risk P Q - risk P P
    let V := ∑ x, P x * (loss Q x - loss P x - δ)^2
    (∑ data : Fin n → A, if (∑ i, loss Q (data i)) ≤ ∑ i, loss P (data i)
        then likelihood P data else 0) ≤ V / (n * δ^2) := by
  classical
  intro δ V
  let g := fun x => loss Q x - loss P x - δ
  have v : 0 < δ := sub_pos.mpr ((Proof.brier P Q h).2 d)
  have t : 0 < (n : ℝ) := by exact_mod_cast a
  have z : ∑ x, P x * g x = 0 := by
    simp only [g,mul_sub,sum_sub_distrib,← sum_mul,h.2,one_mul,δ,risk,sub_self]
  have p := iid_sq h g z n
  change _ = (n : ℝ) * V at p
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_right₀ t).mp
  rw [← p,mul_left_comm,sum_mul]
  refine sum_le_sum fun data _ => ?_
  have q := likelihood_pos h data
  split
  next l =>
    have m : (∑ i, g (data i)) ≤ -(n : ℝ) * δ := by
      simp only [g,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith
    have b : (-(n : ℝ) * δ)^2 ≤ (∑ i, g (data i))^2 := by
      nlinarith [mul_pos t v]
    convert mul_le_mul_of_nonneg_left b q.le using 1
    ring
  simp only [zero_mul]
  exact mul_nonneg q.le (sq_nonneg _)

end
end DistanceMoments
