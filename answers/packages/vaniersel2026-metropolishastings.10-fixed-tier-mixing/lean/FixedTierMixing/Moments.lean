module

public import FixedTierMixing.ChainDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {P : Kernel V} {μ : V → ℝ} {A : ℝ}

omit [Fintype V] in
lemma weighted_square (s : Finset V) (w f : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x ∈ s, w x * f x)^2 ≤ (∑ x ∈ s, w x) * ∑ x ∈ s, w x * (f x)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun x => Real.sqrt (w x))
    (fun x => Real.sqrt (w x) * f x)
  simp only [← mul_assoc,Real.mul_self_sqrt (hw _),mul_pow,Real.sq_sqrt (hw _)] at h
  exact h

lemma local_nonneg (p : Reversible P μ) (f : V → ℝ) (x : V) :
    0 ≤ localEnergy P μ f x :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (p.full _).le (p.pos _ _)) (sq_nonneg _)

lemma energy_nonneg (p : Reversible P μ) (f : V → ℝ) : 0 ≤ energy P μ f :=
  sum_nonneg fun x _ => local_nonneg p f x

lemma second_nonneg (p : Reversible P μ) (f : V → ℝ) : 0 ≤ second μ f :=
  sum_nonneg fun _ _ => mul_nonneg (p.full _).le (sq_nonneg _)

lemma invariant (p : Reversible P μ) (f : V → ℝ) :
    ∑ x, μ x * act P f x = ∑ x, μ x * f x := by
  simp only [act,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [p.balance _ y]
  rw [← sum_mul,← mul_sum,p.rows,mul_one]

lemma centered (p : Reversible P μ) (comp : Comparison P μ A)
    (f : V → ℝ) (zero : ∑ x, μ x * f x = 0) :
    second μ f ≤ A * energy P μ f := by
  obtain ⟨c,hc⟩ := comp f
  have step : second μ (fun x => f x - c) =
      second μ f - 2*c * (∑ x, μ x * f x) + (∑ x, μ x * c^2) := by
    simp only [second,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [step,zero,mul_zero,sub_zero] at hc
  exact (le_add_of_nonneg_right (sum_nonneg fun x _ =>
    mul_nonneg (p.full x).le (sq_nonneg c))).trans hc

lemma row_energy (p : Markov P) (x : V) (f : V → ℝ) :
    (∑ y, P x y * (f y - f x)^2) =
      act P (fun y => (f y)^2) x - 2 * f x * act P f x + (f x)^2 := by
  calc
    _ = ∑ y, (P x y * (f y)^2 - 2 * f x * (P x y * f y) + P x y * (f x)^2) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,p.rows,one_mul]
      rfl

lemma erase_zero (x : V) (f : V → ℝ) (e : f x = 0) :
    ∑ y ∈ univ.erase x, f y = ∑ y, f y := by
  simp [e]

lemma row_cauchy (p : Markov P) (x : V) (f : V → ℝ) :
    (act P f x - f x)^2 ≤
      (1 - P x x) * ∑ y, P x y * (f y - f x)^2 := by
  have h := weighted_square (univ.erase x) (P x) (fun y => f y - f x) (p.pos x)
  have he : (∑ y ∈ univ.erase x, P x y) = 1 - P x x := by
    rw [eq_sub_iff_add_eq,sum_erase_add _ _ (mem_univ _),p.rows]
  rw [he] at h
  have h1 : (∑ y ∈ univ.erase x, P x y * (f y - f x)) = act P f x - f x := by
    rw [erase_zero _ _ (by simp)]
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul,p.rows,one_mul]
    rfl
  rw [h1,erase_zero _ _ (by simp)] at h
  exact h

lemma local_decay (p : Markov P) (x : V) (f : V → ℝ) (h : ℝ) (hold : h ≤ P x x) :
    (act P f x)^2 + h * (∑ y, P x y * (f y - f x)^2) ≤ act P (fun y => (f y)^2) x := by
  have nonneg : 0 ≤ ∑ y, P x y * (f y - f x)^2 :=
    sum_nonneg fun _ _ => mul_nonneg (p.pos _ _) (sq_nonneg _)
  have hc := (row_cauchy p x f).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hold 1) nonneg)
  rw [row_energy p x f] at hc ⊢
  nlinarith only [hc]

end FixedTierMixing.Proof
