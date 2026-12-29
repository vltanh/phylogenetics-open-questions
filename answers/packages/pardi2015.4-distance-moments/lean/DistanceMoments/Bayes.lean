module

public import DistanceMoments.Inference

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {A I : Type} [Fintype A] [Fintype I] {n : ℕ}
    {P Q : A → ℝ} {π : I → ℝ} {R : I → A → ℝ}

omit [Fintype I] in
lemma likelihood_pos (p : PositiveMass P) (d : Fin n → A) :
    0 < likelihood P d := prod_pos fun r _ => p.1 (d r)

omit [Fintype I] in
lemma product_mass (f : A → ℝ) (n : ℕ) :
    ∑ d : Fin n → A, likelihood f d = (∑ a, f a)^n := by
  simpa [likelihood] using (Fintype.prod_sum (κ := fun _ : Fin n => A) (fun _ => f)).symm

omit [Fintype I] in
lemma likelihood_mass (p : PositiveMass P) (n : ℕ) : PositiveMass (@likelihood A n P) :=
  ⟨likelihood_pos p,by rw [product_mass,p.2,one_pow]⟩

lemma contribution_le (p : ∀ i, PositiveMass (R i)) (u : ∀ i, 0 < π i)
    (d : Fin n → A) (i : I) :
    π i * likelihood (R i) d ≤ evidence π R d :=
  single_le_sum (f := fun j => π j * likelihood (R j) d)
    (fun j _ => (mul_pos (u j) (likelihood_pos (p j) d)).le) (mem_univ _)

lemma evidence_pos [Nonempty I] (p : ∀ i, PositiveMass (R i)) (u : ∀ i, 0 < π i)
    (d : Fin n → A) : 0 < evidence π R d :=
  sum_pos (fun j _ => mul_pos (u j) (likelihood_pos (p j) d)) univ_nonempty

lemma posterior_mass [Nonempty I] (p : ∀ i, PositiveMass (R i)) (u : ∀ i, 0 < π i)
    (d : Fin n → A) : PositiveMass (posterior π R d) := by
  have h := evidence_pos p u d
  refine ⟨fun j => div_pos (mul_pos (u j) (likelihood_pos (p j) d)) h,?_⟩
  unfold posterior
  rw [← sum_div]
  exact div_self h.ne'

omit [Fintype I] in
lemma affinity_gap (p : PositiveMass P) (q : PositiveMass Q) (v : P ≠ Q) :
    affinity P Q < 1 := by
  obtain ⟨a,b⟩ := Function.ne_iff.mp v
  have t : Real.sqrt (P a) ≠ Real.sqrt (Q a) := fun g => b (by
    rw [← Real.sq_sqrt (p.1 a).le,← Real.sq_sqrt (q.1 a).le,g])
  have l : 0 < ∑ x, (Real.sqrt (P x) - Real.sqrt (Q x))^2 := by
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨a,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr t)⟩
  have c (x : A) : (Real.sqrt (P x) - Real.sqrt (Q x))^2 =
      P x + Q x - 2 * (Real.sqrt (P x) * Real.sqrt (Q x)) := by
    rw [sub_sq,Real.sq_sqrt (p.1 x).le,Real.sq_sqrt (q.1 x).le]
    ring
  simp only [c,sum_sub_distrib,sum_add_distrib,p.2,q.2,← mul_sum] at l
  unfold affinity
  linarith

lemma posterior_bound (p : ∀ i, PositiveMass (R i)) (u : ∀ i, 0 < π i)
    (i j : I) (d : Fin n → A) :
    likelihood (R i) d * posterior π R d j ≤ Real.sqrt (π j / π i) *
      (Real.sqrt (likelihood (R i) d) * Real.sqrt (likelihood (R j) d)) := by
  let _ : Nonempty I := ⟨i⟩
  have a := likelihood_pos (p i) d
  have b := likelihood_pos (p j) d
  have c := evidence_pos p u d
  have t : 0 < π i := u i
  have z := (posterior_mass p u d).1 j
  have h : posterior π R d j ≤ 1 := (div_le_one c).mpr (contribution_le p u d j)
  have k : posterior π R d j ≤ (π j * likelihood (R j) d) / (π i * likelihood (R i) d) :=
    div_le_div_of_nonneg_left (mul_pos (u j) b).le (mul_pos t a) (contribution_le p u d i)
  have l : posterior π R d j ^ 2 ≤ (π j * likelihood (R j) d) / (π i * likelihood (R i) d) := by
    rw [sq]
    exact (mul_le_of_le_one_right z.le h).trans k
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt a.le,Real.sq_sqrt b.le,
    Real.sq_sqrt (div_pos (u j) t).le]
  apply (mul_le_mul_of_nonneg_left l (sq_nonneg _)).trans
  exact le_of_eq (by field_simp)

omit [Fintype I] in
lemma affinity_power (p : PositiveMass P) (q : PositiveMass Q) (n : ℕ) :
    (∑ d : Fin n → A, Real.sqrt (likelihood P d) * Real.sqrt (likelihood Q d)) =
      (affinity P Q)^n := by
  rw [affinity,← product_mass]
  refine sum_congr rfl fun d _ => ?_
  rw [likelihood,likelihood,likelihood,Real.sqrt_prod _ (fun _ _ => (p.1 _).le),
    Real.sqrt_prod _ (fun _ _ => (q.1 _).le),prod_mul_distrib]

/-- `thm:bayes` Posterior odds on aliases and exponential contraction off the true law. -/
theorem Proof.bayes {A I : Type} [Fintype A] [Fintype I]
    (R : I → A → ℝ) (p : ∀ i, PositiveMass (R i))
    (π : I → ℝ) (u : ∀ i, 0 < π i) (i j : I) (n : ℕ) :
    PositiveMass (@likelihood A n (R i)) ∧
    (∀ d : Fin n → A, PositiveMass (posterior π R d)) ∧
    (R i = R j → ∀ d : Fin n → A, posterior π R d j / posterior π R d i = π j / π i) ∧
    (R i ≠ R j → affinity (R i) (R j) < 1 ∧
      (∑ d : Fin n → A, likelihood (R i) d * posterior π R d j) ≤
        Real.sqrt (π j / π i) * (affinity (R i) (R j))^n) := by
  let _ : Nonempty I := ⟨i⟩
  refine ⟨likelihood_mass (p i) _,posterior_mass p u,fun v d => ?_,
    fun v => ⟨affinity_gap (p i) (p j) v,?_⟩⟩
  · have b := likelihood_pos (p j) d
    have a := evidence_pos p u d
    have c := u i
    rw [posterior,posterior,v]
    field_simp
  rw [← affinity_power (p i) (p j),mul_sum]
  exact sum_le_sum fun d _ => posterior_bound p u i j d

end
end DistanceMoments
