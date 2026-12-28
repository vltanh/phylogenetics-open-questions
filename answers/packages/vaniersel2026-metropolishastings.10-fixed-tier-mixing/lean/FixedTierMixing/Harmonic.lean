module

public import FixedTierMixing.Dirichlet

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V T : Type*} [Fintype V] [Fintype T]
  {P : Kernel V} {μ : V → ℝ} {B : ℝ} {J : T → V} {A : V → T → ℝ}

lemma act_extension (P : Kernel V) (A : V → T → ℝ) (f : T → ℝ) (x : V) :
    act P (extension A f) x = ∑ t, act P (fun y => A y t) x * f t := by
  simp only [act,extension,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

lemma harmonic_extension (ha : Hitting P J A) (f : T → ℝ) (x : V) (hx : x ∉ Set.range J) :
    act P (extension A f) x = extension A f x := by
  rw [act_extension]
  exact sum_congr rfl fun t _ => by rw [ha.outside x hx]

lemma on_boundary (ha : Hitting P J A) (f : T → ℝ) (t : T) :
    extension A f (J t) = f t := by
  simp [extension,ha.boundary]

lemma harmonic_one (p : Reversible P μ) (comp : Comparison P μ B)
    [Nonempty T] (ha : Hitting P J A) :
    extension A (fun _ => 1) = fun _ => 1 := by
  apply bvp_injective p comp (Set.range J) (Set.range_nonempty J)
  ext x
  by_cases hx : x ∈ Set.range J
  · obtain ⟨t,rfl⟩ := hx
    simp [bvp,on_boundary ha]
  have h : act P (fun _ => 1) x = 1 := by simp [act,p.rows]
  simp [bvp,show ¬ ∃ y, J y = x from hx,harmonic_extension ha _ x hx,h]

/-- `lem:hitting` -/
theorem hitting_rows {V T : Type*} [Fintype V] [Fintype T] [Nonempty T]
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (B : ℝ) (comp : Comparison P μ B)
    (J : T → V) (A : V → T → ℝ) (ha : Hitting P J A) :
    (∀ x t, 0 ≤ A x t) ∧ (∀ x, ∑ t, A x t = 1) := by
  constructor
  · intro x t
    apply nonnegative_extension p comp (Set.range J) (Set.range_nonempty _)
      (fun y => A y t) _ (fun y h => ha.outside y h t) x
    rintro _ ⟨s,rfl⟩
    simp [ha.boundary]
    split <;> norm_num
  · intro x
    simpa [extension] using congrFun (harmonic_one p comp ha) x

omit [Fintype T] in
lemma induced_pos (p : Markov P) (pos : ∀ x t, 0 ≤ A x t) (t u : T) :
    0 ≤ induced P J A t u :=
  sum_nonneg fun y _ => mul_nonneg (p.pos _ y) (pos y u)

lemma induced_markov (p : Reversible P μ) (comp : Comparison P μ B)
    [Nonempty T] (ha : Hitting P J A) : Markov (induced P J A) := by
  obtain ⟨pos,rows⟩ := hitting_rows P μ p B comp J A ha
  refine ⟨induced_pos p.toMarkov pos,?_⟩
  intro t
  simp only [induced,act]
  rw [sum_comm]
  simp_rw [← mul_sum,rows,mul_one,p.rows]

lemma induced_hold (p : Reversible P μ) (comp : Comparison P μ B)
    [Nonempty T] (ha : Hitting P J A) (t : T) : P (J t) (J t) ≤ induced P J A t t := by
  obtain ⟨pos,_⟩ := hitting_rows P μ p B comp J A ha
  have h := single_le_sum (f := fun y => P (J t) y * A y t)
    (fun y _ => mul_nonneg (p.pos _ y) (pos y t)) (mem_univ (J t))
  rw [ha.boundary,ite_eq_left rfl,mul_one] at h
  exact h

end FixedTierMixing.Proof
