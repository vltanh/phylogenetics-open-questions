module

public import FixedTierMixing.Harmonic

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V T : Type*} [Fintype V] [Fintype T]
  {P : Kernel V} {μ : V → ℝ} {B : ℝ} {J : T → V} {A : V → T → ℝ}

lemma induced_green (μ : V → ℝ) (j : Function.Injective J)
    (ha : Hitting P J A) (f g : T → ℝ) :
    green P μ (extension A f) (extension A g) =
    green (induced P J A) (μ ∘ J) f g := by
  unfold green
  rw [← sum_subset (subset_univ (univ.image J)) ?_,sum_image j.injOn]
  · refine sum_congr rfl fun t _ => ?_
    rw [on_boundary ha,on_boundary ha,act_extension]
    rfl
  · intro x _ hx
    have h : x ∉ Set.range J := fun ⟨t,e⟩ => hx (mem_image.mpr ⟨_,mem_univ t,e⟩)
    rw [harmonic_extension ha _ _ h,sub_self,mul_zero]

lemma green_atom (K : Kernel T) (ν : T → ℝ) (s t : T) (ne : s ≠ t) :
    green K ν (fun z => if z = t then 1 else 0) (fun z => if z = s then 1 else 0) =
      -(ν s * K s t) := by
  unfold green
  rw [sum_eq_single s]
  · simp [act,ne]
  · intro z _ h
    simp [h]
  · simp

lemma induced_reversible (p : Reversible P μ) (comp : Comparison P μ B)
    [Nonempty T] (j : Function.Injective J) (ha : Hitting P J A) :
    Reversible (induced P J A) (μ ∘ J) := by
  refine ⟨induced_markov p comp ha,fun _ => p.full _,?_⟩
  intro s t
  by_cases h : s = t
  · rw [h]
  apply neg_injective
  rw [← green_atom _ _ _ _ h,← green_atom _ _ _ _ (Ne.symm h),← induced_green _ j ha,
    ← induced_green _ j ha]
  exact green_symm p _ _

lemma induced_second (p : Reversible P μ) (j : Function.Injective J)
    (ha : Hitting P J A) (f : T → ℝ) (c : ℝ) :
    second (μ ∘ J) (fun t => f t - c) ≤ second μ (fun x => extension A f x - c) := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image J))
    (f := fun x => μ x * (extension A f x - c)^2)
    (fun x _ _ => mul_nonneg (p.full x).le (sq_nonneg _)))
  rw [sum_image j.injOn]
  simp_rw [on_boundary ha]
  exact le_rfl

/-- `thm:trace` -/
theorem induced_comparison {V T : Type*} [Fintype V] [Fintype T] [Nonempty T]
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (B : ℝ) (comp : Comparison P μ B)
    (J : T → V) (j : Function.Injective J) (A : V → T → ℝ) (ha : Hitting P J A) :
    Reversible (induced P J A) (μ ∘ J) ∧
    (∀ t, P (J t) (J t) ≤ induced P J A t t) ∧
    (∀ f, energy P μ (extension A f) = energy (induced P J A) (μ ∘ J) f) ∧
    Comparison (induced P J A) (μ ∘ J) B := by
  have q := induced_reversible p comp j ha
  have h (f) : energy P μ (extension A f) = energy (induced P J A) (μ ∘ J) f := by
    rw [← green_energy p,induced_green μ j ha,green_energy q]
  refine ⟨q,induced_hold p comp ha,h,?_⟩
  intro f
  obtain ⟨c,hc⟩ := comp (extension A f)
  rw [h] at hc
  exact ⟨c,(induced_second p j ha f c).trans hc⟩

end FixedTierMixing.Proof
