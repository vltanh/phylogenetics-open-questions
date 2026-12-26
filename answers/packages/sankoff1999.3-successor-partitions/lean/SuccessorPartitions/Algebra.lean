module

public import SuccessorPartitions.Defs

@[expose] public section

namespace SuccessorPartitions

open scoped BigOperators

/-- Finite partition-lattice inversion recovers the scaled forest weights. -/
theorem inversion (n K : ℕ) (weights : Partition n → ℝ) (pi : Partition n) :
    inverted n (configuration n K weights) pi =
      (K : ℝ) ^ (-(pi.parts.card : ℤ)) * weights pi := by
  classical
  exact (IncidenceAlgebra.moebius_inversion_bot
    (fun tau : Partition n => (K : ℝ) ^ (-(tau.parts.card : ℤ)) * weights tau)
    (configuration n K weights) (fun _ => rfl) pi).symm

/-- Uniform equal-input transition matrices multiply by multiplying retention probabilities. -/
theorem path_composition (K : Nat) (positive : 0 < K) (u v : ℝ) (a c : Fin K) :
    (∑ b : Fin K, transition K u a b * transition K v b c) =
      transition K (u * v) a c := by
  classical
  have hK : (K : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  change (∑ b : Fin K, ((if a = b then u else 0) + (1 - u) / (K : ℝ)) *
    ((if b = c then v else 0) + (1 - v) / (K : ℝ))) =
    (if a = c then u * v else 0) + (1 - u * v) / (K : ℝ)
  simp only [add_mul,mul_add,Finset.sum_add_distrib]
  have h₁ : (∑ b : Fin K, (if a = b then u else 0) * (if b = c then v else 0)) =
      if a = c then u * v else 0 := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_ite,mul_zero]
  have h₂ : (∑ b : Fin K, (if a = b then u else 0) * ((1 - v) / (K : ℝ))) =
      u * ((1 - v) / (K : ℝ)) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ h
      simp [Ne.symm h]
    · simp
  have h₃ : (∑ b : Fin K, ((1 - u) / (K : ℝ)) * (if b = c then v else 0)) =
      ((1 - u) / (K : ℝ)) * v := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ h
      simp [h]
    · simp
  rw [h₁,h₂,h₃,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

/-- Positive matching quartet mass distinguishes its pairing in a finite mixture. -/
theorem quartet_positive_mixture (K : Nat)
    (slots : Finset Nat) (w ua ub uc ud ui : Nat → ℝ)
    (sameTopology : Fin 3) (contrast : Nat → Fin 3 → ℝ)
    (law : ∀ s ∈ slots, ∀ q, contrast s q =
      if q = sameTopology then quartetExpression K (ua s) (ub s) (uc s) (ud s) (ui s) else 0)
    (meanPositive : 0 < ∑ s ∈ slots,
      w s * quartetExpression K (ua s) (ub s) (uc s) (ud s) (ui s)) (q : Fin 3) :
    (0 < ∑ s ∈ slots, w s * contrast s q) ↔ q = sameTopology := by
  by_cases h : q = sameTopology
  · have eq : (∑ s ∈ slots, w s * contrast s q) =
        ∑ s ∈ slots, w s * quartetExpression K (ua s) (ub s) (uc s) (ud s) (ui s) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [law s hs q,ite_eq_left h]
    exact ⟨fun _ => h,fun _ => eq ▸ meanPositive⟩
  · have eq : (∑ s ∈ slots, w s * contrast s q) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      rw [law s hs q,ite_eq_right h,mul_zero]
    simp [eq,h]

end SuccessorPartitions
