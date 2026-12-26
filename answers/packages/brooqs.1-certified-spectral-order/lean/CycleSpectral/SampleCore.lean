module

public import CycleSpectral.SampleTail

@[expose] public noncomputable section

namespace CycleSpectral

open Finset MeasureTheory ProbabilityTheory

lemma entrywise_centered {d : ℕ} (F G : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (h : ∀ i j, |F i j - G i j| ≤ t) : CenteredError F G (d * t) := by
  intro w _
  have ha (i : Fin d) :
      applyMatrix (F-G) w i * applyMatrix (F-G) w i ≤ (d * t^2) * dot w w := by
    rw [← pow_two]
    refine (sum_mul_sq_le_sq_mul_sq univ (fun j => (F-G) i j) w).trans ?_
    have hb : ∑ j, (F-G) i j ^ 2 ≤ d * t ^ 2 := by
      simpa using sum_le_card_nsmul univ (fun j => (F-G) i j ^ 2) (t ^ 2)
        (fun j _ => sq_le_sq.mpr ((h i j).trans (le_abs_self t)))
    simp only [dot,← pow_two]
    exact mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => sq_nonneg _)
  refine (sum_le_sum (s := univ) (fun i _ => ha i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma sample_symmetric {d m : ℕ} (X : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ k, SymmetricConstant (X k)) :
    SymmetricConstant (fun i j => (∑ k, X k i j) / (m : ℝ)) := by
  choose ρ hρ using fun k => (h k).2
  constructor
  · intro i j
    exact congrArg (· / (m : ℝ)) (sum_congr rfl fun k _ => (h k).1 i j)
  refine ⟨(∑ k, ρ k) / (m : ℝ),fun i => ?_⟩
  rw [← sum_div,sum_comm]
  exact congrArg (· / (m : ℝ)) (sum_congr rfl fun k _ => hρ k i)

/-- The finite gene bound for independent bounded matrix measurements. -/
lemma sample_given_stability {d m : ℕ} (hd : 4 ≤ d) (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (F : Matrix (Fin d) (Fin d) ℝ)
    (hmeans : ∀ k i j, (∫ ω, X k ω i j ∂μ) = F i j)
    (hrange : ∀ k ω i j, 0 ≤ X k ω i j ∧ X k ω i j ≤ ((d-2).choose 2 : ℝ))
    (hdiag : ∀ k ω i, X k ω i i = 0)
    (hmat : ∀ k ω, SymmetricConstant (X k ω))
     (order : Equiv.Perm (Fin d)) (δ η : ℝ)
    (hδ : 0 < δ) (hη : 0 < η)
    (stable : ∀ (G : Matrix (Fin d) (Fin d) ℝ), SymmetricConstant G →
      ∀ e, 0 ≤ e → CenteredError F G e → e < δ*η/(4+η) → Recovers G order) :
    (μ {ω | ¬Recovers (fun i j => (∑ k, X k ω i j) / (m : ℝ)) order}).toReal ≤
      HoeffdingBound d m δ η := by
  let B : ℝ := (d-2).choose 2
  let t := δ * η / (((d-1 : ℕ) : ℝ) * (8 + 2*η))
  have hb : 0 < B := by unfold B; exact_mod_cast Nat.choose_pos (by omega : 2 ≤ d-2)
  have hn : 0 < ((d-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d-1 by omega)
  have ht : 0 < t := by unfold t; positivity
  have hg : d * t < δ * η / (4+η) := by
    have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
    unfold t
    rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    have hd1 : 0 < (d : ℝ) - 1 := by linarith
    rw [show (8:ℝ) + 2*η = 2 * (4+η) by ring]
    field_simp
    linarith
  have h := matrix_tail μ hm X hX hi F B t hb ht hmeans hrange hdiag (fun k ω => (hmat k ω).1)
  have he : t / B = δ * η / (((d-1 : ℕ) : ℝ) * (8 + 2*η) * ((d-2).choose 2 : ℝ)) :=
    by unfold t B; rw [div_div]
  rw [he] at h
  refine le_trans (measureReal_mono ?_) h
  intro ω hω
  by_contra hn'
  simp only [Set.mem_ofPred_eq,not_exists,not_le] at hn'
  exact hω (stable _ (sample_symmetric _ (fun k => hmat k ω))
    _ (by positivity : 0 ≤ d * t)
    (entrywise_centered F _ t (fun i j => (hn' i j).le)) hg)

end CycleSpectral
