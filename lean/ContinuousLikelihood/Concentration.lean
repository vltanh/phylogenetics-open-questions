module

public import ContinuousLikelihood.Frequencies
public import ContinuousLikelihood.Ratio

@[expose] public noncomputable section

namespace ContinuousLikelihood

open Finset

private theorem coordinate_moment {Ω : Type} [Fintype Ω] {k : ℕ} (q f : Law Ω)
    (hq : ProbabilityLaw q) (hf : ∑ z, q z * f z = 0) (i j : Fin k) :
    (∑ x : Fin k → Ω, likelihood q x * (f (x i) * f (x j))) =
      if i = j then ∑ z, q z * (f z * f z) else 0 := by
  let weights (l : Fin k) (z : Ω) :=
    q z * ((if l = i then f z else 1) * (if l = j then f z else 1))
  have factor (x : Fin k → Ω) :
      likelihood q x * (f (x i) * f (x j)) = ∏ l, weights l (x l) := by
    simp only [weights, likelihood, prod_mul_distrib, Fintype.prod_ite_eq']
  simp_rw [factor]
  rw [← Fintype.prod_sum weights]
  split_ifs with hij
  · subst j
    rw [Fintype.prod_eq_single i]
    · simp [weights]
    · intro l hl
      simp [weights, hl, hq.2]
  · apply prod_eq_zero (mem_univ i)
    simp [weights, hij, hf]

private theorem tally_variance {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (q : Law Ω) (hq : ProbabilityLaw q) (y : Ω) :
    (∑ x : Fin k → Ω, likelihood q x * (tally x y - k * q y) ^ 2) =
      k * q y * (1 - q y) := by
  let f (z : Ω) := (if z = y then (1 : ℝ) else 0) - q y
  have hf : ∑ z, q z * f z = 0 := by
    simp [f, mul_sub, sum_sub_distrib, ← sum_mul, hq.2, mul_ite]
  have hf₂ : (∑ z, q z * (f z * f z)) = q y * (1 - q y) := by
    have expand (z : Ω) : q z * (f z * f z) =
        (if z = y then q z * (1 - 2 * q y) else 0) + q z * (q y) ^ 2 := by
      dsimp [f]
      split <;> ring
    simp_rw [expand]
    rw [sum_add_distrib, Fintype.sum_ite_eq' y, ← sum_mul, hq.2]
    ring
  have centered (x : Fin k → Ω) : tally x y - k * q y = ∑ i, f (x i) := by
    simp [tally, f, sum_sub_distrib]
  simp_rw [centered, sq, sum_mul_sum, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _i : Fin k, q y * (1 - q y) := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp_rw [coordinate_moment q f hq hf, hf₂]
      simp
    _ = _ := by simp [mul_assoc]

private theorem mean_residual {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (q : Law Ω) (hq : ProbabilityLaw q) (hpos : ∀ y, 0 < q y) :
    (∑ x : Fin k → Ω, likelihood q x * residual q x) ≤ k * (Fintype.card Ω : ℝ) := by
  unfold residual
  simp_rw [mul_sum, ← mul_div_assoc]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Ω, (k : ℝ) := by
      apply sum_le_sum
      intro y _
      rw [← sum_div, tally_variance q hq y]
      apply (div_le_iff₀ (hpos y)).mpr
      exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (hq.1 y))
        (sub_le_self _ (hq.1 y))
    _ = _ := by simp [mul_comm]

/-- Markov's inequality for the sum of the scaled squared frequency errors.  Paper `lem:local`. -/
theorem residual_mass {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ} (q : Law Ω)
    (hq : ProbabilityLaw q) (hpos : ∀ y, 0 < q y) (hk : 0 < k) :
    1 / 2 ≤ independentMass (k := k) q
      {x | residual q x ≤ 2 * k * (Fintype.card Ω : ℝ)} := by
  classical
  let t := (k : ℝ) * (Fintype.card Ω : ℝ)
  let E : Set (Fin k → Ω) := {x | residual q x ≤ 2 * k * (Fintype.card Ω : ℝ)}
  change 1 / 2 ≤ independentMass q E
  have ht : 0 < t := by
    obtain ⟨a, _, _⟩ := exists_ne_zero_of_sum_ne_zero (hq.2.trans_ne one_ne_zero)
    have hd : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨a⟩
    exact mul_pos (by exact_mod_cast hk) (by exact_mod_cast hd)
  have total : (∑ x : Fin k → Ω, likelihood q x) = 1 := by
    unfold likelihood
    rw [← Fintype.prod_sum (fun (_ : Fin k) => q)]
    simp [hq.2]
  have point (x : Fin k → Ω) :
      2 * t * (likelihood q x - (if x ∈ E then likelihood q x else 0)) ≤
        likelihood q x * residual q x := by
    have nn : 0 ≤ likelihood q x := prod_nonneg fun i _ => hq.1 (x i)
    split_ifs with h
    · rw [sub_self, mul_zero]
      exact mul_nonneg nn (sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (hq.1 y))
    · have large : 2 * t ≤ residual q x := by
        dsimp [t]
        rw [← mul_assoc]
        exact (lt_of_not_ge h).le
      rw [sub_zero, mul_comm]
      exact mul_le_mul_of_nonneg_left large nn
  have bound := (sum_le_sum (s := univ) fun x _ => point x).trans
    (mean_residual (k := k) q hq hpos)
  rw [← mul_sum, sum_sub_distrib, total, ← sum_filter] at bound
  change 2 * t * (1 - independentMass q E) ≤ t at bound
  apply le_of_mul_le_mul_left _ ht
  linarith

/-- On a fixed alphabet the overfit probability tends to zero for every
diverging log-likelihood tolerance. Paper `lem:fixed`. -/
theorem fixed_size_fit {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (q : Law Ω) (M : Set (Law Ω)) (W : ℝ) (hk : 0 < k) (hW : 0 < W)
    (hq : ProbabilityLaw q) (hpos : ∀ y, 0 < q y) (hm : ∀ z ∈ M, ProbabilityLaw z)
    (hne : M.Nonempty) :
    independentMass (k := k) q {x | Real.exp W * likelihood q x < score M x} ≤
      2 * (Fintype.card Ω : ℝ) / W := by
  classical
  let E := {x : Fin k → Ω | Real.exp W * likelihood q x < score M x}
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  let : Nonempty M := hne.to_subtype
  have point (x : Fin k → Ω) (hx : x ∈ E) : W * k ≤ 2 * residual q x := by
    by_contra! h
    have small := (div_lt_iff₀ kp).mpr h
    apply not_le_of_gt (show Real.exp W * likelihood q x < score M x from hx)
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨z, rfl⟩
    refine (residual_ratio q z.1 hq (hm _ z.2) hpos hk x).trans ?_
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => hq.1 _)
    exact Real.exp_le_exp.mpr ((sub_le_self _ (by positivity)).trans small.le)
  have large : independentMass q E * (W * k) ≤ 2 * (k * (Fintype.card Ω : ℝ)) := by
    unfold independentMass
    rw [sum_mul]
    calc
      _ ≤ ∑ x ∈ univ.filter (fun x => x ∈ E), 2 * (likelihood q x * residual q x) := by
        refine sum_le_sum fun x hx => ?_
        rw [mul_left_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (point x (mem_filter.mp hx).2)
          (prod_nonneg fun _ _ => hq.1 _)
      _ ≤ ∑ x : Fin k → Ω, 2 * (likelihood q x * residual q x) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => ?_
        exact mul_nonneg (by norm_num) (mul_nonneg (prod_nonneg fun _ _ => hq.1 _)
          (sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (hq.1 _)))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (mean_residual q hq hpos) (by norm_num)
  apply (le_div_iff₀ hW).mpr
  apply le_of_mul_le_mul_right _ kp
  rw [mul_assoc, mul_assoc, mul_comm (Fintype.card Ω : ℝ)]
  exact large

end ContinuousLikelihood
