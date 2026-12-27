module
public import BipartitionCover.Defs
@[expose] public section
namespace BipartitionCover
open scoped BigOperators
variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]

lemma run_add (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (f g : Finset I → ℝ) (S : Finset I) :
    run μ hits k (fun R => f R + g R) S = run μ hits k f S + run μ hits k g S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih => simp only [run, ih, mul_add, Finset.sum_add_distrib]

lemma run_smul (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (c : ℝ) (f : Finset I → ℝ) (S : Finset I) :
    run μ hits k (fun R => c * f R) S = c * run μ hits k f S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
      simp only [run, ih]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring

lemma run_nonneg (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (f : Finset I → ℝ) (hf : ∀ S, 0 ≤ f S) (S : Finset I) :
    0 ≤ run μ hits k f S := by
  induction k generalizing S with
  | zero => exact hf S
  | succ k ih => exact Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (ih _)

lemma run_mono (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (f g : Finset I → ℝ) (h : ∀ S, f S ≤ g S) (S : Finset I) :
    run μ hits k f S ≤ run μ hits k g S := by
  induction k generalizing S with
  | zero => exact h S
  | succ k ih => exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (ih _) (μ.nonneg x)

lemma run_sum {J : Type*} (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (T : Finset J) (f : J → Finset I → ℝ) (S : Finset I) :
    run μ hits k (fun R => ∑ j ∈ T, f j R) S = ∑ j ∈ T, run μ hits k (f j) S := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      have := run_smul μ hits k 0 (fun _ => (0:ℝ)) S
      simpa using this
  | @insert j T hj ih => simp only [Finset.sum_insert hj, run_add, ih]

lemma run_mark (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (i : I) (S : Finset I) :
    run μ hits k (mark i) S = mark i S * (missingMass μ hits i)^k := by
  induction k generalizing S with
  | zero => simp [run]
  | succ k ih =>
      simp only [run, ih]
      by_cases hi : i ∈ S
      · have hm : ∀ x, mark i (S \ hits x) = if i ∉ hits x then 1 else 0 := by
          intro x; simp [mark, Finset.mem_sdiff, hi]
        have hmark : mark i S = 1 := by simp [mark, hi]
        simp only [hm, hmark, one_mul, pow_succ]
        unfold missingMass
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        ring
      · have hm : ∀ x, mark i (S \ hits x) = 0 := by
          intro x; simp [mark, Finset.mem_sdiff, hi]
        simp [hm, mark, hi]

lemma run_pair_mark (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (i j : I) (S : Finset I) :
    run μ hits k (fun R => mark i R * mark j R) S =
      mark i S * mark j S * (jointMissingMass μ hits i j)^k := by
  induction k generalizing S with
  | zero => simp [run]
  | succ k ih =>
      simp only [run, ih]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · have hm : ∀ x, mark i (S \ hits x) * mark j (S \ hits x) =
            if i ∉ hits x ∧ j ∉ hits x then 1 else 0 := by
          intro x
          by_cases hix : i ∈ hits x <;> by_cases hjx : j ∈ hits x <;>
            simp [mark, Finset.mem_sdiff, hi, hj, hix, hjx]
        have hmarkI : mark i S = 1 := by simp [mark, hi]
        have hmarkJ : mark j S = 1 := by simp [mark, hj]
        simp only [hm, hmarkI, hmarkJ, one_mul, pow_succ]
        unfold jointMissingMass
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        ring
      all_goals simp [mark, Finset.mem_sdiff, hi, hj]

lemma card_eq_sum_mark (S : Finset I) : (S.card:ℝ) = ∑ i, mark i S := by
  classical
  simp [mark, Finset.sum_ite]

/-- Exact first moment, with arbitrary dependence among targets within one locus. -/
theorem first_moment_formula (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) :
    firstMoment μ hits k = ∑ i, (missingMass μ hits i)^k := by
  unfold firstMoment
  simp_rw [card_eq_sum_mark]
  rw [run_sum]
  simp [run_mark, mark]

/-- Exact second moment from the actual iid deletion recursion. -/
theorem second_moment_formula (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) :
    secondMoment μ hits k = ∑ i, ∑ j, (jointMissingMass μ hits i j)^k := by
  unfold secondMoment
  have hc : ∀ S : Finset I, (S.card:ℝ)^2 = ∑ i, ∑ j, mark i S * mark j S := by
    intro S; rw [card_eq_sum_mark, pow_two, Finset.sum_mul_sum]
  simp_rw [hc]
  rw [run_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [run_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [run_pair_mark]
  simp [mark]

lemma missing_nonneg (μ : FiniteLaw Ω) (hits : Ω → Finset I) (i : I) :
    0 ≤ missingMass μ hits i := by
  unfold missingMass
  exact Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (by split <;> norm_num)

lemma joint_missing_nonneg (μ : FiniteLaw Ω) (hits : Ω → Finset I) (i j : I) :
    0 ≤ jointMissingMass μ hits i j := by
  unfold jointMissingMass
  exact Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (by split <;> norm_num)

lemma joint_missing_diag (μ : FiniteLaw Ω) (hits : Ω → Finset I) (i : I) :
    jointMissingMass μ hits i i = missingMass μ hits i := by
  simp [jointMissingMass, missingMass]

/-- The exact union bound for independent loci. -/
theorem cover_union_bound (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) :
    failure μ hits k ≤ ∑ i, (missingMass μ hits i)^k := by
  rw [← first_moment_formula]
  unfold failure firstMoment
  apply run_mono
  intro S
  by_cases hS : S = ∅
  · simp [failurePayoff, hS]
  · have hc : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    simp only [failurePayoff, if_neg hS]
    exact_mod_cast hc

/-- Branch-length-independent cap once a per-target probability floor is supplied. -/
theorem cover_uniform_bound (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (ρ : ℝ) (hρ : 0 ≤ 1-ρ)
    (hfloor : ∀ i, missingMass μ hits i ≤ 1-ρ) :
    failure μ hits k ≤ (Fintype.card I:ℝ) * (1-ρ)^k := by
  apply le_trans (cover_union_bound μ hits k)
  calc
    (∑ i, (missingMass μ hits i)^k) ≤ ∑ _i : I, (1-ρ)^k :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (missing_nonneg μ hits i) (hfloor i) k
    _ = _ := by simp

/-- The iid experiment is a positive linear functional on terminal missing sets. -/
def runFunctional (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) :
    PositiveFunctional (Finset I) where
  apply f := run μ hits k f Finset.univ
  add f g := run_add μ hits k f g Finset.univ
  smul c f := run_smul μ hits k c f Finset.univ
  nonneg f hf := run_nonneg μ hits k f hf Finset.univ

end BipartitionCover
