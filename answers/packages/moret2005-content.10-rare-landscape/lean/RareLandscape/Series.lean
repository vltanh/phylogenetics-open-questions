module

public import RareLandscape.Defs

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof


variable {S : Type*} [Fintype S] [DecidableEq S]
open scoped Matrix.Norms.Operator

lemma transition_sum (Q : Matrix S S ℝ) (g h : S) (t : ℝ) :
    HasSum (fun n : ℕ => t ^ n * ((Q ^ n) g h / n.factorial)) (Transition Q t g h) := by
  have hh := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)
  have hc : Continuous (fun M : Matrix S S ℝ => M g h) := by fun_prop
  have hl := (hc.tendsto _).comp hh
  simp only [Function.comp_def, Matrix.sum_apply, Matrix.smul_apply, smul_pow, smul_eq_mul] at hl
  exact (show HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (t ^ n * (Q ^ n) g h))
    (Transition Q t g h) from hl).congr_fun fun n => by ring

lemma transition_row (Q : Matrix S S ℝ) (hr : Rate Q) (t : ℝ) (g : S) :
    ∑ h, Transition Q t g h = 1 := by
  have h := hasSum_sum (s := univ) fun j _ => transition_sum Q g j t
  refine h.unique ((hasSum_ite_eq 0 1).congr_fun fun n => ?_)
  cases n with
  | zero => simp [Matrix.one_apply]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ, Matrix.mul_apply]
    rw [← mul_sum, ← sum_div, sum_comm]
    simp [← mul_sum, hr.2]

lemma transition_stationary (Q : Matrix S S ℝ) (π : S → ℝ) (hs : Stationary π Q)
    (t : ℝ) (g : S) : ∑ h, π h * Transition Q t h g = π g := by
  have h := hasSum_sum (s := univ) fun j _ => (transition_sum Q j g t).mul_left (π j)
  refine h.unique ((hasSum_ite_eq 0 (π g)).congr_fun fun n => ?_)
  cases n with
  | zero => simp [Matrix.one_apply]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ', Matrix.mul_apply, sum_div, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    trans (∑ h, π h * Q h j) * (t * t ^ n * (Q ^ n) j g / (n + 1).factorial)
    · rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    rw [hs, zero_mul]

lemma transition_add (Q : Matrix S S ℝ) (t s : ℝ) (g h : S) :
    Transition Q (t+s) g h = ∑ i, Transition Q t g i * Transition Q s i h := by
  simp only [Transition, add_smul, Matrix.exp_add_of_commute _ _
    (((Commute.refl Q).smul_left t).smul_right s), Matrix.mul_apply]

lemma transition_nonneg (Q : Matrix S S ℝ) (hr : Rate Q) (t : ℝ) (ht : 0 ≤ t) (g h : S) :
    0 ≤ Transition Q t g h := by
  let c := ∑ i, |t * Q i i|
  let M := t • Q + c • (1 : Matrix S S ℝ)
  have hn (i j : S) : 0 ≤ M i j := by
    by_cases hh : i = j
    · subst j
      have hh : |t * Q i i| ≤ c := single_le_sum (f := fun j => |t * Q j j|)
        (fun j _ => abs_nonneg _) (mem_univ i)
      simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq, mul_one]
      linarith [(abs_le.mp hh).1]
    simpa [M, hh] using mul_nonneg ht (hr.1 i j hh)
  have hp (n : ℕ) (i j : S) : 0 ≤ (M ^ n) i j := by
    induction n generalizing i with
    | zero => simp [Matrix.one_apply]; split <;> norm_num
    | succ n ih =>
      rw [pow_succ', Matrix.mul_apply]
      exact sum_nonneg fun k _ => mul_nonneg (hn i k) (ih k)
  have hz : 0 ≤ Transition M 1 g h :=
    HasSum.nonneg (fun i => mul_nonneg (by positivity) (div_nonneg (hp i g h) (by positivity)))
      (transition_sum M g h 1)
  have hc : NormedSpace.exp (c • (1 : Matrix S S ℝ)) = Real.exp c • (1 : Matrix S S ℝ) := by
    ext i j
    have hs := transition_sum (1 : Matrix S S ℝ) i j c
    rw [Real.exp_eq_exp_ℝ]
    refine hs.unique (((NormedSpace.expSeries_div_hasSum_exp c).mul_right
      ((1 : Matrix S S ℝ) i j)).congr_fun fun n => ?_)
    simp only [one_pow]
    ring
  rw [Transition, one_smul, show M = t • Q + c • (1 : Matrix S S ℝ) from rfl,
    Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right c),
    hc, Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul] at hz
  exact nonneg_of_mul_nonneg_right hz (Real.exp_pos _)

end RareLandscapeProof
