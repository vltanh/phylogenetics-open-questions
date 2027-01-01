module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Pi

/-! # Separating response coefficients along a fixed profile of rates -/

@[expose] public noncomputable section

open Finset Polynomial Filter Topology

namespace CasterGTR

variable {ι : Type*} [Fintype ι]

/-- At the pole of a nonzero rate, only its summand survives in the numerator.
Evaluation at the origin determines the contribution of the zero rate. -/
private theorem resolvent_numerator_ne_zero (s : Finset ℝ) (d : ℝ → ℝ) {t : ℝ}
    (h : ∑ a ∈ s, d a * Real.exp (-a*t) ≠ 0) :
    (∑ a ∈ s, C (d a) * ∏ b ∈ s.erase a, (1 + X * C b)) ≠ 0 := by
  intro he
  have vanish (r : ℝ) : ∑ a ∈ s, d a * ∏ b ∈ s.erase a, (1 + r*b) = 0 := by
    simpa only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_one, eval_X,
      eval_zero] using congrArg (eval r) he
  have coeff_zero (a : ℝ) (ha : a ∈ s) (hne : a ≠ 0) : d a = 0 := by
    have hp := vanish (-a⁻¹)
    rw [sum_eq_single_of_mem a ha] at hp
    · refine (mul_eq_zero.mp hp).resolve_right (prod_ne_zero_iff.mpr ?_)
      intro b hb
      rw [neg_mul, ← sub_eq_add_neg, sub_ne_zero, ne_comm]
      exact fun heq => (ne_of_mem_erase hb) ((inv_mul_eq_one₀ hne).mp heq).symm
    · intro b _ hba
      rw [prod_eq_zero (mem_erase.mpr ⟨hba.symm, ha⟩) (by simp [hne]), mul_zero]
  apply h
  calc
    _ = ∑ a ∈ s, d a := by
      refine sum_congr rfl fun a ha => ?_
      by_cases h0 : a = 0
      · simp [h0]
      · simp [coeff_zero a ha h0]
    _ = 0 := by simpa using vanish 0

/-- Group equal rates before clearing denominators. Any exceptional argument
is a root of the resulting numerator or of the common denominator. -/
theorem finite_bad_resolvent (c x : ι → ℝ)
    (h : ∃ t : ℝ, ∑ i, c i * Real.exp (-x i*t) ≠ 0) :
    {r : ℝ | (∑ i, c i / (1+r*x i)) = 0}.Finite := by
  let s := univ.image x
  let d := fun a => ∑ i with x i = a, c i
  have group (g : ℝ → ℝ) : ∑ a ∈ s, d a * g a = ∑ i, c i * g (x i) := by
    refine sum_image' _ (fun i _ => ?_)
    unfold d
    rw [sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [(mem_filter.mp hj).2]
  obtain ⟨t, ht⟩ := h
  have hp := resolvent_numerator_ne_zero s d (t := t) (by
    rw [group]
    exact ht)
  have hq : (∏ a ∈ s, (1 + X * C a)) ≠ 0 := by
    intro he
    have h0 := congrArg (eval 0) he
    simp [eval_prod] at h0
  refine ((finite_setOfPred_isRoot hp).union (finite_setOfPred_isRoot hq)).subset ?_
  intro r hr
  by_cases he : (∏ a ∈ s, (1+r*a)) = 0
  · right
    simpa only [Set.mem_ofPred_eq, IsRoot, eval_prod, eval_add, eval_one, eval_mul, eval_X,
      eval_C] using he
  left
  have hz : ∑ a ∈ s, d a * (1+r*a)⁻¹ = 0 := by
    rw [group]
    simpa only [Set.mem_ofPred_eq, div_eq_mul_inv] using hr
  simp only [IsRoot, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_one, eval_X]
  calc
    _ = (∑ a ∈ s, d a * (1+r*a)⁻¹) * ∏ a ∈ s, (1+r*a) := by
      rw [sum_mul]
      refine sum_congr rfl fun a ha => ?_
      rw [← mul_prod_erase s _ ha, ← mul_assoc, mul_assoc (d a),
        inv_mul_cancel₀ (prod_ne_zero_iff.mp he a ha), mul_one]
    _ = 0 := by rw [hz, zero_mul]

/-- The vector with entries `t ^ i * b` stays in the prescribed box near `t = 1`.
Coincidence of distinct weighted sums requires a root of a nonzero polynomial. Paper `lem:separate`. -/
theorem exists_terminal {l u : ℝ} (hl : 0 < l) (hl' : l < u)
    {f : ι → ℝ} (hf : Function.Injective f) :
    ∃ v : Fin 4 → ℝ, (∀ i, v i ∈ Set.Ioo l u) ∧
      Function.Injective (fun m : Fin 4 → ι => ∑ i, f (m i) * v i) := by
  obtain ⟨b, hbl, hbu⟩ := exists_between hl'
  let p (m : Fin 4 → ι) := ∑ i : Fin 4, C (f (m i)) * X ^ i.val
  have hp : Function.Injective p := by
    intro m n he
    funext i
    apply hf
    simpa [p, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using
      congrArg (fun q : ℝ[X] => q.coeff i.val) he
  have hsep : ∀ᶠ t in cofinite, ∀ m n, (p m).eval t = (p n).eval t → m = n := by
    refine eventually_all.mpr fun m => eventually_all.mpr fun n => ?_
    by_cases hmn : m = n
    · exact Eventually.of_forall fun _ _ => hmn
    apply eventually_cofinite.mpr
    refine (finite_setOfPred_isRoot (sub_ne_zero.mpr (hp.ne hmn))).subset ?_
    intro t ht
    rw [Set.mem_ofPred_eq, IsRoot, eval_sub, sub_eq_zero]
    by_contra hne
    exact ht fun he => (hne he).elim
  have hbox : ∀ᶠ t in 𝓝 (1 : ℝ), ∀ i : Fin 4, t ^ i.val * b ∈ Set.Ioo l u := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun t : ℝ => t ^ i.val * b) := (continuous_pow _).mul continuous_const
    apply hc.continuousAt.tendsto.eventually_mem
    simpa only [one_pow, one_mul] using Ioo_mem_nhds hbl hbu
  obtain ⟨t, ht, ht'⟩ := ((hbox.filter_mono nhdsWithin_le_nhds).and
    (hsep.filter_mono (nhdsNE_le_cofinite 1))).exists
  refine ⟨fun i => t ^ i.val * b, ht, ?_⟩
  intro m n he
  apply ht' m n
  apply mul_right_cancel₀ (hl.trans hbl).ne'
  simpa only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sum_mul, mul_assoc] using he

omit [Fintype ι] in
/-- Translation by one multiplies each exponential by its own character value.
Subtracting a multiple of the original identity eliminates a chosen summand. -/
private theorem isolate_exp (s : Finset ι) {x c : ι → ℝ} {w z : ℝ}
    (hdis : ∀ i ∈ s, x i ≠ w)
    (h : ∀ t : ℝ, 0 < t → z * Real.exp (-w*t) + ∑ i ∈ s, c i * Real.exp (-x i*t) = 0) :
    z = 0 := by
  classical
  induction s using Finset.induction_on generalizing c z with
  | empty => simpa [Real.exp_ne_zero] using h 1 one_pos
  | @insert a s ha ih =>
    let d (y : ℝ) := Real.exp (-y) - Real.exp (-x a)
    have hd : d w ≠ 0 := by
      intro he
      exact hdis a (mem_insert_self a s)
        (neg_injective (Real.exp_injective (sub_eq_zero.mp he))).symm
    suffices hz : z * d w = 0 from (mul_eq_zero.mp hz).resolve_right hd
    apply ih (c := fun i => c i * d (x i)) (fun i hi => hdis i (mem_insert_of_mem hi))
    intro t ht
    have shift (k y : ℝ) :
        k * d y * Real.exp (-y*t) =
          k * Real.exp (-y*(t+1)) - k * Real.exp (-y*t) * Real.exp (-x a) := by
      unfold d
      rw [mul_right_comm, mul_sub, mul_add, mul_one, Real.exp_add, ← mul_assoc]
    calc
      _ = z * d w * Real.exp (-w*t) +
          ∑ i ∈ insert a s, c i * d (x i) * Real.exp (-x i*t) := by
        simp [sum_insert ha, d]
      _ = 0 := by
        simp only [shift, sum_sub_distrib, ← sum_mul, sub_add_sub_comm, ← add_mul,
          h (t+1) (add_pos ht one_pos), h t ht, zero_mul, sub_self]

/-- Exponentials at distinct rates are linearly independent on the positive ray. -/
theorem exp_coefficients {x c : ι → ℝ} (hx : Function.Injective x)
    (h : ∀ t : ℝ, 0 < t → ∑ i, c i * Real.exp (-x i*t) = 0) : ∀ i, c i = 0 := by
  classical
  intro i
  refine isolate_exp (univ.erase i) (x := x) (c := c) (w := x i)
    (fun _ hj => hx.ne (ne_of_mem_erase hj)) ?_
  intro t ht
  rw [add_sum_erase _ (fun j => c j * Real.exp (-x j*t)) (mem_univ i), h t ht]

/-- A rate occurring in isolation has a unique coefficient even when other rates repeat. -/
theorem exp_distinguished {x c : ι → ℝ} {w z : ℝ} (hdis : ∀ i, x i ≠ w)
    (h : ∀ t : ℝ, 0 < t → z * Real.exp (-w*t) + ∑ i, c i * Real.exp (-x i*t) = 0) :
    z = 0 := by
  exact isolate_exp univ (fun i _ => hdis i) h

end CasterGTR
