module

public import ContinuousLikelihood.Frequencies

@[expose] public noncomputable section

namespace ContinuousLikelihood

open Finset

/-- A second moment transfers a positive probability from a local alternative.  Paper `lem:local`. -/
theorem transfer_event {Ω : Type} [Fintype Ω] {k : ℕ} (p q : Law Ω)
    (hp : ∀ y, 0 < p y) (C : ℝ) (hk : 0 < k)
    (hchi : ∑ y, q y ^ 2 / p y ≤ 1 + C / k)
    (E : Set (Fin k → Ω)) (he : 1 / 2 ≤ independentMass q E) :
    Real.exp (-C) / 4 ≤ independentMass p E := by
  classical
  let s := univ.filter (fun x => x ∈ E)
  have pos (x : Fin k → Ω) : 0 < likelihood p x := prod_pos fun _ _ => hp _
  have cs : independentMass q E ^ 2 ≤
      independentMass p E * ∑ x ∈ s, likelihood q x ^ 2 / likelihood p x := by
    have cancel (x : Fin k → Ω) :
        Real.sqrt (likelihood p x) * (likelihood q x / Real.sqrt (likelihood p x)) =
          likelihood q x :=
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (pos x)).ne'
    simpa only [cancel, div_pow, Real.sq_sqrt (pos _).le, independentMass, s] using
      sum_mul_sq_le_sq_mul_sq s (fun x => Real.sqrt (likelihood p x))
        (fun x => likelihood q x / Real.sqrt (likelihood p x))
  have moment : ∑ x ∈ s, likelihood q x ^ 2 / likelihood p x ≤ Real.exp C := by
    calc
      _ ≤ ∑ x : Fin k → Ω, likelihood q x ^ 2 / likelihood p x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ s) fun x _ _ =>
          div_nonneg (sq_nonneg _) (pos x).le
      _ = (∑ y, q y ^ 2 / p y) ^ k := by
        unfold likelihood
        simp_rw [← prod_pow, ← prod_div_distrib]
        rw [← Fintype.prod_sum (fun (_ : Fin k) (y : Ω) => q y ^ 2 / p y)]
        simp
      _ ≤ Real.exp (C / k) ^ k := by
        apply pow_le_pow_left₀ (sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (hp y).le)
        exact hchi.trans (by rw [add_comm]; exact Real.add_one_le_exp _)
      _ = Real.exp C := by
        rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ (by positivity)]
  have mass : 0 ≤ independentMass p E := sum_nonneg fun x _ => (pos x).le
  calc
    Real.exp (-C) / 4 = (1 / 2 : ℝ) ^ 2 / Real.exp C := by rw [Real.exp_neg]; ring
    _ ≤ independentMass p E := by
      apply (div_le_iff₀ (Real.exp_pos C)).mpr
      exact (pow_le_pow_left₀ (by norm_num) he 2).trans
        (cs.trans (mul_le_mul_of_nonneg_left moment mass))

end ContinuousLikelihood
