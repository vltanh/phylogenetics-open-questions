module
public import PathAdequacy.Tilt
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PathAdequacy
open Finset
open scoped Classical

variable {n m : ℕ}

theorem product_bound (p : Sample n m → ℝ) (g : Fin n → ℕ → ℝ)
    (nn : ∀ j r, 0 ≤ g j r)
    (each : ∀ (j : Fin n) (F : Sample n m → ℝ), (∀ x, 0 ≤ F x) → preserves j F →
      (∑ x, p x * F x * g j (tally (span j) x)) ≤ ∑ x, p x * F x)
    (s : Finset (Fin n)) :
    (∑ x, p x * ∏ j ∈ s, g j (tally (span j) x)) ≤ ∑ x, p x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    let F (x : Sample n m) := ∏ k ∈ s, g k (tally (span k) x)
    have ns (x) : 0 ≤ F x := prod_nonneg fun k _ => nn k _
    have inv : preserves j F := by
      intro i l x a b
      apply prod_congr rfl
      intro k hk
      have ne : k ≠ j := by rintro rfl; contradiction
      rw [(elsewhere j k ne i l x a b).1]
    refine le_trans (le_of_eq ?_) ((each j F ns inv).trans ih)
    apply sum_congr rfl
    intro x _
    rw [prod_insert hj, mul_comm (g j _),← mul_assoc]

theorem within_stratum (w : Obs n → ℝ) (hw : ∀ a, 0 ≤ w a) (hp : LocalBound w)
    (H : Sample n m → ℝ) (hn : ∀ x, 0 ≤ H x) (inv : ∀ j, preserves j H)
    (L R l : Fin n → ℕ) (c : Fin n → ℝ)
    (marg : ∀ j x, H x ≠ 0 → before j x = L j ∧ after j x = R j ∧
      (occupies j x : ℝ) = L j + (R j:ℝ) + 2*c j)
    (lo : ∀ j, 0 ≤ c j + l j)
    (bottom : ∀ j x, H x ≠ 0 → l j ≤ tally (span j) x)
    (b g : Fin n → ℕ → ℝ)
    (pos : ∀ j, ∀ k ∈ Icc (l j) (min (L j) (R j)), 0 < b j k)
    (recurrence : ∀ j k, l j ≤ k → k < min (L j) (R j) →
       b j (k+1) * (2 * (k+1:ℝ) * (c j+k+1)) = b j k * ((L j-k:ℝ)*(R j-k:ℝ)))
    (nn : ∀ j r, 0 ≤ g j r) (mon : ∀ j, Monotone (g j))
    (bound : ∀ j, (∑ k ∈ Icc (l j) (min (L j) (R j)), b j k * g j k) ≤
       ∑ k ∈ Icc (l j) (min (L j) (R j)), b j k) :
    (∑ x, productLaw w x * H x * ∏ j, g j (tally (span j) x)) ≤
      ∑ x, productLaw w x * H x := by
  apply product_bound (fun x => productLaw w x * H x) g nn
  intro j F nf same
  have v : preserves j (fun x => H x * F x) := by
    intro i r x p q
    dsimp only
    rw [same i r x p q,inv j i r x p q]
  have h := weighted_step j w hw hp (fun x => H x * F x)
    (fun x => mul_nonneg (hn x) (nf x)) v (L j) (R j) (c j)
    (fun x nz => marg j x (left_ne_zero_of_mul nz)) (l j) (lo j)
    (fun x nz => bottom j x (left_ne_zero_of_mul nz)) (b j) (g j) (pos j)
    (recurrence j) (mon j) (bound j)
  simpa only [mul_assoc] using h

end PathAdequacy
