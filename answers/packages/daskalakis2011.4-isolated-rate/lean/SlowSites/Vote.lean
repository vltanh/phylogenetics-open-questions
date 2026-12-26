module
public import SlowSites.Transfer
@[expose] public noncomputable section
namespace SlowSites
open Finset Real
open scoped Classical

theorem amplify {I Ω : Type} [Fintype I] [Fintype Ω] (μ : Law Ω)
    (A : I → Ω → Prop) (s : ℝ) (hs : 4 ≤ s)
    (ind : factors μ univ (fun i => flag (A i)))
    (each : ∀ i, risk μ (A i) ≤ exp (-s)) :
    risk μ (fun x => (Fintype.card I:ℝ) ≤ 2 * ∑ i, flag (A i) x) ≤
      exp (-(Fintype.card I:ℝ) * s / 4) := by
  have h (i : I) : mean μ (fun x => exp (s * flag (A i) x)) ≤ exp 1 := by
    have identity (x : Ω) :
        exp (s * flag (A i) x) = (exp s - 1) * flag (A i) x + 1 := by
      unfold flag
      split <;> simp
    simp_rw [identity]
    rw [lin]
    have pos : 0 ≤ exp s - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by linarith))
    have c := mul_le_mul_of_nonneg_left (each i) pos
    change (exp s - 1) * risk μ (A i) + 1 ≤ exp 1
    have eq : exp s * exp (-s) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    linarith [exp_pos (-s),add_one_le_exp (1:ℝ)]
  let Y := fun x => exp (s * ∑ i, flag (A i) x)
  have b : mean μ Y ≤ exp (Fintype.card I * (1:ℝ)) := by
    unfold Y
    simp_rw [mul_sum,exp_sum]
    rw [ind (fun _ z => exp (s*z)),exp_natCast_mul,← card_univ,← prod_const]
    exact prod_le_prod₀ (fun _ _ => positiveMean μ _ fun _ => (exp_pos _).le) (fun i _ => h i)
  refine (markov μ _ Y (s * Fintype.card I / 2) _ (fun _ => (exp_pos _).le) ?_ b).trans ?_
  · intro x hx
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ s by linarith)]
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

theorem lengthBound (k a n t r : ℝ) (ha : 0 ≤ a) (hn : 0 < n)
    (cap : k ≤ a*n) (rounding : r ≤ 1 + t/n) (non : 0 ≤ r) :
    r*k ≤ a*(n+t) := by
  have h := (le_div_iff₀ hn).mp (show r-1 ≤ t/n by linarith)
  have b : r*n ≤ n+t := by linarith
  calc
    _ ≤ r*(a*n) := mul_le_mul_of_nonneg_left cap non
    _ = a*(r*n) := by ring
    _ ≤ a*(n+t) := mul_le_mul_of_nonneg_left b ha

end SlowSites
