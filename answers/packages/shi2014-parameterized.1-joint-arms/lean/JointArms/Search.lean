module
public import JointArms.Rates
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointArms
open Finset
open scoped Classical

variable {X I C G H : Type}

theorem searchBound {S : Type} {f : S → Prop} {s : S} {r : ℝ} {k n : ℕ} {answer : Prop}
    (hr : 1 ≤ r) (h : Run f r s k answer n) :
    (answer ↔ f s) ∧ (n:ℝ) + 1 ≤ 2 * r^k := by
  induction h with
  | leaf s k answer test =>
    exact ⟨test,by have := one_le_pow₀ (n := k) hr; norm_num; linarith⟩
  | fork s k n many child cost reply nodes cover paid bound go ih =>
    refine ⟨(exists_congr fun i => (ih i).1).trans cover.symm,?_⟩
    have hn : (2:ℝ) ≤ n := by exact_mod_cast many
    have a : (∑ i, ((nodes i:ℝ)+1)) ≤ 2 * r^k := by
      calc
        _ ≤ ∑ i, 2 * r^(k-cost i) := sum_le_sum fun i _ => (ih i).2
        _ = (2 * r^k) * ∑ i, r⁻¹^(cost i) := by
          rw [mul_sum]
          exact sum_congr rfl (fun i _ => by rw [shiftWeight r hr k _ (paid i).2,mul_assoc])
        _ ≤ _ := mul_le_of_le_one_right (by have := one_le_pow₀ (n := k) hr; linarith) bound
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at a
    push_cast
    linarith

theorem linearTime {S : Type} {f : S → Prop} {s : S} {r : ℝ} {k n : ℕ} {answer : Prop}
    (hr : 1 ≤ r) (h : Run f r s k answer n) (N A work : ℝ) (size : 0 ≤ N) (unit : 0 ≤ A)
    (localCost : work ≤ (n:ℝ) * (A*N)) : work ≤ 2*A*r^k*N := by
  have b := (searchBound hr h).2
  calc
    _ ≤ (n:ℝ) * (A*N) := localCost
    _ ≤ 2 * r^k * (A*N) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end JointArms
