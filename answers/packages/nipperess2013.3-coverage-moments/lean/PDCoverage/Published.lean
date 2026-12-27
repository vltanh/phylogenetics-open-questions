module
public import PDCoverage.Sampling
public import PDCoverage.Results
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PDCoverage
open Finset
open scoped Classical

theorem branchMean {A E : Type*} [DecidableEq A] (P : Finset A) (m : ℕ)
    (fit : m ≤ P.card) (es : Finset E) (l : E → ℚ) (D : E → Finset A)
    (sub : ∀ e ∈ es, D e ⊆ P) :
    average P m (pd es l (fun e => rootedRequired (D e))) =
      ∑ e ∈ es, l e * (1 - ((P.card - (D e).card).choose m : ℚ)/(P.card.choose m : ℚ)) := by
  rw [pd_mean]
  apply sum_congr rfl
  intro e he
  have nz : (P.card.choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos fit).ne'
  simp [rootedRequired,hitProbability,signedAvoid,avoidProbability,nz,
    card_sdiff_of_subset (sub e he)]

theorem tablePD {A E : Type*} [DecidableEq A] (P : Finset A) (m : ℕ)
    (fit : m ≤ P.card) (es : Finset E) (l : E → ℚ) (D : E → Finset A)
    (sub : ∀ e ∈ es, D e ⊆ P) (present : ∀ e ∈ es, (D e).Nonempty) :
    average P m (pd es l (fun e => rootedRequired (D e))) =
      (∑ e ∈ es, l e) - ∑ e ∈ es.filter (fun e => 1 ≤ (D e).card ∧ (D e).card ≤ P.card - m),
        l e * (((P.card - (D e).card).choose m : ℚ)/(P.card.choose m : ℚ)) := by
  rw [branchMean _ _ fit _ _ _ sub,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  have p := card_pos.mpr (present e he)
  split
  · ring
  rename_i a
  have z : P.card - (D e).card < m := by
    have b := card_le_card (sub e he)
    omega
  rw [Nat.choose_eq_zero_of_lt z,Nat.cast_zero,zero_div]
  ring

theorem ratioDrop (a b m : ℕ) (order : a ≤ b) (fit : m < b) :
    (a.choose (m+1):ℚ) / (b.choose (m+1):ℚ) ≤ (a.choose m : ℚ) / b.choose m := by
  have nz : (0:ℚ) < b.choose (m+1) := by exact_mod_cast Nat.choose_pos fit
  have p : (0:ℚ) < b.choose m := by exact_mod_cast Nat.choose_pos fit.le
  apply (div_le_div_iff₀ nz p).mpr
  have t : a.choose (m+1)*b.choose m ≤ a.choose m*b.choose (m+1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
    rw [mul_right_comm,Nat.choose_succ_right_eq,mul_assoc (a.choose m) _ (m+1),
      Nat.choose_succ_right_eq, mul_right_comm (a.choose m) (a-m)]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right order _)
  exact_mod_cast t

theorem endBounds (n s d : ℕ) :
    1 - (s:ℚ)/n ≤ endpoint n s d ∧ endpoint n s d ≤ 1 := by
  unfold endpoint
  dsimp only
  have h : 0 ≤ (s:ℚ)/n := by positivity
  split
  · simp [h]
  rename_i nz
  have den : 0 < ((n-1:ℕ):ℚ)*s+d :=
    lt_of_le_of_ne (by positivity) (Ne.symm nz)
  have t : ((n-1:ℕ):ℚ)*s/(((n-1:ℕ):ℚ)*s+d) ≤ 1 :=
    (div_le_one den).mpr (le_add_of_nonneg_right (by positivity))
  exact ⟨sub_le_sub_left (mul_le_of_le_one_right h t) _,sub_le_self _ (by positivity)⟩

theorem joint (n s d : ℕ) (hd : 0 < d) (obs u g : ℚ) :
    predict obs u g n 0 = obs ∧ forecast n s d 0 = endpoint n s d := by
  have b : ((n-1:ℕ):ℚ)*s+d ≠ 0 := by positivity
  simp [predict,forecast,endpoint,b]

end PDCoverage
