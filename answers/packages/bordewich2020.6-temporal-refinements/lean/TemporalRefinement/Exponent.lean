module

public import TemporalRefinement.Resources

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}


theorem search_power (R k : ℕ) : searchNodes R k ≤ (R+1)^k := by
  induction k with
  | zero => simp [searchNodes]
  | succ k ih =>
    rw [searchNodes,pow_succ,Nat.mul_comm ((R+1)^k),add_mul,one_mul,Nat.add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (Nat.succ_pos _))

theorem trial_power (k : ℕ) : trialBound k ≤ (k+2)^(14*(k+1)) := by
  have hc : 2*chartBound k + 1 ≤ (k+2)^7 := by
    unfold chartBound
    ring_nf
    omega
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left hc (k+1)) 2).trans
  rw [← Nat.pow_mul,← Nat.pow_mul,show 7 * ((k+1) * 2) = 14 * (k+1) by omega]

theorem work_power (k : ℕ) : workBound k ≤ (k+2)^(8*(k+1)) := by
  have hc : rankFanout k + 1 ≤ (k+2)^8 := by
    unfold rankFanout rankBranches chartBound
    ring_nf
    omega
  have h1 : k+1 ≤ (k+2)^1 := by simp
  have h2 := (search_power (rankFanout k) k).trans (Nat.pow_le_pow_left hc _)
  apply (Nat.mul_le_mul h1 h2).trans
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem node_power (n k : ℕ) :
    nodeCost n k ≤ (n+1)^2 * (k+2)^(14*(k+1)) := by
  have hlt := Nat.one_le_pow (14*(k+1)) (k+2) (by omega)
  apply (Nat.add_le_add hlt (Nat.mul_le_mul_left n
    (Nat.mul_le_mul_right (1+n) (trial_power k)))).trans
  rw [Nat.mul_comm ((k+2)^(14*(k+1))),← Nat.mul_assoc,← one_add_mul]
  exact Nat.mul_le_mul_right _ (by nlinarith)

theorem total_power (m : Bool) (P : Profile) (k : ℕ) :
    total m P k ≤ (P.taxa.card+1)^3 * (k+2)^(22*(k+1)) := by
  apply (total_le _ _ _).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (work_power _)) (node_power _ _)).trans
  rw [Nat.mul_mul_mul_comm,← Nat.pow_add,← Nat.pow_succ',
    show 8*(k+1)+14*(k+1) = 22*(k+1) by omega]

theorem extra_unit {a n k : ℕ} (h : a ≤ (k+2)^n) : a+1 ≤ (k+2)^(n+1) := by
  rw [pow_succ,mul_add,mul_two]
  have := Nat.one_le_pow n (k+2) (by omega)
  omega

theorem factor_power (c k : ℕ) : factor c k ≤ (k+2)^(24*(k+1)*c) := by
  rw [Nat.pow_mul]
  apply Nat.pow_le_pow_left
  apply (Nat.mul_le_mul (extra_unit (work_power k)) (extra_unit (trial_power k))).trans
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end TemporalRefinement
