module

public import IExtrema.Defs
import all IExtrema.Defs

public noncomputable section
namespace IExtrema
open scoped BigOperators

theorem rejected_congr {F : Family} {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ k < n, a k = b k) : rejected F a n = rejected F b n := by
  classical
  unfold rejected
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hil, hiu⟩ := Finset.mem_Icc.mp hi
  have hin : i < n := by omega
  have hni : n - i < n := by omega
  unfold pairs
  rw [h i hin, h (n-i) hni]

theorem forestRemainder_congr {a b u v : ℕ → ℕ} {n : ℕ}
    (hab : ∀ k < n, a k = b k) (huv : ∀ k < n, u k = v k) :
    forestRemainder a u n = forestRemainder b v n := by
  unfold forestRemainder proper
  congr 2
  · apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hkp, hkn⟩ := Finset.mem_Ico.mp hk
    rw [huv (n-k) (by omega)]
    congr 1
    unfold divisors
    apply Finset.sum_congr rfl
    intro d hd
    rw [hab d (lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1) hkn)]
  · apply Finset.sum_congr rfl
    intro d hd
    rw [hab d (Nat.mem_properDivisors.mp hd).2]

theorem euler_solutions_unique {F : Family} {a b u v : ℕ → ℕ}
    (ha : Euler F a u) (hb : Euler F b v) :
    ∀ n, a n = b n ∧ u n = v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨ha.1.trans hb.1.symm, ha.2.1.trans hb.2.1.symm⟩
    · have hap := ha.2.2 n (by omega)
      have hbp := hb.2.2 n (by omega)
      have hf := forestRemainder_congr (fun k hk => (ih k hk).1) (fun k hk => (ih k hk).2)
      have hr := rejected_congr (F := F) (fun k hk => (ih k hk).1)
      have hcount : a n = b n := hap.1.trans (by rw [hf, hr, ← hbp.1])
      exact ⟨hcount, hap.2.trans (by rw [hf, hcount, ← hbp.2])⟩

theorem euler_unique_of_count_solution (F : Family) (hex : ∃ v, Euler F (count F) v)
    (a u : ℕ → ℕ) (h : Euler F a u) : ∀ n, a n = count F n := by
  obtain ⟨v, hv⟩ := hex
  exact fun n => (euler_solutions_unique h hv n).1

theorem forest_remainder_of_convolution {a u : ℕ → ℕ} {n : ℕ}
    (hn : 0 < n) (hzero : u 0 = 1)
    (hconv : n * u n = ∑ k ∈ Finset.Icc 1 n, divisors a k * u (n - k)) :
    forestRemainder a u n = u n - a n := by
  have hinterval : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnot : n ∉ Finset.Ico 1 n := by simp
  have hdiv : divisors a n = n * a n + proper a n := by
    unfold divisors proper
    rw [← Nat.insert_self_properDivisors (Nat.ne_of_gt hn), Finset.sum_insert Nat.self_notMem_properDivisors]
  rw [hinterval, Finset.sum_insert hnot, Nat.sub_self, hzero, mul_one, hdiv] at hconv
  have hcancel : (∑ k ∈ Finset.Ico 1 n, divisors a k * u (n - k)) + proper a n =
      (u n - a n) * n := by
    calc
      _ = n * u n - n * a n := by omega
      _ = (u n - a n) * n := by rw [Nat.mul_comm (u n - a n) n, Nat.mul_sub]
  unfold forestRemainder
  rw [hcancel, Nat.mul_div_cancel _ hn]

theorem euler_of_forest_identity {F : Family} {a u : ℕ → ℕ}
    (ha0 : a 0 = 0) (hu0 : u 0 = 1) (hsub : ∀ n, a n ≤ u n)
    (hconv : ∀ n, 1 ≤ n → n * u n = ∑ k ∈ Finset.Icc 1 n, divisors a k * u (n - k))
    (hc : ∀ n, 1 ≤ n → a n =
      (if n = 1 then 1 else 0) + (u n - a n) - rejected F a n) :
    Euler F a u := by
  refine ⟨ha0, hu0, fun n hn => ?_⟩
  rw [forest_remainder_of_convolution hn hu0 (hconv n hn)]
  exact ⟨hc n hn, (Nat.sub_add_cancel (hsub n)).symm⟩


end IExtrema
