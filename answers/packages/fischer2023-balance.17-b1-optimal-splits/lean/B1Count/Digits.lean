module
public import B1Count.Defs

public noncomputable section
namespace B1Count

/- The elementary popcount recurrence is adapted from WidthExtrema.Threshold
in the catalogue, Apache-2.0. -/
theorem popcount_div (n : ℕ) : popcount n = n % 2 + popcount (n/2) := by
  cases n with
  | zero => simp [popcount, Nat.digits_zero]
  | succ n =>
    unfold popcount
    rw [Nat.digits_def' (by decide : 1 < 2) (Nat.zero_lt_succ n)]
    have h : n.succ % 2 = 0 ∨ n.succ % 2 = 1 := by omega
    rcases h with h | h <;> simp [h, Nat.add_comm]

theorem popcount_pow_bound {d n : ℕ} (hn : n < 2^d) : popcount n ≤ d := by
  induction d generalizing n with
  | zero =>
    have hn : n=0 := by simpa using hn
    simp [hn,popcount,Nat.digits_zero]
  | succ d ih =>
    have hh : n/2 < 2^d := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hn)
    rw [popcount_div]
    have hi := ih hh
    have hm := Nat.mod_lt n (by decide : 0 < 2)
    omega

private theorem sum_parity (N : ℕ) (f : ℕ → ℕ) :
    (∑ t ∈ Finset.range (2*N), f t) = ∑ i ∈ Finset.range N, (f (2*i)+f (2*i+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1)=2*N+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ,ih,Finset.sum_range_succ]
    ac_rfl

theorem total_allocations (d : ℕ) :
    (∑ t ∈ Finset.range (2^d), 2^(d-popcount t)) = 3^d := by
  induction d with
  | zero => simp [popcount,Nat.digits_zero]
  | succ d ih =>
    have reduction (i : ℕ) (hi : i ∈ Finset.range (2^d)) :
        2^(d+1 - popcount (2*i)) + 2^(d+1 - popcount (2*i+1)) =
          3*2^(d-popcount i) := by
      have he : popcount (2*i) = popcount i := by rw [popcount_div (2*i)]; simp
      have ho : popcount (2*i+1) = 1+popcount i := by
        rw [popcount_div (2*i+1), show (2*i+1)%2=1 by omega, show (2*i+1)/2=i by omega]
      have hb := popcount_pow_bound (Finset.mem_range.mp hi)
      rw [he,ho,show d+1-popcount i=d-popcount i+1 by omega,
        show d+1-(1+popcount i)=d-popcount i by omega,pow_succ]
      ring
    rw [show 2^(d+1)=2*2^d by rw [pow_succ,mul_comm], sum_parity]
    calc
      _ = ∑ i ∈ Finset.range (2^d), 3*2^(d-popcount i) :=
        Finset.sum_congr rfl reduction
      _ = _ := by rw [← Finset.mul_sum,ih,pow_succ,mul_comm]

end B1Count
