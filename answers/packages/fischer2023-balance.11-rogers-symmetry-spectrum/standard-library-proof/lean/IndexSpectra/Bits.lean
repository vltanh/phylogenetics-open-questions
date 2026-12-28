module

public import Std.Tactic

@[expose] public section

namespace IndexSpectra

theorem strong_induction_on {motive : Nat → Prop} (n : Nat)
    (h : ∀ n, (∀ m, m<n → motive m) → motive n) : motive n := Nat.strongRecOn n h

/-- Number of one-bits in a natural number. -/
def weight (n : Nat) : Nat := if n = 0 then 0 else weight (n / 2) + n % 2
termination_by n
decreasing_by omega

@[simp] theorem weight_zero : weight 0 = 0 := by rw [weight]; simp
@[simp] theorem weight_one : weight 1 = 1 := by rw [weight]; simp

theorem weight_even (n : Nat) : weight (2*n) = weight n := by
  rcases n with _ | n
  · rfl
  · rw [weight]; simp [show 2*(n+1) ≠ 0 by omega]

theorem weight_odd (n : Nat) : weight (2*n+1) = weight n + 1 := by
  rw [weight]; simp [show (2*n+1)/2=n by omega, show (2*n+1)%2=1 by omega]

theorem weight_pos (n : Nat) (hn : 0<n) : 0<weight n := by
  by_cases h : n%2=0
  · have e : n=2*(n/2) := by omega
    rw [e,weight_even]
    exact weight_pos (n/2) (by omega)
  · have e : n=2*(n/2)+1 := by omega
    rw [e,weight_odd]; omega
termination_by n
decreasing_by omega

theorem weight_le (n : Nat) : weight n ≤ n := by
  by_cases h : n=0
  · subst n; simp
  rw [weight,ite_eq_right h]
  have := weight_le (n/2)
  omega
termination_by n
decreasing_by omega

theorem weight_lt (n : Nat) (hn : 2≤n) : weight n < n := by
  rw [weight,ite_eq_right (by omega : n≠0)]
  have := weight_le (n/2)
  omega

theorem weight_step (n : Nat) : weight n = weight (n/2) + n%2 := by
  by_cases h : n=0
  · subst n; simp
  · rw [weight]; simp [h]

theorem weight_succ_le (n : Nat) : weight (n+1) ≤ weight n + 1 := by
  by_cases h : n=0
  · subst n; simp
  have wn := weight_step n
  have ws := weight_step (n+1)
  by_cases ev : n%2=0
  · have e : (n+1)/2=n/2 := by omega
    rw [e] at ws
    omega
  · have e : (n+1)/2=n/2+1 := by omega
    rw [e] at ws
    have ih := weight_succ_le (n/2)
    omega
termination_by n
decreasing_by omega

theorem weight_add_le (a b : Nat) : weight (a+b) ≤ weight a + weight b := by
  by_cases h : a=0 ∨ b=0
  · rcases h with rfl|rfl <;> simp
  have ih := weight_add_le (a/2) (b/2)
  have wa := weight_step a
  have wb := weight_step b
  have ws := weight_step (a+b)
  by_cases low : a%2+b%2≤1
  · have e : (a+b)/2=a/2+b/2 := by omega
    rw [e] at ws
    omega
  · have e : (a+b)/2=a/2+b/2+1 := by omega
    rw [e] at ws
    have su := weight_succ_le (a/2+b/2)
    omega
termination_by a+b
decreasing_by omega

theorem weight_pow_two (h : Nat) : weight (2^h)=1 := by
  induction h with
  | zero => simp
  | succ h ih => rw [Nat.pow_succ, Nat.mul_comm, weight_even, ih]

theorem weight_two_powers (a b : Nat) (hab : a≠b) : weight (2^a+2^b)=2 := by
  cases a with
  | zero =>
    cases b with
    | zero => contradiction
    | succ b => rw [Nat.pow_succ, Nat.mul_comm, Nat.add_comm, weight_odd, weight_pow_two]
  | succ a =>
    cases b with
    | zero => simp [Nat.pow_succ,Nat.mul_comm,weight_odd,weight_pow_two]
    | succ b =>
      have e : 2^(a+1)+2^(b+1)=2*(2^a+2^b) := by simp only [Nat.pow_succ,Nat.mul_add]; omega
      rw [e,weight_even]
      exact weight_two_powers a b (by omega)
termination_by a+b

end IndexSpectra
