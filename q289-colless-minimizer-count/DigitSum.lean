import Mathlib.Tactic

namespace CollessCounts

/-- Number of one-bits in the base-two representation. -/
def ones (n : ℕ) : ℕ := if h : n=0 then 0 else ones (n/2) + n%2
termination_by n
decreasing_by omega

/-- Summatory binary digit sum on the half-open interval [0,n). -/
def digitTotal (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, ones i

@[simp] theorem digitTotal_zero : digitTotal 0 = 0 := by simp [digitTotal]
@[simp] theorem ones_zero : ones 0 = 0 := by rw [ones]; simp

theorem digitTotal_succ (n : ℕ) : digitTotal (n+1) = digitTotal n + ones n :=
  Finset.sum_range_succ _ _

theorem ones_even (k : ℕ) : ones (2*k) = ones k := by
  rcases k with _|k
  · rfl
  · rw [ones]
    simp [show 2*(k+1)≠0 by omega]

theorem ones_odd (k : ℕ) : ones (2*k+1) = ones k + 1 := by
  rw [ones]; simp [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega]

theorem digitTotal_even (k : ℕ) : digitTotal (2*k) = 2*digitTotal k + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=(2*k+1)+1 by omega,digitTotal_succ,digitTotal_succ (2*k),
      ones_odd,ones_even,ih,digitTotal_succ]
    omega

theorem digitTotal_odd (k : ℕ) : digitTotal (2*k+1) = digitTotal k + digitTotal (k+1) + k := by
  rw [digitTotal_succ (2*k),digitTotal_even,ones_even,digitTotal_succ]
  omega

theorem half_exact (n : ℕ) :
    digitTotal (n/2)+digitTotal ((n+1)/2)+n/2 = digitTotal n := by
  by_cases h : n%2=0
  · have e : n=2*(n/2) := by omega
    conv_rhs => rw [e,digitTotal_even]
    rw [show (n+1)/2=n/2 by omega]; omega
  · have e : n=2*(n/2)+1 := by omega
    rw [e,digitTotal_odd]
    simp only [show (2*(n/2)+1)/2=n/2 by omega,show (2*(n/2)+1+1)/2=n/2+1 by omega]

/-- Graham's binary digit-sum inequality. -/
theorem merge_bound (a b : ℕ) : digitTotal a + digitTotal b + min a b ≤ digitTotal (a+b) := by
  by_cases z : a=0 ∨ b=0
  · rcases z with rfl|rfl <;> simp
  have c1 := merge_bound (a/2) ((b+1)/2)
  have c2 := merge_bound ((a+1)/2) (b/2)
  have ea := half_exact a
  have eb := half_exact b
  have ec := half_exact (a+b)
  have minors : min a b + a/2 + b/2 ≤ min (a/2) ((b+1)/2) +
      min ((a+1)/2) (b/2) + (a+b)/2 := by omega
  have pair : (a/2+(b+1)/2=(a+b)/2 ∧ (a+1)/2+b/2=(a+b+1)/2) ∨
      (a/2+(b+1)/2=(a+b+1)/2 ∧ (a+1)/2+b/2=(a+b)/2) := by omega
  rcases pair with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1] at c1 <;> rw [h2] at c2 <;> omega
termination_by a+b
decreasing_by all_goals omega

end CollessCounts
