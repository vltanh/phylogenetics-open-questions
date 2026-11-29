module
public import QuartetMaximum.TreeBound

@[expose] public section
namespace QuartetMaximum

theorem correction_eq (n : ℕ) : correction n = polynomial (n:ℤ)-42*value n := by
  have h := closed_formula n
  unfold numerator at h
  unfold correction
  omega

theorem correction_split (n : ℕ) :
    correction n = correction (n/2) + correction ((n+1)/2) + 3*oddCost n := by
  simp only [correction_eq]
  have h := polynomial_split n
  conv_lhs => rw [value_split]
  linarith only [h]

theorem correction_even (m : ℕ) : correction (2*m)=2*correction m := by
  conv_lhs => rw [correction_split]
  rw [show (2*m)/2=m by omega,show (2*m+1)/2=m by omega]
  simp only [oddCost,show 2*m%2≠1 by omega,↓reduceIte,mul_zero,add_zero]
  ring

theorem correction_odd (m : ℕ) :
    correction (2*m+1)=correction m+correction (m+1)+12*(m:ℤ)*(m+1) := by
  conv_lhs => rw [correction_split]
  rw [show (2*m+1)/2=m by omega,show (2*m+1+1)/2=m+1 by omega]
  simp only [oddCost,show (2*m+1)%2=1 by omega,↓reduceIte]
  push_cast
  ring

theorem correction_four_one (m : ℕ) :
    correction (4*m+1) = 3*correction m+correction (m+1)+60*(m:ℤ)^2+36*m := by
  rw [show 4*m+1=2*(2*m)+1 by ring,correction_odd,correction_even,
    correction_odd]
  push_cast
  ring

theorem correction_four_three (m : ℕ) :
    correction (4*m+3) = correction m+3*correction (m+1)+60*(m:ℤ)^2+84*m+24 := by
  rw [show 4*m+3=2*(2*m+1)+1 by ring,correction_odd,correction_odd,
    show 2*m+1+1=2*(m+1) by ring,correction_even]
  push_cast
  ring

theorem correction_next (m : ℕ) :
    correction (4*m+1+1) = 2*correction m+2*correction (m+1)+24*(m:ℤ)*(m+1) := by
  rw [show 4*m+1+1=2*(2*m+1) by ring, correction_even,correction_odd]
  ring

/-- Every integer envelope is above the exact maximum. -/
theorem correction_nonneg (n : ℕ) : 0≤correction n := by
  unfold correction
  apply mul_nonneg (by decide)
  apply Finset.sum_nonneg
  intro d _
  rw [level_eq]
  have pos : 0<2^d := by positivity
  have small := Nat.mod_lt n pos
  have oddNonneg (m : ℕ) : 0≤oddCost m := by
    unfold oddCost
    split
    · rename_i h
      have ge : (1:ℤ) ≤ m := by omega
      nlinarith
    · decide
  unfold levelAt
  exact add_nonneg (mul_nonneg (by omega) (oddNonneg _)) (mul_nonneg (by positivity) (oddNonneg _))

/-- Sharp leading coefficient, with an explicit linear-in-order times depth
remainder. The zero-order case is useful in the induction. -/
theorem correction_budget (h n : ℕ) (bound : n≤2^h) :
    5*correction n ≤ (if n%2=0 then 12 else 24)*(n:ℤ)^2+12*n*h := by
  induction h generalizing n with
  | zero =>
    have small : n≤1 := by simpa using bound
    interval_cases n <;> decide
  | succ h ih =>
    rw [pow_succ] at bound
    by_cases par : n%2=0
    · let m := n/2
      have size : n=2*m := by dsimp [m];omega
      have ok : m≤2^h := by omega
      have lower := ih m ok
      have pretty : 5*correction m≤24*(m:ℤ)^2+12*m*h := by
        exact lower.trans (by split <;> nlinarith [sq_nonneg (m:ℤ)])
      simp only [par,↓reduceIte]
      rw [size,correction_even]
      push_cast
      nlinarith only [pretty,show (0:ℤ) ≤ m by positivity]
    · let m := n/4
      have casesN : n=4*m+1 ∨ n=4*m+3 := by dsimp [m];omega
      have ok : m≤2^h := by omega
      have ok2 : m+1≤2^h := by omega
      have one := ih m ok
      have two := ih (m+1) ok2
      have mpos : (0:ℤ) ≤ m := by positivity
      have hpos : (0:ℤ) ≤ h := by positivity
      have mh : 0≤(m:ℤ)*h := by positivity
      have alternatives : (m%2=0 ∧ (m+1)%2≠0) ∨ (m%2≠0 ∧ (m+1)%2=0) := by omega
      simp only [par,↓reduceIte]
      rcases casesN with size|size
      · rw [size,correction_four_one]
        push_cast
        rcases alternatives with ⟨p,q⟩|⟨p,q⟩ <;>
          simp only [p,q,↓reduceIte,Nat.cast_add,Nat.cast_one] at one two <;>
          nlinarith only [one,two,mpos,hpos,sq_nonneg (m:ℤ)]
      · rw [size,correction_four_three]
        push_cast
        rcases alternatives with ⟨p,q⟩|⟨p,q⟩ <;>
          simp only [p,q,↓reduceIte,Nat.cast_add,Nat.cast_one] at one two <;>
          nlinarith only [one,two,mpos,hpos,sq_nonneg (m:ℤ)]

theorem correction_upper (n : ℕ) :
    5*correction n ≤ 24*(n:ℤ)^2+12*n*(n.log2+1 : ℕ) := by
  have claimed := correction_budget (n.log2+1) n (Nat.lt_log2_self (n:=n)).le
  exact claimed.trans (by split <;> nlinarith [sq_nonneg (n:ℤ)])

theorem alternating_exact (k : ℕ) :
    5*correction (alternating k)=24*(alternating k:ℤ)*((alternating k:ℤ)-1) ∧
    5*correction (alternating k+1)=12*(alternating k:ℤ)*((alternating k:ℤ)-1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [alternating, correction_four_one, correction_next]
    push_cast
    constructor <;> nlinarith only [ih.1,ih.2]

theorem power_exact (k : ℕ) : correction (2^k)=0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2^(k+1)=2*2^k by ring,correction_even,ih,mul_zero]

end QuartetMaximum
