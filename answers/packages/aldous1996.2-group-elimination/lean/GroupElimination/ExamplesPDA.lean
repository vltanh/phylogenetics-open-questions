module
public import GroupElimination.ExamplesYule
import Mathlib.Tactic
@[expose] public noncomputable section
namespace GroupElimination

@[simp] theorem odd_zero : odd 0 = 1 := rfl
theorem odd_succ (n : ℕ) : odd (n+1) = (2*(n:ℝ)+1)*odd n := rfl
theorem odd_pos (n : ℕ) : 0 < odd n := by
  induction n with
  | zero => simp
  | succ n ih => rw [odd_succ]; positivity
theorem odd_ne (n : ℕ) : odd n ≠ 0 := (odd_pos n).ne'

def pda : Weights where
  q i j := odd i * odd j / (2^(i+j) * fac (i+j))
  unit := by simp
  symm i j := by rw [Nat.add_comm i j, mul_comm (odd i)]
  nonneg i j := by have := odd_pos i; have := odd_pos j; have := fac_pos (i+j); positivity
  pascal i j := by
    rw [show i+1+j=(i+j)+1 by omega, show i+(j+1)=(i+j)+1 by omega,
      odd_succ i, odd_succ j, fac_succ, pow_succ]
    push_cast
    field_simp [fac_ne]
    ring

theorem pda_scale (n : ℕ) : scale pda n = odd (n+1)/(2^n * fac n) := by
  induction n with
  | zero => norm_num [scale, odd]
  | succ n ih =>
    rw [scale, ih]
    change _ + odd 0 * odd (n+1) / (2^(0+(n+1))*fac (0+(n+1))) = _
    rw [Nat.zero_add, odd_zero, one_mul, odd_succ (n+1), fac_succ, pow_succ]
    push_cast
    field_simp [fac_ne]

theorem pda_split {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    split pda a b = odd (a-1) * odd (b-1) / odd (a+b-1) := by
  simp only [split, weight, pda_scale]
  change (odd (a-1)*odd (b-1)/(2^((a-1)+(b-1))*fac ((a-1)+(b-1))))/_ = _
  rw [show a-1+(b-1)=a+b-2 by omega, show a+b-2+1=a+b-1 by omega]
  field_simp [fac_ne, odd_ne]

private theorem odd_convolution (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), ((n+1).choose j : ℝ)*odd j*odd (n-j)) = odd (n+1) := by
  induction n with
  | zero => norm_num [odd]
  | succ n ih =>
    simp_rw [mul_assoc] at *
    rw [pascal_weighted_sum_step n (fun j => odd j*odd (n+1-j)), Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, odd_zero, mul_one]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    have eqsum : (∑ j ∈ Finset.range (n+1),
         (((n+1).choose j : ℝ)*(odd j*odd (n+1-j)) +
          ((n+1).choose j : ℝ)*(odd (j+1)*odd (n+1-(j+1))))) =
         (2*(n:ℝ)+2) * odd (n+1) := by
      rw [← ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j ≤ n := by simpa using Finset.mem_range.mp hj
      rw [show n+1-j=(n-j)+1 by omega, odd_succ (n-j), odd_succ j,
        show n+1-(j+1)=n-j by omega, Nat.cast_sub hjn]
      ring
    rw [eqsum, odd_succ (n+1)]
    push_cast
    ring

theorem pda_clade {c : ℕ} (hc : 0<c) (n : ℕ) :
    clade pda c n = odd (c-1)*odd n/odd (c+n-1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [clade, odd_ne]
    | succ n =>
      rw [clade, ← odd_convolution n, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      have hj := j.isLt
      rw [pda_split (by omega) (by omega), ih j hj,
        show c+j.val+(n+1-j.val)-1=c+(n+1)-1 by omega,
        show n+1-j.val-1=n-j.val by omega]
      field_simp [odd_ne]

theorem pda_elimination : Elimination pda := by
  apply (elimination_iff_root _).mpr
  intro c i j hc hi hj
  unfold RootTest
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [pda_split hc (by omega), pda_split (by omega) (by omega),
    pda_split (by omega) (by omega), pda_split (by omega) (by omega),
    pda_clade hc, pda_clade hc, pda_clade hc]
  rw [show c+(i+1)+(j+1)-1=c+(i+1+(j+1))-1 by omega,
      show i+1+(c+(j+1))-1=c+(i+1+(j+1))-1 by omega]
  simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one]
  rw [show i+1+(j+1)=(i+1+(j+1)-1)+1 by omega]
  simp only [Nat.add_sub_cancel]
  rw [odd_succ (i+1+(j+1)-1), odd_succ i, odd_succ j]
  rw [show i+1+(j+1)-1=i+j+1 by omega]
  push_cast
  field_simp [odd_ne]
  ring

end GroupElimination
