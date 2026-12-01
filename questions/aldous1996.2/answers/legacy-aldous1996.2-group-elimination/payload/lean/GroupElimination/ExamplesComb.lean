module
public import GroupElimination.Principles
import Mathlib.Tactic
@[expose] public noncomputable section
namespace GroupElimination

/-- The deterministic comb shape peels off a uniformly chosen single label. -/
def comb : Weights where
  q i j := match i,j with
    | 0,0 => 1
    | 0,_+1 | _+1,0 => 1/2
    | _+1,_+1 => 0
  unit := rfl
  symm i j := by cases i <;> cases j <;> rfl
  nonneg i j := by cases i <;> cases j <;> norm_num
  pascal i j := by cases i <;> cases j <;> norm_num

theorem comb_scale (n : ℕ) : scale comb n = ((n:ℝ)+2)/2 := by
  induction n with
  | zero => norm_num [scale]
  | succ n ih =>
    rw [scale,ih]
    change _ + 1/2 = _
    push_cast
    ring

theorem comb_single_pair : split comb 1 1 = 1 := by norm_num [split, weight, comb, scale]

theorem comb_split_single {a : ℕ} (ha : 2 ≤ a) : split comb a 1 = 1/((a:ℝ)+1) := by
  obtain ⟨t,rfl⟩ : ∃ t, a=t+2 := ⟨a-2, by omega⟩
  simp only [split, weight, comb_scale, Nat.sub_self]
  change (1/2) / _ = _
  rw [show t+2+1-2=t+1 by omega]
  push_cast
  field_simp
  ring

theorem split_flip (w : Weights) (a b : ℕ) : split w a b = split w b a := by
  unfold split weight
  rw [w.symm, Nat.add_comm a b]

theorem comb_split_zero {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : split comb a b = 0 := by
  obtain ⟨i,rfl⟩ : ∃ i, a=i+2 := ⟨a-2, by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, b=j+2 := ⟨b-2, by omega⟩
  change (0:ℝ)/_ = _
  simp

theorem comb_clade_succ {c : ℕ} (hc : 2 ≤ c) (n : ℕ) :
    clade comb c (n+1) = ((n:ℝ)+1)/((c:ℝ)+n+1) * clade comb c n := by
  rw [clade, Fin.sum_univ_castSucc]
  have z : (∑ j : Fin n, ((n+1).choose j.castSucc : ℝ) *
      split comb (c+j.castSucc) (n+1-j.castSucc) * clade comb c j.castSucc)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    have := j.isLt
    simp only [Fin.val_castSucc]
    rw [comb_split_zero (by omega) (by omega), mul_zero, zero_mul]
  rw [z, zero_add]
  simp only [Fin.val_last, show n+1-n=1 by omega, Nat.choose_succ_self_right, comb_split_single (by omega : 2≤c+n), Nat.cast_add, Nat.cast_one]
  ring

theorem comb_clade_one (n : ℕ) : clade comb 1 n = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [clade]
    | succ n =>
      cases n with
      | zero => norm_num [clade, comb_single_pair]
      | succ n =>
        rw [clade, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.add_zero,
          Nat.sub_zero, clade, mul_one]
        have z : (∑ j : Fin n, ((n+1+1).choose j.castSucc.succ : ℝ) *
            split comb (1+j.castSucc.succ) (n+1+1-j.castSucc.succ) *
            clade comb 1 j.castSucc.succ)=0 := by
          apply Finset.sum_eq_zero
          intro j _
          have := j.isLt
          simp only [Fin.val_succ, Fin.val_castSucc]
          rw [comb_split_zero (by omega) (by omega), mul_zero, zero_mul]
        rw [z, zero_add, split_flip comb 1, comb_split_single (by omega)]
        simp only [Fin.val_succ, Fin.val_last]
        rw [show n+1+1-(n+1)=1 by omega, comb_split_single (by omega), ih (n+1) (by omega),
          Nat.choose_succ_self_right]
        push_cast
        rw [show (1:ℝ)+(n+1)+1 = n+1+1+1 by ring]
        field_simp
        ring

private theorem comb_root_large {c : ℕ} (hc : 2 ≤ c) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    split comb c (i+j)*split comb i j + split comb (c+i) j * clade comb c i +
      split comb i (c+j)*clade comb c j = clade comb c (i+j)*split comb i j := by
  rw [comb_split_zero hc (by omega), zero_mul, zero_add]
  rcases eq_or_lt_of_le (show 1 ≤ i by omega) with hi | hi <;> rcases eq_or_lt_of_le (show 1 ≤ j by omega) with hj | hj
  · subst i; subst j
    rw [comb_split_single (by omega), split_flip comb 1, comb_split_single (by omega), comb_single_pair,
      comb_clade_succ hc 1]
    norm_num
    ring
  · subst i
    rw [comb_split_zero (by omega) hj, zero_mul, zero_add, split_flip comb 1,
      comb_split_single (by omega), split_flip comb 1, comb_split_single hj,
      Nat.add_comm 1 j, comb_clade_succ hc j]
    push_cast
    field_simp
  · subst j
    rw [comb_split_zero hi (by omega), zero_mul, add_zero, comb_split_single (by omega),
      comb_split_single hi, comb_clade_succ hc i]
    push_cast
    field_simp
  · rw [comb_split_zero hi hj, comb_split_zero (by omega) hj, comb_split_zero hi (by omega)]
    ring

theorem comb_elimination : Elimination comb := by
  apply (elimination_iff_root _).mpr
  intro c i j hc hi hj
  unfold RootTest
  rcases eq_or_lt_of_le (show 1 ≤ c by omega) with hc | hc
  · subst c
    rw [comb_clade_one, comb_clade_one, comb_clade_one, mul_one, mul_one, one_mul]
    rw [split_flip comb 1, comb_split_single (by omega)]
    rcases eq_or_lt_of_le (show 1 ≤ i by omega) with hi | hi <;> rcases eq_or_lt_of_le (show 1 ≤ j by omega) with hj | hj
    · subst i; subst j
      rw [comb_single_pair, comb_split_single (by omega), split_flip comb 1, comb_split_single (by omega)]
      norm_num
    · subst i
      rw [comb_split_zero (a:=2) (b:=j) (by omega) hj, add_zero, split_flip comb 1, comb_split_single hj,
        split_flip comb 1, comb_split_single (by omega)]
      push_cast
      field_simp
      ring
    · subst j
      rw [comb_split_zero (a:=i) (b:=2) hi (by omega), add_zero, comb_split_single hi, comb_split_single (by omega)]
      push_cast
      field_simp
      ring
    · rw [comb_split_zero hi hj, comb_split_zero (by omega) hj, comb_split_zero hi (by omega)]
      ring
  · exact comb_root_large hc hi hj

end GroupElimination
