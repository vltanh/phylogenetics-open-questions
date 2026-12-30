module

public import Bicomb.RootArray

@[expose] public noncomputable section

namespace Bicomb.RootArray

variable {p q : RootArray}

def SameLine (p q : RootArray) (d : ℕ) : Prop := ∀ i j, i+j = d → p.w i j = q.w i j

theorem SameLine.symm {d : ℕ} (h : SameLine p q d) : SameLine q p d :=
  fun i j he => (h i j he).symm

theorem extend {d : ℕ} (h : SameLine p q d) (e : p.w 0 (d+1) = q.w 0 (d+1)) :
    SameLine p q (d+1) := by
  intro i j he
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add] at he
    exact he.symm ▸ e
  | succ i ih =>
    have h₁ : i+j = d := by omega
    have a := p.down i j
    have b := q.down i j
    rw [h₁, h i j h₁, e, ih (j+1) (by omega)] at a
    rw [h₁] at b
    apply mul_left_cancel₀ (show 2*(i:ℝ)+1 ≠ 0 by positivity)
    linarith

private theorem opposite {k : ℕ} (h : SameLine p q (k+3))
    (e : q.w 0 (k+4) < p.w 0 (k+4)) :
    q.joint 0 (k+2) < p.joint 0 (k+2) ∧ p.joint 1 (k+1) < q.joint 1 (k+1) := by
  have d (i j : ℕ) (hij : i+j = k+3) :
      (2*(i:ℝ)+1) * (p.w (i+1) j - q.w (i+1) j) +
      (2*(j:ℝ)+1) * (p.w i (j+1) - q.w i (j+1)) +
      (p.w 0 (k+4) - q.w 0 (k+4)) = 0 := by
    have a := p.down i j
    have b := q.down i j
    rw [hij, h i j hij] at a
    rw [hij] at b
    linear_combination b - a
  have a := d 0 (k+3) (by omega)
  have b := d 1 (k+2) (by omega)
  have c := d 2 (k+1) (by omega)
  norm_num at a b c
  have a' : p.w 1 (k+3) - q.w 1 (k+3) ≤ -8*(p.w 0 (k+4)-q.w 0 (k+4)) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr e.le)]
  have a'' : p.w 1 (k+3) < q.w 1 (k+3) := by linarith
  have b' : 3*(p.w 0 (k+4) - q.w 0 (k+4)) < p.w 2 (k+2) - q.w 2 (k+2) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr a''.le)]
  have b'' : q.w 2 (k+2) < p.w 2 (k+2) := by linarith
  have c' : p.w 3 (k+1) < q.w 3 (k+1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr b''.le)]
  constructor
  · simp only [joint,Nat.zero_add,Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero]
    linarith
  · have E : 1+(k+1)+1 = k+3 := by omega
    simp only [joint,E,Nat.cast_add,Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr a''.le)]

private theorem first_le {k : ℕ} (h : SameLine p q (k+3)) (g : SameLine p q (k+2))
    (a : p.test k) (b : q.test k) (hpos : 0 < q.w 0 (k+2)) :
    p.w 0 (k+4) ≤ q.w 0 (k+4) := by
  by_contra! e
  obtain ⟨h₁,h₂⟩ := opposite h e
  unfold test at a b
  rw [g 0 _ (by omega), g 1 _ (by omega)] at a
  have a' := mul_lt_mul_of_pos_right h₂ hpos
  have b' := mul_le_mul_of_nonneg_right h₁.le (q.nonneg 1 (k+1))
  linarith

/-- Comparing the two indicated cherry-deletion events determines every
larger diagonal from the preceding ones. -/
theorem determined (h : p.w 1 1 = q.w 1 1) (hpos : ∀ j, 0 < q.w 0 j)
    (n : ℕ) (a : ∀ k, k+6 ≤ n → p.test k) (b : ∀ k, q.test k)
    (d : ℕ) (hn : d+2 ≤ n) : SameLine p q d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 =>
      intro i j he
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      rw [p.base,q.base]
    | 1 => exact extend (ih 0 (by decide) (by omega)) (p.three.trans q.three.symm)
    | 2 => exact extend (ih 1 (by decide) (by omega)) (by rw [p.four,q.four,h])
    | 3 => exact extend (ih 2 (by decide) (by omega)) (by rw [p.five.1,q.five.1,h])
    | k+4 =>
      have e := ih (k+3) (by omega) (by omega)
      have f := ih (k+2) (by omega) (by omega)
      have ap := a k (by omega)
      refine extend e (le_antisymm (first_le e f ap (b k) (hpos _)) ?_)
      exact first_le e.symm f.symm (b k) ap (by rw [f 0 _ (by omega)]; apply hpos)

end Bicomb.RootArray
