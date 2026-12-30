module

public import Bicomb.Offspring

@[expose] public noncomputable section

namespace Bicomb.YuleRule
open GroupElimination

variable {v : ℕ → ℕ → ℝ} (h : ChildRule yule v)

include h

theorem three : v 1 2 = 1/3 := by
  have e := h.down 1 1 (by decide) (by decide)
  norm_num [h.base, h.symm 2 1 (by decide) (by decide), yule_split, fac, Nat.factorial] at e
  linarith

theorem four : v 1 3 = (1-3*v 2 2)/4 := by
  have e := h.down 1 2 (by decide) (by decide)
  norm_num [three h, yule_split, fac, Nat.factorial] at e
  linarith

theorem five : v 1 4 = 9*(1-5*v 2 2)/40 ∧ v 2 3 = (45*v 2 2-1)/80 := by
  have a := h.down 1 3 (by decide) (by decide)
  have b := h.down 2 2 (by decide) (by decide)
  norm_num [four h, h.symm 3 2 (by decide) (by decide), yule_split, fac, Nat.factorial] at a b
  constructor <;> linarith

theorem six :
    v 1 5 = (19-135*v 2 2+80*v 3 3)/84 ∧
    v 2 4 = (27*v 2 2-44*v 3 3-1)/42 := by
  have a := h.down 1 4 (by decide) (by decide)
  have b := h.down 2 3 (by decide) (by decide)
  norm_num [(five h).1, (five h).2, yule_split, fac, Nat.factorial] at a b
  constructor <;> linarith

theorem seven :
    v 1 6 = 5*(1-9*v 2 2+10*v 3 3)/21 ∧
    v 2 5 = (171*v 2 2-400*v 3 3-7)/252 ∧
    v 3 4 = (9*v 2 2+200*v 3 3-1)/420 := by
  have a := h.down 1 5 (by decide) (by decide)
  have b := h.down 2 4 (by decide) (by decide)
  have c := h.down 3 3 (by decide) (by decide)
  norm_num [(six h).1, (six h).2, h.symm 4 3 (by decide) (by decide),
    yule_split, fac, Nat.factorial] at a b c
  constructor
  · linarith
  constructor <;> linarith

private theorem eq_six :
    162*(v 2 2)^2 - 180*v 2 2*v 3 3 - 99*v 2 2 + 220*v 3 3 + 5 = 0 := by
  obtain ⟨z,hz⟩ := h.pair 4 (by decide)
  have a := hz 1 3 (by decide) (by decide) rfl
  have b := hz 2 2 (by decide) (by decide) rfl
  have e : _ := sub_eq_zero.mpr ((congrArg (· * v 1 3) b).trans
    ((show z * v 2 2 * v 1 3 = z * v 1 3 * v 2 2 by ring).trans (congrArg (· * v 2 2) a).symm))
  norm_num [four h, (six h).1, (six h).2, h.symm 4 2 (by decide) (by decide),
    yule_split, yule_clade, yuleClade, fac, Nat.factorial] at e
  linear_combination -1512 * e

private theorem eq_seven :
    5265*(v 2 2)^2 - 9000*v 2 2*v 3 3 - 2322*v 2 2 + 5000*v 3 3 + 113 = 0 := by
  obtain ⟨z,hz⟩ := h.pair 5 (by decide)
  have a := hz 1 4 (by decide) (by decide) rfl
  have b := hz 2 3 (by decide) (by decide) rfl
  have e : _ := sub_eq_zero.mpr ((congrArg (· * v 1 4) b).trans
    ((show z * v 2 3 * v 1 4 = z * v 1 4 * v 2 3 by ring).trans (congrArg (· * v 2 3) a).symm))
  norm_num [(five h).1, (five h).2, (seven h).1, (seven h).2.1, (seven h).2.2,
    h.symm 4 3 (by decide) (by decide), yule_split, yule_clade, yuleClade, fac, Nat.factorial] at e
  linear_combination -100800 * e

/-- The quartet split is forced by cherry deletion with four or five survivors. -/
theorem quartet : v 2 2 = 1/9 := by
  have e : (9*v 2 2 - 1)^2 * (45*v 2 2 - 1) = 0 := by
    linear_combination ((9000*v 2 2-5000)/140) * eq_six h +
      ((220-180*v 2 2)/140) * eq_seven h
  rcases mul_eq_zero.mp e with he|he
  · have hz := sq_eq_zero_iff.mp he
    linarith
  · have hv : v 2 2 = 1/45 := by linarith
    have a := eq_six h
    rw [hv] at a
    linarith [h.nonneg 3 3 (by decide) (by decide)]

end Bicomb.YuleRule
