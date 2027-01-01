module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Identifying single-column contrasts from three-lineage populations

Each choice of outgroup yields one linear equation in the three resolved moments.
A fixed choice of pendant rates separates the mode assignments. Repetitions among the four mode labels give additional symmetries.
-/

@[expose] public noncomputable section

open Finset

namespace CasterGTR

abbrev Leaves := Fin 4
abbrev Modes (ι : Type*) := Leaves → ι

variable {ι : Type*}

def pendant (rate : ι → ℝ) (m : Modes ι) (s : Leaves → ℝ) : ℝ :=
  Real.exp (∑ i, -(rate (m i) * s i))

abbrev Contrast := Fin 3 → (Leaves → ℝ) → ℝ → ℝ

/-- The singleton factors are positive. Equal factors identify equal
modes and hence equal moments under the corresponding exchange of leaves. Paper `lem:rows`. -/
theorem resolve_outgroups {a b c d A B C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ab : b = c → A = B) (ac : b = d → A = C) (bc : c = d → B = C)
    (ra : b*A + c*B + d*C = 0) (rb : a*A + d*B + c*C = 0)
    (rc : d*A + a*B + b*C = 0) (rd : c*A + b*B + a*C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hsum : A + B + C = 0 := by
    apply (mul_eq_zero.mp (show (a+b+c+d)*(A+B+C) = 0 by
      linear_combination ra + rb + rc + rd)).resolve_left
    positivity
  have hA (h : A ≠ 0) : a+b = c+d := by
    have e : (a+b-c-d)*A = 0 := by
      linear_combination ra + rb - (c+d)*hsum
    linarith [(mul_eq_zero.mp e).resolve_right h]
  have hB (h : B ≠ 0) : a+c = b+d := by
    have e : (a+c-b-d)*B = 0 := by
      linear_combination ra + rc - (b+d)*hsum
    linarith [(mul_eq_zero.mp e).resolve_right h]
  have hC (h : C ≠ 0) : a+d = b+c := by
    have e : (a+d-b-c)*C = 0 := by
      linear_combination ra + rd - (b+c)*hsum
    linarith [(mul_eq_zero.mp e).resolve_right h]
  have hab (h : A ≠ 0) (k : B ≠ 0) := ab (by linarith [hA h, hB k])
  have hac (h : A ≠ 0) (k : C ≠ 0) := ac (by linarith [hA h, hC k])
  have hbc (h : B ≠ 0) (k : C ≠ 0) := bc (by linarith [hB h, hC k])
  by_cases u : A = 0
  · by_cases v : B = 0
    · exact ⟨u, v, by linarith⟩
    · have w : C ≠ 0 := by intro w; apply v; linarith
      exact False.elim (v (by linarith [hbc v w]))
  · by_cases v : B = 0
    · have w : C ≠ 0 := by intro w; apply u; linarith
      exact False.elim (u (by linarith [hac u w]))
    · have w : C ≠ 0 := by intro w; apply u; linarith [hab u v]
      exact False.elim (u (by linarith [hab u v, hac u w]))


/-- The column of a row identifies a split, in order AB, AC and AD.
The entry is the leaf paired with the outgroup in that split. -/
def mate : Leaves → Fin 3 → Leaves :=
  ![![1, 2, 3], ![0, 3, 2], ![3, 0, 1], ![2, 1, 0]]

/-- The law of the endpoint states on an internal edge of length x is K x. -/
def internal {α : Type*} [Fintype α] (K : ℝ → α → α → ℝ) (f : ι → α → ℝ)
    (m : Modes ι) (x : ℝ) (q : Fin 3) : ℝ :=
  ∑ u, ∑ v, K x u v * (f (m 0) u * f (m (mate 0 q)) u *
    f (m (mate 0 (q+1))) v * f (m (mate 0 (q+2))) v)

def singletonFactor (rate : ι → ℝ) (m : Modes ι) (x : ℝ) (i : Leaves) : ℝ :=
  Real.exp (-(rate (m i) * x))

variable {α : Type*} [Fintype α] [Fintype ι]

/-- The spectral mean of an arbitrary contrast on one resolved tree. -/
def treeMean (rate : ι → ℝ) (K : ℝ → α → α → ℝ) (f : ι → α → ℝ)
    (w : Modes ι → ℝ) (q : Fin 3) (s : Leaves → ℝ) (x : ℝ) : ℝ :=
  ∑ m, w m * internal K f m x q * pendant rate m s

omit [Fintype ι] in
/-- At simple spectrum the outgroup equations determine every internal moment. Paper `lem:rows`. -/
theorem resolve_moment {rate : ι → ℝ} (hr : Function.Injective rate)
    {K : ℝ → α → α → ℝ} {f : ι → α → ℝ} {c : ℝ} {m : Modes ι} {x : ℝ} (hx : 0 < x)
    (coeff : ∀ o, (∑ q, singletonFactor rate m x (mate o q) * (c * internal K f m x q)) = 0) :
    ∀ q, c * internal K f m x q = 0 := by
    let z := singletonFactor rate m x
    have eq {i j : Leaves} (e : z i = z j) : m i = m j := by
      apply hr
      exact mul_right_cancel₀ hx.ne' (neg_injective (Real.exp_injective e))
    let v := fun q => c * internal K f m x q
    have hv (p q : Fin 3) (e : m (mate 0 p) = m (mate 0 q))
        (e' : ∀ u, f (m (mate 0 (p+1))) u * f (m (mate 0 (p+2))) u =
          f (m (mate 0 (q+1))) u * f (m (mate 0 (q+2))) u) : v p = v q := by
      simp only [v, internal, e, mul_assoc, e']
    have ab (h : z 1 = z 2) : v 0 = v 1 := by
      have e := eq h
      apply hv 0 1 e
      intro u
      change f (m 2) u * f (m 3) u = f (m 3) u * f (m 1) u
      rw [e, mul_comm]
    have ac (h : z 1 = z 3) : v 0 = v 2 := by
      have e := eq h
      apply hv 0 2 e
      intro u
      change f (m 2) u * f (m 3) u = f (m 1) u * f (m 2) u
      rw [e, mul_comm]
    have bc (h : z 2 = z 3) : v 1 = v 2 := by
      have e := eq h
      apply hv 1 2 e
      intro u
      change f (m 3) u * f (m 1) u = f (m 1) u * f (m 2) u
      rw [e, mul_comm]
    have row (o : Leaves) :
        z (mate o 0) * v 0 + z (mate o 1) * v 1 + z (mate o 2) * v 2 = 0 := by
      simpa only [Fin.sum_univ_three] using coeff o
    obtain ⟨h₀, h₁, h₂⟩ := resolve_outgroups (a := z 0) (b := z 1) (c := z 2) (d := z 3)
      (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _) ab ac bc
      (row 0) (row 1) (row 2) (row 3)
    intro q
    fin_cases q
    · exact h₀
    · exact h₁
    · exact h₂

end CasterGTR
