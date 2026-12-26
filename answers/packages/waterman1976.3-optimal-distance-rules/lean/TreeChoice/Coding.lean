module
public import TreeChoice.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

variable {W L : Type}

theorem code_range (base : W → W → ℕ) (k : Sym2 W → ℕ) (δ : ℝ)
    (pos : 0 < δ) (x y : W) (ne : x ≠ y) :
    (base x y : ℝ) + δ/2 ≤ coded base k δ x y ∧
      coded base k δ x y < (base x y : ℝ) + δ := by
  have upper : 1 / ((k s(x,y) : ℝ) + 2) ≤ 1/2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (le_add_of_nonneg_left (by positivity))
  have lower : 0 < 1 / ((k s(x,y) : ℝ) + 2) := by positivity
  rw [coded, ite_eq_right ne]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left upper pos.le]
  linarith only [mul_pos pos lower]

theorem code_metric (base : W → W → ℕ) (k : Sym2 W → ℕ) (δ : ℝ)
    (hd : genuine (fun x y => (base x y : ℝ))) (pos : 0 < δ) :
    genuine (coded base k δ) := by
  have diag (x : W) : coded base k δ x x = 0 := by simp [coded]
  have strict (x y : W) (ne : x ≠ y) : 0 < coded base k δ x y :=
    lt_of_lt_of_le (by positivity) (code_range base k δ pos x y ne).1
  have nn (x y : W) : 0 ≤ coded base k δ x y := by
    by_cases h : x = y
    · subst y
      exact (diag x).ge
    exact (strict x y h).le
  refine ⟨nn, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      by_contra ne
      exact (strict x y ne).ne' h
    rintro rfl
    exact diag x
  · intro x y
    by_cases h : x = y
    · rw [h]
    have sym : (base x y : ℝ) = base y x := hd.2.2.1 x y
    rw [coded, coded, ite_eq_right h, ite_eq_right (Ne.symm h), sym,
      Sym2.eq_swap (a := x) (b := y)]
  intro x y z
  by_cases h : x = z
  · subst z
    rw [diag]
    exact add_nonneg (nn x y) (nn y x)
  by_cases hxy : x = y
  · subst y
    rw [diag, zero_add]
  by_cases hyz : y = z
  · subst z
    rw [diag, add_zero]
  linarith only [hd.2.2.2 x y z, (code_range base k δ pos x z h).2,
    (code_range base k δ pos x y hxy).1, (code_range base k δ pos y z hyz).1]

theorem decode (base : W → W → ℕ) (k : Sym2 W → ℕ) (δ : ℝ)
    (inj : Function.Injective k) (pos : 0 < δ) (small : δ ≤ 1)
    (x y z w : W) (ne : x ≠ y) (other : z ≠ w)
    (eq : coded base k δ x y = coded base k δ z w) :
    s(x,y) = s(z,w) := by
  have integer (a b : W) (hne : a ≠ b) : ⌊coded base k δ a b⌋₊ = base a b := by
    obtain ⟨lo, hi⟩ := code_range base k δ pos a b hne
    apply (Nat.floor_eq_iff (le_trans (by positivity) lo)).mpr
    exact ⟨(le_add_of_nonneg_right (by positivity)).trans lo,
      hi.trans_le (add_le_add le_rfl small)⟩
  have same : base x y = base z w := by
    rw [← integer x y ne, ← integer z w other, eq]
  rw [coded, coded, ite_eq_right ne, ite_eq_right other, same] at eq
  have frac := mul_left_cancel₀ pos.ne' (add_left_cancel eq)
  apply inj
  simpa only [sub_right_inj, one_div, inv_inj, add_left_inj, Nat.cast_inj] using frac

theorem maximal (base : W → W → ℕ) (k : Sym2 W → ℕ) (δ : ℝ)
    (hd : genuine (fun x y => (base x y : ℝ))) (inj : Function.Injective k)
    (pos : 0 < δ) (small : δ ≤ 1) (d : W → W → ℝ) (hm : genuine d) :
    refines (distances (L := L) (coded base k δ)) (distances d) := by
  have zero := (code_metric base k δ hd pos).2.1
  intro f g eq
  funext i j
  have same : coded base k δ (f i) (f j) = coded base k δ (g i) (g j) :=
    congrFun (congrFun eq i) j
  have diag : f i = f j ↔ g i = g j := by
    rw [← zero, ← zero, same]
  unfold distances
  by_cases h : f i = f j
  · rw [(hm.2.1 _ _).mpr h, (hm.2.1 _ _).mpr (diag.mp h)]
  have pair := decode base k δ inj pos small _ _ _ _ h (mt diag.mpr h) same
  rcases Sym2.eq_iff.mp pair with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
  rw [a,b,hm.2.2.1]

end TreeChoice
