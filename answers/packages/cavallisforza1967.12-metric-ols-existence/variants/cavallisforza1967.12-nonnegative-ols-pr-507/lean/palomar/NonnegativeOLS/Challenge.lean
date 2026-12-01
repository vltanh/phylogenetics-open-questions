import NonnegativeOLS.Defs

open scoped BigOperators
open NonnegativeOLS
namespace NonnegativeOLSChallenge

theorem local_ray_inner {P : Type*} [Fintype P] (r v : P → ℝ) (h : LocalRay r v) : 0 ≤ dot r v := by
  sorry

theorem block_zero {G : Type*} [Fintype G] [DecidableEq G] (C : G → G → ℝ)
    (hd : ∀ i, C i i = 0) (hr : ∀ i, (∑ j, C i j) = 0)
    (hp : ∀ i j, i ≠ j → 0 ≤ (∑ l, C i l) + (∑ l, C j l) - 2*C i j) :
    ∀ i j, C i j = 0 := by
  sorry

theorem normal_min {E P : Type*} [Fintype E] [Fintype P]
    (A : E → P → ℝ) (w : E → ℝ) (d : P → ℝ)
    (hn : ∀ e, dot (residual A w d) (A e) = 0) :
    ∀ z, score A w d ≤ score A z d := by
  sorry

theorem refined_min {S E P : Type*} [Fintype E] [Fintype P]
    (A : S → E → P → ℝ) (pendant : S → E → Prop) (d : P → ℝ)
    (t : S) (w : E → ℝ) (s : S) (v : E → ℝ)
    (hb : Best A pendant d t w) (hr : Refined A pendant d t w s v) :
    (∀ e, 0 ≤ v e) ∧ Best A pendant d s v ∧
    (∀ z, score (A s) v d ≤ score (A s) z d) := by
  sorry

theorem global_rejection_exact {S E P : Type*} [Fintype E] [Fintype P]
    (A : S → E → P → ℝ) (pendant : S → E → Prop) (d : P → ℝ)
    (hmin : ∃ t w, Feasible pendant t w ∧ Best A pendant d t w)
    (hrefine : ∀ t w, Feasible pendant t w → Best A pendant d t w →
      ∃ s v, Refined A pendant d t w s v) :
    ∃ s v, (∀ e, 0 ≤ v e) ∧ Best A pendant d s v ∧
      (∀ z, score (A s) v d ≤ score (A s) z d) := by
  sorry

theorem strict_pendant_positive (a b c w : ℝ) (h : c < a+b) (he : 2*w = a+b-c) : 0 < w := by
  sorry

theorem bad_pendant (w : ℝ) (h : 2*w = 1+1-3) : w = -1/2 := by
  sorry

theorem nonmetric_three (x y z : ℝ) (h : ∀ a b c : ℝ, loss3 x y z ≤ loss3 a b c) :
    x = -1/2 := by
  sorry

theorem quartet_obstruction : (3/4+3/4 : ℝ) = 3/2 ∧ (3/4+3/4-1/2 : ℝ) = 1 ∧
    ¬ FourPoint (3 : ℝ) 2 2 := by
  sorry

end NonnegativeOLSChallenge
