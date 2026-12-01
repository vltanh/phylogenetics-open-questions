import NonnegativeOLS.Main

open scoped BigOperators
open NonnegativeOLS
namespace NonnegativeOLSChallenge

theorem local_ray_inner {P : Type*} [Fintype P] (r v : P → ℝ) (h : LocalRay r v) : 0 ≤ dot r v := by
  exact NonnegativeOLS.local_ray_inner r v h

theorem block_zero {G : Type*} [Fintype G] [DecidableEq G] (C : G → G → ℝ)
    (hd : ∀ i, C i i = 0) (hr : ∀ i, (∑ j, C i j) = 0)
    (hp : ∀ i j, i ≠ j → 0 ≤ (∑ l, C i l) + (∑ l, C j l) - 2*C i j) :
    ∀ i j, C i j = 0 := by
  exact NonnegativeOLS.block_zero C hd hr hp

theorem normal_min {E P : Type*} [Fintype E] [Fintype P]
    (A : E → P → ℝ) (w : E → ℝ) (d : P → ℝ)
    (hn : ∀ e, dot (residual A w d) (A e) = 0) :
    ∀ z, score A w d ≤ score A z d := by
  exact NonnegativeOLS.normal_min A w d hn

theorem refined_min {S E P : Type*} [Fintype E] [Fintype P]
    (A : S → E → P → ℝ) (pendant : S → E → Prop) (d : P → ℝ)
    (t : S) (w : E → ℝ) (s : S) (v : E → ℝ)
    (hb : Best A pendant d t w) (hr : Refined A pendant d t w s v) :
    (∀ e, 0 ≤ v e) ∧ Best A pendant d s v ∧
    (∀ z, score (A s) v d ≤ score (A s) z d) := by
  exact NonnegativeOLS.refined_min A pendant d t w s v hb hr

theorem global_rejection_exact {S E P : Type*} [Fintype E] [Fintype P]
    (A : S → E → P → ℝ) (pendant : S → E → Prop) (d : P → ℝ)
    (hmin : ∃ t w, Feasible pendant t w ∧ Best A pendant d t w)
    (hrefine : ∀ t w, Feasible pendant t w → Best A pendant d t w →
      ∃ s v, Refined A pendant d t w s v) :
    ∃ s v, (∀ e, 0 ≤ v e) ∧ Best A pendant d s v ∧
      (∀ z, score (A s) v d ≤ score (A s) z d) := by
  exact NonnegativeOLS.global_rejection_exact A pendant d hmin hrefine

theorem strict_pendant_positive (a b c w : ℝ) (h : c < a+b) (he : 2*w = a+b-c) : 0 < w := by
  exact NonnegativeOLS.strict_pendant_positive a b c w h he

theorem bad_pendant (w : ℝ) (h : 2*w = 1+1-3) : w = -1/2 := by
  exact NonnegativeOLS.bad_pendant w h

theorem nonmetric_three (x y z : ℝ) (h : ∀ a b c : ℝ, loss3 x y z ≤ loss3 a b c) :
    x = -1/2 := by
  exact NonnegativeOLS.nonmetric_three x y z h

theorem quartet_obstruction : (3/4+3/4 : ℝ) = 3/2 ∧ (3/4+3/4-1/2 : ℝ) = 1 ∧
    ¬ FourPoint (3 : ℝ) 2 2 := by
  exact NonnegativeOLS.quartet_obstruction 

end NonnegativeOLSChallenge
