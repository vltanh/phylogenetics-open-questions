module
public import CherryCuts.Overlap
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CherryCuts
open Finset
open scoped Classical

theorem glue (k u v a b : ℕ)
    (unmarked : k ≤ 1 + u + v)
    (opt : 1 + u + v ≤ k ∨ a + b ≤ k)
    (merge : a < u+1 → b < v+1 → k ≤ a + b)
    (lu : u ≤ a) (lv : v ≤ b) :
    k = separation u v a b := by
  unfold separation
  omega

theorem paired (x : ℝ) (hx : 0 ≤ x) (small : 2*x ≤ 1)
    (a b : ℕ) (la : 0 < a) (lb : 0 < b) :
    probe x a b + probe x b a ≤ x := by
  rcases eq_or_lt_of_le (show 1 ≤ a from la) with h|ha <;> rcases eq_or_lt_of_le (show 1 ≤ b from lb) with k|hb
  · subst a b
    simpa [probe] using hx
  · subst a
    simp [probe,hb]
  · subst b
    simp [probe,ha]
  · simp [probe,ha,hb,min_eq_right (show 2 ≤ a from ha),
      min_eq_right (show 2 ≤ b from hb)]
    nlinarith

theorem shared (x : ℝ) (hx : 0 ≤ x) (small : 2*x ≤ 1)
    (a b u v : ℕ) (la : 0 < a) (lb : 0 < b) (lu : 0 < u) (lv : 0 < v) :
    probe x a b + probe x b a + x * (probe x u v + probe x v u) ≤ 1 := by
  have p := paired x hx small a b la lb
  have q := paired x hx small u v lu lv
  nlinarith [mul_le_mul_of_nonneg_left q hx]

theorem coreBound (x : ℝ) (hx : 0 ≤ x) (small : 2*x ≤ 1) (c : Core) :
    c.mass x ≤ x := by
  induction c with
  | stop => exact le_rfl
  | fork p q a b =>
    rw [Core.mass]
    exact mul_le_of_le_one_right hx (by linarith)

theorem overhead (x : ℝ) (hx : 0 ≤ x) (small : 2*x ≤ 1) (p q : Core) :
    (Core.fork p q).mass x ≤ 2*x^2 := by
  rw [Core.mass]
  have a := coreBound x hx small p
  have b := coreBound x hx small q
  nlinarith

end CherryCuts
