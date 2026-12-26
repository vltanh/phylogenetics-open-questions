module
public import RandomClippedNJ.Tail
public import RandomClippedNJ.Class
public import RandomClippedNJ.Order
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

theorem residualTail {X : Type} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hW : ∑ x, w x = 1) (D : ℕ → X → ℝ)
    (m n : ℕ) (R : ℝ) (hr : 0 < R) (hn : 1 ≤ n) (hm : 0 < m)
    (hD : ∀ j < m, ∀ x, |D j x| ≤ R)
    (hmean : ∀ j < m, ∀ g : X → ℝ,
      (∀ x y, (∀ i < j, D i x = D i y) → g x = g y) → ∑ x, w x * (g x * D j x) = 0) :
    ∑ x ∈ univ.filter (fun x => 2*R*Real.sqrt (3*(m:ℝ)*Real.log n) <
      |∑ i ∈ range m, D i x|), w x ≤ 2 / (n : ℝ)^6 := by
  have eq : 12 * ((m:ℝ)*R^2) * Real.log n = (2*R)^2 * (3*m*Real.log n) := by ring
  have sq : 2*R*Real.sqrt (3*(m:ℝ)*Real.log n) =
      Real.sqrt (12 * ((m:ℝ)*R^2) * Real.log n) := by
    rw [eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  simp_rw [sq]
  refine radiusTail w (fun x => ∑ i ∈ range m, D i x) n _ hw hn (by positivity) fun s => ?_
  rw [show s^2 * ((m:ℝ)*R^2) / 2 = m * s^2 * R^2 / 2 by ring]
  exact conditionalMGF w hw hW D _ _ _ hr.le hD hmean

theorem centeredRow {X : Type} [Fintype X] [Nonempty X] {I : Type} [Fintype I]
    (d D : X → X → ℝ) (i : X) (K : ℕ) (R u close : ℝ)
    (m : I → ℕ) (noise bias : I → ℝ) (hR : 0 ≤ R) (hu : 0 ≤ u)
    (hK : Fintype.card I ≤ K) (hsize : ∑ c, m c ≤ Fintype.card X)
    (hc : |close| ≤ R * K)
    (hn : ∀ c, |noise c| ≤ 2*R*Real.sqrt (3*(m c:ℝ)*Real.log (Fintype.card X)))
    (hb : ∀ c, |bias c| ≤ m c * u)
    (he : (∑ j, d i j) - (∑ j, D i j) = close + ∑ c, (noise c + bias c)) :
    |averageRow d i - averageRow D i| ≤ 2 * rowTolerance (Fintype.card X) K R + u := by
  have np : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have z := separated_class_bound (2*R) close K (Fintype.card X) m noise
    (by positivity) Fintype.card_pos hK hsize
    (hc.trans (by linarith [show 0 ≤ R*K by positivity])) hn
  have b : |∑ c, bias c| / Fintype.card X ≤ u := by
    rw [div_le_iff₀ np]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hb i).trans ?_)
    rw [← sum_mul, mul_comm u]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) hu
  unfold averageRow
  rw [← sub_div, he, sum_add_distrib, ← add_assoc, abs_div, abs_of_pos np]
  refine le_trans (div_le_div_of_nonneg_right (abs_add_le _ _) np.le) ?_
  rw [add_div]
  unfold rowTolerance at *
  linarith only [z,b]

end RandomClippedNJ
