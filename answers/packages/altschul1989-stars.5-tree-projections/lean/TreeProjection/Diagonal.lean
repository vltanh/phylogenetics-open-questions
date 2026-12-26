module
public import TreeProjection.Star
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeProjection
open Finset
open scoped Classical

theorem column_price (s : Step) :
    ca s + cb s ≤ heavy s ∧ ca s + cc s ≤ heavy s ∧ cb s + cc s ≤ heavy s ∧
    ca s + cl s ≤ heavy s + lightCost s ∧ cb s + cl s ≤ heavy s + lightCost s ∧
    cc s + cl s ≤ heavy s + lightCost s := by
  rcases s with ⟨a,b,c,l,i⟩
  cases a <;> cases b <;> cases c <;> cases l <;> fin_cases i <;> decide

theorem segment_price (w : List Step) :
    total ca w + total cb w ≤ total heavy w ∧
    total ca w + total cc w ≤ total heavy w ∧
    total cb w + total cc w ≤ total heavy w ∧
    total ca w + total cl w ≤ total heavy w + total lightCost w ∧
    total cb w + total cl w ≤ total heavy w + total lightCost w ∧
    total cc w + total cl w ≤ total heavy w + total lightCost w := by
  induction w with
  | nil => simp [total]
  | cons s w ih =>
    have col := column_price s
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem range_bound (p q : List Step) (m : ℕ)
    (a : total ca p + total ca q = m) (b : total cb p + total cb q = m)
    (c : total cc p + total cc q = m) :
    2*m + (hi (total ca p) (total cb p) (total cc p) -
      low (total ca p) (total cb p) (total cc p)) ≤ total heavy p + total heavy q := by
  have pre := segment_price p
  have post := segment_price q
  unfold hi low
  omega

theorem synchronous (p q : List Step) (m : ℕ)
    (a : total ca p + total ca q = m) (b : total cb p + total cb q = m)
    (c : total cc p + total cc q = m)
    (l : total cl p + total cl q = m) (t : ℝ) (pos : 0 < t)
    (cap : (total heavy p : ℝ) + total heavy q +
      t * (total lightCost p + (total lightCost q : ℝ)) ≤ 2 * m) :
    total ca p = total cb p ∧ total cb p = total cc p ∧ total cc p = total cl p := by
  have pre := segment_price p
  have post := segment_price q
  have lower : 2 * (m : ℝ) ≤ (total heavy p : ℝ) + total heavy q := by
    exact_mod_cast (show 2*m ≤ total heavy p + total heavy q by omega)
  have zero : total lightCost p + total lightCost q ≤ 0 := by
    have h := le_of_mul_le_mul_left
      (show t * ((total lightCost p : ℝ) + total lightCost q) ≤ t * 0 by linarith) pos
    exact_mod_cast h
  have upper : total heavy p + total heavy q ≤ 2*m := by
    exact_mod_cast (show (total heavy p : ℝ) + total heavy q ≤ 2 * m by
      linarith [show 0 ≤ t * ((total lightCost p : ℝ) + total lightCost q) by positivity])
  omega

end TreeProjection
