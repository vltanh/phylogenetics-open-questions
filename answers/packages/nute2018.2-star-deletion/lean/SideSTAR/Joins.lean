module
public import SideSTAR.Weights
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SideSTAR
open Finset
open scoped Classical

theorem scoreDiff (j : ℕ) (a o h b : ℝ) (u v : Fin j → ℝ) :
    q (j+3) o b (h+o+∑ i, v i) - q (j+3) a b (h+a+∑ i, u i) =
      ∑ i, (o-a+u i-v i) := by
  rw [sum_sub_distrib, sum_add_distrib, sum_const]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, q]
  ring

theorem opposite (a b c d e f : ℝ) :
    q 4 a (a+b+c) (a+d+e) = q 4 f (f+b+d) (f+c+e) := by
  unfold q
  ring

theorem signSum (j : ℕ) (hj : 0 < j) (g : Fin j → ℝ) (pos : ∀ i, 0 < g i) :
    0 < ∑ i, g i := by
  exact sum_pos (fun i _ => pos i) ⟨⟨0,hj⟩, mem_univ _⟩

theorem avgPos (x y t : ℝ) (px : 0 < x) (py : 0 < y)
    (pt : 0 ≤ t) (qt : t ≤ 1) : 0 < mean x y t := by
  unfold mean
  rcases eq_or_lt_of_le pt with rfl|ht
  · simpa
  exact add_pos_of_pos_of_nonneg (mul_pos ht px)
    (mul_nonneg (sub_nonneg.mpr qt) py.le)

theorem reduction (a o u v x y d : ℝ) :
    o-a+join u x d-join v y d = mean (o-a+u-v) (o-a+x-y) (1/2) := by
  unfold join mean
  ring

theorem averages (a u v x y t : ℝ) :
    mean u x t - a = mean (u-a) (x-a) t ∧
    mean v y t - mean u x t = mean (v-u) (y-x) t := by
  unfold mean
  constructor <;> ring

theorem tripleMeans (x y : ℝ) :
    ((x+y)+x+x)/3 = ab x y ∧ ((x+x)+x+x)/3 = ac x := by
  unfold ab ac
  constructor <;> ring

theorem high (x y a o u v e : ℝ) (px : 0 < x) (h : 12*e < y-x)
    (ha : |a+ab x y| ≤ e) (ho : |o| ≤ e)
    (hu : |u+ac x| ≤ e) (hv : |v| ≤ e) :
    0 < o-a+u-v ∧ a < o ∧ a < u := by
  unfold ab at ha
  unfold ac at hu
  have he := (abs_nonneg _).trans ho
  rw [abs_le] at ha ho hu hv
  constructor
  · linarith
  constructor <;> linarith

theorem low (x y a o u v e : ℝ) (px : 3*e < 2*x) (h : 12*e < x-y)
    (ha : |a+ab x y| ≤ e) (ho : |o| ≤ e)
    (hu : |u+ac x| ≤ e) (hv : |v| ≤ e) :
    o-a+u-v < 0 ∧ u < a ∧ u < v := by
  unfold ab at ha
  unfold ac at hu
  have he := (abs_nonneg _).trans ho
  rw [abs_le] at ha ho hu hv
  constructor
  · linarith
  constructor <;> linarith

theorem interval (x y : ℝ) (px : 0 < x) (ne : y ≠ x) :
    ∃ e : ℝ, 0 < e ∧ (12*e < y-x ∨ (3*e < 2*x ∧ 12*e < x-y)) := by
  rcases lt_or_gt_of_ne ne with l|g
  · refine ⟨min (x/3) ((x-y)/24), lt_min (by linarith) (by linarith),
      Or.inr ⟨?_,?_⟩⟩
    · linarith [min_le_left (x/3) ((x-y)/24)]
    linarith [min_le_right (x/3) ((x-y)/24)]
  exact ⟨(y-x)/24, by linarith, Or.inl (by linarith)⟩

end SideSTAR
