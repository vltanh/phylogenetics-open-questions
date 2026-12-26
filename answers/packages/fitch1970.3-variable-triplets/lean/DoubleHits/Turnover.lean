module
public import DoubleHits.Segments
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DoubleHits
open Finset
open scoped Classical

variable {I : Type} [Fintype I]

theorem average_loss (c self other : ℝ) (hc : c ≠ 0) :
    (self + (c-1)*other)/c = mix (1/c) self other ∧
    (other + (c-1)*other)/c = other ∧
    (0 + (c-1)*other)/c = (1-1/c)*other := by
  unfold mix
  constructor
  · field_simp
  constructor <;> field_simp <;> ring

theorem feasible (c mean other : ℝ) (hc : 1 < c) :
    (∃ self : ℝ, 0 ≤ self ∧ self ≤ 1 ∧ 0 ≤ other ∧ other ≤ 1 ∧
      (self + (c-1)*other)/c = mean) ↔
    max 0 ((c*mean-1)/(c-1)) ≤ other ∧ other ≤ min 1 (c*mean/(c-1)) := by
  have pos : 0 < c-1 := by linarith
  have hn : c ≠ 0 := by linarith
  rw [max_le_iff,le_min_iff,div_le_iff₀ pos,le_div_iff₀ pos]
  constructor
  · rintro ⟨self,l,h,z,o,e⟩
    rw [div_eq_iff hn] at e
    exact ⟨⟨z,by nlinarith⟩,o,by nlinarith⟩
  · rintro ⟨⟨z,h⟩,o,l⟩
    refine ⟨c*mean-(c-1)*other,by nlinarith,by nlinarith,z,o,?_⟩
    rw [div_eq_iff hn]
    ring

theorem persistence (s : ℕ → ℝ) (init : s 0 = 1)
    (l h : ℝ) (hi : h ≤ 1) (lh : l ≤ h)
    (bound : ∀ n, (1-h)*s n ≤ s (n+1) ∧ s (n+1) ≤ (1-l)*s n) (r : ℕ) :
    (1-h)^r ≤ s r ∧ s r ≤ (1-l)^r := by
  induction r with
  | zero => simp [init]
  | succ r ih =>
    rw [pow_succ',pow_succ']
    exact ⟨le_trans (mul_le_mul_of_nonneg_left ih.1 (by linarith)) (bound r).1,
      le_trans (bound r).2 (mul_le_mul_of_nonneg_left ih.2 (by linarith))⟩

theorem static_ratio (r : I → ℝ) (hr : law r) (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
    (n : ℝ) (hn : n ≠ 0) :
    ((∑ i, (x*r i)*(y*r i))/n) / (((∑ i, x*r i)/n)*((∑ i, y*r i)/n)) =
      n * ∑ i, r i^2 := by
  have e (i) : x*r i*(y*r i) = (x*y)*r i^2 := by ring
  simp only [e,← mul_sum,hr.2,mul_one]
  field_simp

theorem static_support (r : I → ℝ) (hr : law r) (n c : ℝ)
    (uniform : ∀ i, r i = 0 ∨ r i = 1/c) :
    (n * ∑ i, r i^2) = n/c := by
  have eq (i) : r i ^ 2 = (1/c)*r i := by
    rcases uniform i with h|h <;> rw [h] <;> ring
  simp only [eq,← mul_sum,hr.2]
  ring

end DoubleHits
