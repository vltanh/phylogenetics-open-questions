module

public import ThinBinets.Approx
public import ThinBinets.Search

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {F : Type} [Field F] [Fintype F]

omit [Field F] in
theorem table_score (T D : F → F → ℝ) (t : Plan F) :
    score (table T D) t = objective T D t := by
  simp only [score,table,objective,directedScore,← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  generalize t.call x y = c
  fin_cases c <;> simp

/-- `thm:relative` A sufficiently fine board and long sample give relative error at most epsilon on dense inputs. -/
theorem dense_ratio {T D : F → F → ℝ} (hT : ∀ x y, 0 ≤ T x y ∧ T x y ≤ 1)
    (hD : SimpleDigraph D) {k : ℕ} (hk : 0 < k) {ε ρ : ℝ} (pe : 0 < ε)
    (fine : 192 ≤ ε * ρ * k)
    (dense : ρ * FieldSize F ^ 2 ≤ 16 * (totalWeight T + totalWeight D))
    {idx : F → ℕ} (inj : Injective idx) {I : Finset F} (long : 4*(k:ℝ)^6 ≤ I.card)
    {t : Plan F} (win : Wins (table T D) (Board k) idx I t) (s : Plan F) :
    (1-ε) * objective T D s ≤ objective T D t := by
  have b : Bounded (table T D) := by
    intro x y c
    unfold table
    split_ifs
    · exact hT x y
    · rcases hD.2 x y with e|e <;> norm_num [e]
    norm_num
  have pos : 0 < FieldSize F := field_pos F
  have big : 4 ≤ (I.card:ℝ) * (1/(k:ℝ)^3)^2 := by
    field_simp
    exact long
  have close (u : Plan F) : objective T D u ≤ objective T D t + 4 * FieldSize F ^ 2 / k := by
    have e := dense_bound hk b inj (by positivity) big win u
    rw [table_score,table_score] at e
    apply e.trans_eq
    field_simp
    ring
  have budget : 3 * (4 * FieldSize F ^ 2 / k) ≤ ε * (totalWeight T + totalWeight D) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right fine (sq_nonneg (FieldSize F)),
      mul_le_mul_of_nonneg_left dense (by positivity : 0 ≤ ε*k)]
  obtain ⟨_,_,_,u,_,high,_⟩ := input_bound hD T (fun x y => (hT x y).1)
    (show 1 ≤ FieldSize F+1 by linarith) (by nlinarith [sq_nonneg (FieldSize F)])
  rcases le_total (objective T D u) (objective T D s) with h|h
  · linarith only [budget,close s,mul_le_mul_of_nonneg_left
      (high.trans (mul_le_mul_of_nonneg_left h (by norm_num))) pe.le]
  have nonneg : 0 ≤ objective T D t := by
    rw [← table_score]
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => (b x y _).1
  by_cases l : ε ≤ 1
  · linarith only [budget,close u,mul_le_mul_of_nonneg_left high pe.le,
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr l)]
  have z : 0 ≤ objective T D s := by
    rw [← table_score]
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => (b x y _).1
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) z).trans nonneg

end
end ThinBinets
