module

public import SplitTest.Scan
public import SplitTest.ThresholdDefs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {α β C δ : ℝ} {n : ℕ}

theorem calibrated (hn : 0 < n) (h : 0 < α) (c : 0 < C) :
    C * tail n (radius n C α) ≤ α := by
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have pos : 0 < C/α := by positivity
  have b : 2 * Real.log (C / α) / n ≤ (radius n C α)^2 := by
    unfold radius
    rcases le_total 0 (2 * Real.log (C / α) / n) with l|l
    · exact (Real.sq_sqrt l).symm.le
    · exact l.trans (sq_nonneg _)
  have l : -(n:ℝ) * (radius n C α)^2 / 2 ≤ -Real.log (C/α) := by
    nlinarith [(div_le_iff₀ nn).mp b]
  calc C * tail n (radius n C α)
    _ ≤ C * Real.exp (-Real.log (C/α)) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr l) c.le
    _ = α := by rw [Real.exp_neg,Real.exp_log pos]; field_simp

theorem radius_small (hn : 0 < n) (hd : 0 < δ)
    (h : 162 * Real.log (C / α) ≤ (n:ℝ) * δ^2) : radius n C α ≤ δ/9 := by
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  apply (div_le_iff₀ nn).mpr
  linarith

variable {T A : Type} [Fintype T] [Fintype A] {p : A → ℝ} {X : A → Table T}

theorem level_for [Nonempty T] (hn : 0 < n) (ha : 0 < α) (h : Law p) (b : Bounded X)
    (unit : UnitTable (meanTable p X)) (tie : Ties (meanTable p X)) :
    chance (iid n p) (scan X (radius n (2 * (Fintype.card T : ℝ)^2) α)) ≤ α :=
  (scan_level n hn h b unit tie (Real.sqrt_nonneg _)).trans (calibrated hn ha (by positivity))

theorem power_for (hn : 0 < n) (hb : 0 < β) (hd : 0 < δ) (h : Law p) (b : Bounded X)
    (unit : UnitTable (meanTable p X)) {i j k l : T} (gap : Margin (meanTable p X) i j k l δ)
    (enough : budget (Fintype.card T) δ α β ≤ n) :
    chance (iid n p) (fun x => ¬scan X (radius n (2 * (Fintype.card T : ℝ)^2) α) x) ≤ β := by
  have h' := (div_le_iff₀ (by positivity : 0 < δ^2)).mp enough
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 162),max_le_iff] at h'
  have first := radius_small hn hd h'.1
  have second := radius_small hn hd h'.2
  refine le_trans (scan_miss n hn h b unit gap (u:=radius n 12 β) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) ?_) (calibrated hn hb (by norm_num : (0:ℝ) < 12))
  linarith

end SplitTest
