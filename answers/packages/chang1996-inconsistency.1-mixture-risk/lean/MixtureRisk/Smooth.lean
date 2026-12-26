module
public import MixtureRisk.Geometry
public import MixtureRisk.Kernel
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {X : Type} [Fintype X] [Nonempty X]

omit [Nonempty X] in
private lemma channel_lower {m : ℝ} (hm : 0 ≤ m) (a b : X) :
    (1-m)/q X ≤ K m a b :=
  le_add_of_nonneg_right (ite_nonneg hm le_rfl)

private lemma wrong_lower {m n δ : ℝ}
    (hm : m ∈ Set.Ioo (0:ℝ) 1) (hn : n ∈ Set.Ioo (0:ℝ) 1)
    (hd : δ ∈ Set.Ioo (0:ℝ) 1) (x : X × X × X) :
    0 ≤ (1-δ)*((1-m)/q X * ((1-n)/q X) / q X) ∧
      (1-δ)*((1-m)/q X * ((1-n)/q X) / q X) ≤ wrong m n δ x := by
  have hq := (alphabet_pos X).le
  have md := div_nonneg (sub_nonneg.mpr hm.2.le) hq
  have nd := div_nonneg (sub_nonneg.mpr hn.2.le) hq
  have dd := sub_nonneg.mpr hd.2.le
  have km (a b : X) := md.trans (channel_lower hm.1.le a b)
  have kn (a b : X) := nd.trans (channel_lower hn.1.le a b)
  refine ⟨mul_nonneg dd (div_nonneg (mul_nonneg md nd) hq), ?_⟩
  unfold wrong
  apply le_add_of_le_of_nonneg
  · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul (channel_lower hm.1.le _ _) (channel_lower hn.1.le _ _) nd (km _ _)) hq) dd
  · exact div_nonneg (mul_nonneg hd.1.le (div_nonneg
      (sum_nonneg fun a _ => mul_nonneg (km a _) (kn a _)) hq)) hq

private lemma smooth_one {m n δ s : ℝ}
    (hm : m ∈ Set.Ioo (0:ℝ) 1) (hn : n ∈ Set.Ioo (0:ℝ) 1)
    (hd : δ ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) (x : X × X × X × X)
    (r : ℝ) (hr : 0 ≤ r) (h₁ : r ≤ K (1-s) x.1 x.1) (h₂ : r ≤ K (1-s) x.1 x.2.2.1) :
    wrong m n δ (x.1,x.2.1,x.2.2.2) * r^2 ≤ smooth m n δ s x := by
  have hw (y : X × X × X) : 0 ≤ wrong m n δ y :=
    (wrong_lower hm hn hd y).1.trans (wrong_lower hm hn hd y).2
  have hk (a b : X) := (row_pos (1-s) ⟨sub_nonneg.mpr hs.2.le,
    sub_lt_self _ hs.1⟩ a b).le
  unfold smooth
  refine le_trans ?_ (single_le_sum
    (fun z _ => mul_nonneg (mul_nonneg (hw _) (hk _ _)) (hk _ _)) (mem_univ x.1))
  rw [sq, mul_assoc (wrong _ _ _ _) (K _ _ _) (K _ _ _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ hr (hk _ _)) (hw _)

theorem smoothed (m n δ s : ℝ)
    (hm : m ∈ Set.Ioo (0:ℝ) 1) (hn : n ∈ Set.Ioo (0:ℝ) 1)
    (hd : δ ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) (x : X × X × X × X) :
    (1-δ)*((1-m)/q X * ((1-n)/q X) / q X)*(s/q X)^2 ≤ smooth m n δ s x := by
  have hk (a b : X) : s/q X ≤ K (1-s) a b := by
    simpa only [sub_sub_cancel] using channel_lower (sub_nonneg.mpr hs.2.le) a b
  refine le_trans ?_ (smooth_one hm hn hd hs x (s/q X)
    (div_nonneg hs.1.le (alphabet_pos X).le) (hk _ _) (hk _ _))
  exact mul_le_mul_of_nonneg_right (wrong_lower hm hn hd _).2 (sq_nonneg _)

theorem diag_bound (m n δ s : ℝ)
    (hm : m ∈ Set.Ioo (0:ℝ) 1) (hn : n ∈ Set.Ioo (0:ℝ) 1)
    (hd : δ ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) (x : X × X × X) :
    wrong m n δ x * (1-s)^2 ≤ smooth m n δ s (diag x) := by
  have hk : 1-s ≤ K (1-s) x.1 x.1 := by
    simp only [K, ite_true, sub_sub_cancel]
    exact le_add_of_nonneg_left (div_nonneg hs.1.le (alphabet_pos X).le)
  exact smooth_one hm hn hd hs (diag x) (1-s) (sub_nonneg.mpr hs.2.le) hk hk

end MixtureRisk
