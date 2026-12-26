module
public import MixtureRisk.Smooth
public import MixtureRisk.Separation
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I]

theorem retain (p : X × X × X → ℝ) (hp : law p)
    (m n δ s : ℝ) (hm : m ∈ Set.Ioo (0:ℝ) 1) (hn : n ∈ Set.Ioo (0:ℝ) 1)
    (hd : δ ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (pos : ∀ x : X × X × X, 0 < wrong m n δ x) :
    score p (wrong m n δ) + 2*Real.log (1-s) ≤ score p (smooth m n δ s ∘ diag) := by
  have sp := sub_pos.mpr hs.2
  calc
    _ = ∑ x, p x * Real.log (wrong m n δ x * (1-s)^2) := by
      simp_rw [fun x => Real.log_mul (pos x).ne' (pow_ne_zero 2 sp.ne'), Real.log_pow,
        mul_add, sum_add_distrib, ← sum_mul, hp.2]
      norm_num [score,mean]
    _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (mul_pos (pos x) (pow_pos sp 2)) (diag_bound m n δ s hm hn hd hs x))
      (hp.1 x)

theorem minimum (X : Type) [Fintype X] [Nonempty X] (m n δ s : ℝ)
    (hm : m ∈ Set.Ioo (0:ℝ) 1) (hn : n ∈ Set.Ioo (0:ℝ) 1)
    (hd : δ ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : X × X × X × X, c ≤ smooth m n δ s x := by
  refine ⟨_,?_,smoothed m n δ s hm hn hd hs⟩
  have hq := alphabet_pos X
  have a := sub_pos.mpr hm.2
  have b := sub_pos.mpr hn.2
  have d := sub_pos.mpr hd.2
  have u := hs.1
  positivity

end MixtureRisk
