module
public import CavenderQuartet.Sign
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CavenderQuartet
open Finset
open scoped Classical


lemma linear {n : ℕ} (w : Fin n → ℝ) (v : Fin n → Law) (i : Fin 7) :
    moments (fun x => ∑ j, w j * v j x) i = ∑ j, w j * moments (v j) i := by
  simp only [moments,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem mixture_null {m : ℕ} (s : Split) (weights : Fin m → ℝ) (regimes : Fin m → Law)
    (hnonneg : ∀ j, 0 ≤ weights j)
    (hc : ∀ j, respectsSplit s (moments (regimes j))) :
    respectsSplit s (moments (fun x => ∑ j, weights j * regimes j x)) := by
  unfold respectsSplit
  rw [linear,linear,linear]
  exact ⟨sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j).1 (hnonneg j),
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j).2 (hnonneg j)⟩

theorem average_null {n : ℕ} (hn : n ≠ 0) (s : Split) (L : Fin n → Law)
    (hc : ∀ k, respectsSplit s (moments (L k))) :
    score (averageMoments L) ≤ 0 := by
  have h : respectsSplit s (averageMoments L) :=
    ⟨div_le_div_of_nonneg_right (sum_le_sum fun j _ => (hc j).1) (by positivity),
     div_le_div_of_nonneg_right (sum_le_sum fun j _ => (hc j).2) (by positivity)⟩
  have hi := le_min h.1 h.2
  apply sub_nonpos.mpr
  cases s
  · exact le_max_of_le_left hi
  · exact le_max_of_le_right (le_max_of_le_left hi)
  · exact le_max_of_le_right (le_max_of_le_right hi)

theorem score_error (m estimated : Moments) (eta : ℝ)
    (he : ∀ i, |estimated i - m i| ≤ 2 * eta) :
    |score estimated - score m| ≤ 4 * eta := by
  unfold score
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (he 6) ?_).trans (show 2*eta + 2*eta ≤ 4*eta by linarith))
  repeat' first
    | exact he _
    | refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    | refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)

end CavenderQuartet
