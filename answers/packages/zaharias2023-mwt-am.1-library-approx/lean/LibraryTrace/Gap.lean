module
public import LibraryTrace.Round
public import LibraryTrace.Encode
public import LibraryTrace.Pairs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LibraryTrace
open Finset Filter
open scoped Classical

private lemma gap_arithmetic {a W U R m s t : ℕ} (hw : 0 < W) (hm : 2 * a * m ≤ R)
    (ha : 1 ≤ a) (hR : 0 < R) (hU : U ≤ R) (hl : R ≤ U + m)
    (ht : W * t ≤ R * s) (hs : R * s ≤ W * (t + m)) :
    0 < U ∧ (2 * a * W ≤ 2 * a * s + W → a * U ≤ a * t + U) ∧
    (2 * a * s ≤ W → a * t ≤ U) := by
  have h : 2 * m ≤ R := le_trans (by nlinarith) hm
  refine ⟨by omega,fun yes => ?_,fun no => ?_⟩
  · have key : 2 * a * R ≤ 2 * a * t + 2 * R := by
      apply Nat.le_of_mul_le_mul_left _ hw
      linarith only [Nat.mul_le_mul_left R yes, Nat.mul_le_mul_left (2*a) hs,
        Nat.mul_le_mul_left W hm]
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le ha
    rw [hb] at key ⊢
    nlinarith only [key, Nat.mul_le_mul_left b hU]
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * W by omega)
    have hh : R ≤ 2 * U := by omega
    linarith only [Nat.mul_le_mul_left R no, Nat.mul_le_mul_left (2*a) ht,
      Nat.mul_le_mul_left W hh]

theorem rounded_gap {k : ℕ} {width : Layout k} (w : Weights width) (a R : ℕ)
    (hw : 0 < mass w) (ha : 1 ≤ a) (hR : 0 < R) (hm : 2 * a * supportSize w ≤ R) :
    0 < mass (scaled w R) ∧ mass (scaled w R) ≤ R ∧
    ∀ t : Trace width,
      (2 * a * mass w ≤ 2 * a * score w t + mass w →
        a * mass (scaled w R) ≤ a * score (scaled w R) t + mass (scaled w R)) ∧
      (2 * a * score w t ≤ mass w → a * score (scaled w R) t ≤ mass (scaled w R)) := by
  obtain ⟨hU,hl,hs⟩ := scaled_bounds w R hw
  have ht : 2 * supportSize w ≤ R := le_trans (by nlinarith) hm
  exact ⟨by omega,hU,fun t => (gap_arithmetic hw hm ha hR hU hl (hs t).1 (hs t).2).2⟩

end LibraryTrace
