module
public import LocationMetric.Reserve
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocationMetric
open Finset
open scoped ENNReal NNReal

variable {α : Type} [DecidableEq α]

namespace Join

variable {d : Prices α} {f s : Spacing} {k : ℕ} {x z : List α} {b : ℝ≥0}

theorem first_reset (hs : ∀ j, s j ≤ s 0 + f j)
    (d : Prices α) (A : List (Column α)) :
    staged d f s 0 A ≤ s 0 + staged d f f 0 A := by
  exact change_run d f s 0 0 _ (fun j => by simpa using hs j) A

theorem cancel (price : PriceMetric d) (m : Monotone s)
    (hs : ∀ j, s j ≤ s 0 + f j) (safe : Safe d f s)
    (a u : Option α) (ne : a ≠ u) (rest : Budget d f f 0 x z b) (k : ℕ) :
    Budget d f s k (put a x) (put a z) (d a u + s k + (d u a + f 0) + b) := by
  obtain ⟨A,ok,le⟩ := rest.done
  rcases safe with ⟨rfl,sub⟩|⟨c,_,gaps,subs⟩
  · have h (i : ℕ) (hi : i ≤ k+1) : staged d s s i A ≤ d a u + s k + (d u a + s 0) + b := by
      have h' (j : ℕ) : s (i+j) ≤ s k + s (0+j) := by
        simpa using (m (show i+j ≤ k+j+1 by omega)).trans (sub k j)
      refine (change_run d s s i 0 (s k) h' A).trans (add_le_add ?_ le)
      exact le_add_right (le_add_left le_rfl)
    cases a with
    | none => exact ⟨_,ok,.inl (h k (by omega))⟩
    | some a =>
      exact ⟨_,cons_ok ok (some a) (some a) (by simp),
        .inl (by simpa [staged] using h (k+1) le_rfl)⟩
  · have cheap : c ≤ d a u := by
      cases a <;> cases u
      · contradiction
      · rw [price.2.1,gaps]
      · rw [gaps]
      · exact subs _ _ (fun eq => ne (congrArg some eq))
    have cheap' : c ≤ d u a := (price.2.1 a u) ▸ cheap
    have pay (t : α) (i : ℕ) (hi : i ≤ k) :
        d (some t) none + s i + (d none (some t) + f 0 + staged d f f 0 A) ≤
          d a u + s k + (d u a + f 0) + b := by
      rw [price.2.1 none (some t),gaps,← add_assoc]
      exact add_le_add (add_le_add (add_le_add cheap (m hi)) (add_le_add cheap' le_rfl)) le
    cases a with
    | some a => exact ⟨_,pair_ok ok a,.inl (by simpa [staged] using pay a k le_rfl)⟩
    | none =>
      cases k with
      | zero =>
        refine ⟨_,ok,.inl ((first_reset hs d A).trans (add_le_add ?_ le))⟩
        exact le_add_right (le_add_left le_rfl)
      | succ k => exact ⟨_,ok,.inr ⟨by omega,fun t => pay t _ (by omega)⟩⟩

end Join

end LocationMetric
