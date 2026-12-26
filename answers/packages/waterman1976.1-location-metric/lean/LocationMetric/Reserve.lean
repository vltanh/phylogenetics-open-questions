module
public import LocationMetric.Weave
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocationMetric
open Finset
open scoped ENNReal NNReal

variable {α : Type} [DecidableEq α]

namespace Join

def Budget (d : Prices α) (f s : Spacing) (k : ℕ) (x z : List α) (b : ℝ≥0) : Prop :=
  ∃ A, IsAlignment x z A ∧
   (staged d f s k A ≤ b ∨
    (0 < k ∧ ∀ a : α,
      d (some a) none + s (k-1) + (d none (some a) + f 0 + staged d f f 0 A) ≤ b))

variable {d : Prices α} {f s : Spacing} {k : ℕ} {x z : List α} {b : ℝ≥0}

theorem Budget.done (h : Budget d f s 0 x z b) :
    ∃ A, IsAlignment x z A ∧ staged d f s 0 A ≤ b := by
  obtain ⟨A,ok,h|h⟩ := h
  · exact ⟨_,ok,h⟩
  · exact (Nat.not_lt_zero _ h.1).elim

theorem Budget.raise (h : Budget d f s k x z b) {b' : ℝ≥0} (le : b ≤ b') :
    Budget d f s k x z b' := by
  obtain ⟨A,ok,h|h⟩ := h
  · exact ⟨_,ok,.inl (h.trans le)⟩
  · exact ⟨_,ok,.inr ⟨h.1,fun a => (h.2 a).trans le⟩⟩

omit [DecidableEq α] in
theorem pair_ok {A : List (Column α)} (ok : IsAlignment x z A) (a : α) :
    IsAlignment (a :: x) (a :: z) ((some a,none) :: (none,some a) :: A) :=
  cons_ok (cons_ok ok none (some a) (by simp)) (some a) none (by simp)

theorem Budget.matching (h : Budget d f s (k+1) x z b) (a : α) :
    Budget d f s k (a :: x) (a :: z) b := by
  obtain ⟨A,ok,h|h⟩ := h
  · exact ⟨_,cons_ok ok (some a) (some a) (by simp),.inl (by simpa [staged] using h)⟩
  · exact ⟨_,pair_ok ok a,.inl (by simpa [staged] using h.2 a)⟩

theorem change_run (d : Prices α) (f s : Spacing) (x y : ℕ) (c : ℝ≥0)
    (charge : ∀ j, s (x+j) ≤ c + f (y+j)) (A : List (Column α)) :
    staged d f s x A ≤ c + staged d f f y A := by
  induction A generalizing x y with
  | nil => simp [staged]
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    rw [staged,staged]
    split
    · exact ih _ _ (fun j => by simpa [Nat.add_comm 1 j, add_assoc] using charge (1+j))
    · have h : s x ≤ c + f y := by simpa using charge 0
      calc
        _ ≤ d a b + (c + f y) + staged d f f 0 A := by gcongr
        _ = _ := by ac_rfl

theorem current (d : Prices α) {f s : Spacing} (lower : f ≤ s)
    (mono : Monotone s) (i : ℕ) (A : List (Column α)) :
    staged d f f 0 A ≤ staged d f s i A := by
  suffices h : ∀ j, staged d f f j A ≤ staged d f s (i+j) A by simpa using h 0
  intro j
  induction A generalizing j with
  | nil => simp [staged]
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    rw [staged,staged]
    split
    · simpa only [add_assoc] using ih (j+1)
    · exact add_le_add (add_le_add le_rfl ((lower j).trans (mono (by omega)))) le_rfl

end Join

end LocationMetric
