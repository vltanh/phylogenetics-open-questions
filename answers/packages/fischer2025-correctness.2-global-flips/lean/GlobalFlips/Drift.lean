module
public import GlobalFlips.Model
import Mathlib.Tactic
@[expose] public noncomputable section
namespace GlobalFlips
open Finset
open scoped Classical

variable {X : Type*} {n : ℕ} {F : Fin n → Equiv.Perm X} {w t s : X → ℤ}

theorem byColour {a k u d : ℤ} (h : Counts n a k u d) :
    (h.red.flat : ℤ) + 2*h.red.down + h.red.b + h.red.e = 2*k ∧
    (h.blue.flat : ℤ) + 2*h.blue.down + h.blue.b + h.blue.e = 2*k ∧
    d ≤ 2*k ∧ (n:ℤ) - 4*k ≤ u - d ∧
    (4*k < n → (n:ℤ) - 4*k + 1 ≤ u - d) ∧
    (9 ≤ n → k = 2 → u ≤ 2 → n = 9 ∧ (a = 4 ∨ a = 5)) := by
  have hs := h.size
  have hc := h.colour
  have hp := h.plus
  have hm := h.minus
  have hf := h.first
  have hg := h.second
  have hr := h.root
  have r := h.red.total
  have b := h.blue.total
  have rs := h.red.stars
  have bs := h.blue.stars
  have rb := h.red.boundary
  have bb := h.blue.boundary
  omega

theorem driftIdentity (H : TreeData F w t) (x : X) :
    ∑ i, change F t x i = rises F t x - falls F t x := by
  unfold rises falls
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have b := H.lip x i
  split_ifs <;> omega

theorem profile (H : TreeData F w t) : Profile F t := by
  refine ⟨H.pos, H.lip, ?_, ?_⟩
  · intro x
    rcases (H.pos x).eq_or_lt with h|h
    · simp [falls, H.constant x h.symm, ← h]
    · exact (byColour (H.counts x h).some).2.2.1
  · intro x
    rcases (H.pos x).eq_or_lt with h|h
    · simp [H.constant x h.symm, ← h]
    · rw [driftIdentity H]
      exact (byColour (H.counts x h).some).2.2.2.1

variable [Fintype X]

theorem pairData (H : Input F w t s) : Pair F t s := by
  exact ⟨H.inv, profile H.left, profile H.right, H.base, H.split, H.equal⟩

end GlobalFlips
