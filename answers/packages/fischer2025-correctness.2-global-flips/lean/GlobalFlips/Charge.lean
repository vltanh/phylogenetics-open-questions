module
public import GlobalFlips.Margin
public import GlobalFlips.Drift
import Mathlib.Tactic
@[expose] public noncomputable section
namespace GlobalFlips
open Finset
open scoped Classical

variable {X : Type*} [Fintype X] {n : ℕ} {F : Fin n → Equiv.Perm X} {w t s : X → ℤ}

theorem outflow (H : Input F w t s) (hn : 9 ≤ n) (x : X) :
    2 * mark t s x ≤ ∑ i, charge t s x (F i x) ∧
    (active t s x → (∑ i, charge t s x (F i x)) ≤ 2 → balanced n w x) := by
  by_cases hx : active t s x
  · have h1 : t x = 1 ∧ 1 < s x := by unfold active at hx; omega
    rw [mark, ite_eq_left hx]
    by_cases hs : s x = 2
    · have h : (∑ i, charge t s x (F i x)) = rises F s x := by
        refine sum_congr rfl fun i _ => ?_
        have b := H.right.lip x i
        unfold change at b ⊢
        simp only [charge, upstream, bonus, hx, hs, true_and]
        split_ifs <;> omega
      obtain ⟨_,_,_,_,p,q⟩ := byColour (H.right.counts x (by omega)).some
      rw [h]
      have nn : 0 ≤ falls F s x := by unfold falls; positivity
      exact ⟨by omega, fun _ => q hn hs⟩
    · have drift : 6 ≤ ∑ i, change F t x i := by
        have a := (byColour (H.left.counts x (by omega)).some).2.2.2.2.1
        rw [driftIdentity H.left]
        omega
      have b := lowerSlope (profile H.left) (profile H.right) 1 x h1 6 drift
      have e : (∑ i, charge t s x (F i x)) = ∑ i, upstream t s 1 x (F i x) := by
        simp [charge, bonus, hs]
      rw [e]
      constructor
      · omega
      · intro _; omega
  · have p : ¬(t x = 1 ∧ 1 < s x) := by unfold active at hx; omega
    simp [mark, charge, upstream, bonus, hx, p]

theorem edgeBound (H : Input F w t s) (x : X) (i : Fin n) :
    charge t s x (F i x) ≤ mark t s x * gain t s 2 (F i x) +
      (if t x = t (F i x) then residual t s (F i x) - residual t s x else 0) := by
  have a := H.left.lip x i
  have b := H.right.lip x i
  have c := H.base (F i x)
  unfold change at a b
  have r (y : X) : residual t s y = if t y = 1 then max (s y - 2) 0 else 0 := by
    simp only [residual, gain, mark, active]
    by_cases h : t y = 1
    · simp only [h, ↓reduceIte, true_and]
      split <;> omega
    · simp [h]
  rw [r, r]
  by_cases hx : active t s x
  · have h1 : t x = 1 ∧ 1 < s x := by unfold active at hx; omega
    simp only [charge, upstream, bonus, mark, gain, hx, ite_eq_left h1,
      ↓reduceIte, one_mul]
    simp only [h1.1, ↓reduceIte, true_and]
    by_cases hs : s x = 2
    · simp only [hs, true_and]
      split_ifs <;> omega
    · simp only [hs, false_and]
      rw [max_eq_left (show 0 ≤ s x - 2 by omega)]
      split_ifs <;> try omega
      all_goals contradiction
  · have p : ¬(t x = 1 ∧ 1 < s x) := by unfold active at hx; omega
    simp only [charge, upstream, bonus, mark, gain, hx, p, ↓reduceIte, zero_mul, false_and]
    unfold active at hx
    split_ifs <;> omega

end GlobalFlips
