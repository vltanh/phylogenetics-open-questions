module
public import PathAdequacy.Margins
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PathAdequacy
open Finset
open scoped Classical

variable {n m : ℕ}

theorem switch_sum (j : Fin n) (F G : Sample n m → ℝ) (nn : ∀ x, 0 ≤ G x)
    (h : ∀ i l (x : Sample n m), span j (x i) → loopAt j (x l) → F x ≤ G (swapEnds i l x)) :
    (∑ x, F x * tally (span j) x * tally (loopAt j) x) ≤
    ∑ x, G x * tally (into j) x * tally (fromAt j) x := by
  rw [tally_mul,tally_mul]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro l _
  let e : Sample n m ≃ Sample n m :=
    ⟨swapEnds i l,swapEnds i l,switched i l,switched i l⟩
  rw [← Equiv.sum_comp e (fun x => if into j (x i) ∧ fromAt j (x l) then G x else 0)]
  apply sum_le_sum
  intro x _
  split
  · rename_i a
    have s : into j (e x i) ∧ fromAt j (e x l) := by
      change into j (swapEnds i l x i) ∧ fromAt j (swapEnds i l x l)
      simp [into,fromAt,swapEnds,a.2.1,a.2.2,a.1.1,a.1.2]
    rw [ite_eq_left s]
    exact h i l x a.1 a.2
  · split <;> simp [nn]

theorem switch_mass (j : Fin n) (w : Obs n → ℝ) (hw : ∀ a, 0 ≤ w a) (hp : LocalBound w)
    (F : Sample n m → ℝ) (nn : ∀ x, 0 ≤ F x) (same : preserves j F) (k : ℕ) :
    let p := fun x => productLaw w x * F x
    (∑ x, (if tally (span j) x = k+1 then 2*p x else 0) *
        tally (span j) x * tally (loopAt j) x) ≤
    ∑ x, (if tally (span j) x = k then p x else 0) *
        tally (into j) x * tally (fromAt j) x := by
  intro p
  have pos (x : Sample n m) : 0 ≤ p x :=
    mul_nonneg (prod_nonneg fun i _ => hw _) (nn x)
  apply switch_sum
  · intro x
    split <;> simp [pos]
  intro i l x a b
  have d := (shifted j i l x a b).1
  simp only [d,Nat.succ_inj]
  split
  · dsimp only [p]
    rw [same i l x a b,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (edge_product w hw hp j i l x a b) (nn _)
  · exact le_rfl

theorem ratio_step (j : Fin n) (w : Obs n → ℝ) (hw : ∀ a, 0 ≤ w a) (hp : LocalBound w)
    (F : Sample n m → ℝ) (nn : ∀ x, 0 ≤ F x) (same : preserves j F)
    (L R : ℕ) (c : ℝ) (marg : ∀ x, F x ≠ 0 →
      before j x = L ∧ after j x = R ∧
      (occupies j x : ℝ) = L + (R:ℝ) + 2*c) (k : ℕ) :
    let a := byCount (fun x => productLaw w x * F x) (tally (span j))
    a (k+1) * (2 * (k+1:ℝ) * (c+k+1)) ≤ a k * ((L-k:ℝ)*(R-k:ℝ)) := by
  intro a
  have h := switch_mass j w hw hp F nn same k
  dsimp only at h
  have h0 (x : Sample n m) (p : F x ≠ 0) (r : ℕ) (e : tally (span j) x = r) :
      (tally (into j) x : ℝ) = L - (r:ℝ) ∧ (tally (fromAt j) x : ℝ) = R - (r:ℝ) ∧
      (tally (loopAt j) x : ℝ) = c + r := by
    obtain ⟨l,t,b⟩ := marg x p
    rw [before,e] at l
    rw [after,e] at t
    rw [occupies] at b
    push_cast at b
    have s := congrArg Nat.cast (α := ℕ) (β := ℝ) l
    have u := congrArg Nat.cast (α := ℕ) (β := ℝ) t
    push_cast at s u
    exact ⟨by linarith,by linarith,by linarith⟩
  unfold a byCount
  rw [sum_mul,sum_mul]
  refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
  · apply sum_congr rfl
    intro x _
    by_cases p : F x = 0
    · simp [p]
    split
    · rename_i e
      rw [(h0 x p _ e).2.2,e]
      push_cast
      ring
    simp
  · apply sum_congr rfl
    intro x _
    by_cases p : F x = 0
    · simp [p]
    split
    · rename_i e
      rw [(h0 x p _ e).1,(h0 x p _ e).2.1]
      ring
    simp

end PathAdequacy
