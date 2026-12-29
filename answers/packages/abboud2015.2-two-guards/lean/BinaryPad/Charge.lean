module
public import BinaryPad.Extract
@[expose] public noncomputable section
namespace BinaryPad
open scoped Classical
open Finset

variable {k : ℕ}

theorem combined_mass (ls : Fin k → List Word) (D e : ℕ)
    (bad : Lonely ls e) (ws : List Word) (h : ∀ w ∈ ws, w.length ≤ D) :
    mass ws + D*k*ws.length ≤ e*ws.length + D*(∑ i, cost (ls i) ws) := by
  induction ws with
  | nil => simp [mass,cost]
  | cons w ws ih =>
    have atLeast (i : Fin k) : 1 ≤ tax (ls i) w := by
      unfold tax
      split <;> omega
    have piece : w.length + D*k ≤ e + D*(∑ i, tax (ls i) w) := by
      by_cases u : w.length ≤ e
      · have c : k ≤ ∑ i, tax (ls i) w := by
          simpa using sum_le_sum (s := univ) (fun i _ => atLeast i)
        exact Nat.add_le_add u (Nat.mul_le_mul_left _ c)
      have z : ¬∀ i, fits (ls i) w := fun v => u (bad w v)
      obtain ⟨j,p⟩ := not_forall.mp z
      have gt : (∑ _i : Fin k, 1) < ∑ i, tax (ls i) w := by
        apply sum_lt_sum (fun i _ => atLeast i)
        exact ⟨j,mem_univ _,by simp [tax,p]⟩
      have c := Nat.mul_le_mul_left D (show k+1 ≤ ∑ i, tax (ls i) w by simp at gt;omega)
      rw [Nat.mul_succ] at c
      have m := h w (by simp)
      omega
    have tail := ih (fun a m => h a (by simp [m]))
    simp only [mass,cost,List.length_cons,List.map_cons,List.sum_cons,sum_add_distrib,
      mul_add,mul_one] at tail ⊢
    omega

theorem anchor_cost (l ws : List Word) (h : ∀ w ∈ ws, fits l w) :
    cost l ws = ws.length := by
  induction ws with
  | nil => simp [cost]
  | cons w ws ih =>
    have m : tax l w = 1 := by simp [tax,h w (by simp)]
    change tax l w + cost l ws = ws.length+1
    rw [m,ih (fun a g => h a (by simp [g])),add_comm]

end BinaryPad
