module

public import Rogers.Balanced
import all Rogers.Defs
import all Rogers.Branching

@[expose] public noncomputable section
namespace Rogers
open scoped BigOperators

def diagonal (i j : ℕ) : ℝ := if i = j then 1 else 0

private theorem on_fork (M : Model) (i j : ℕ) (F : ℝ → ℝ) :
    (average M i (fun l => average M j (fun r => F (l.fork r).balanced))) =
      average M i (fun l => average M j (fun r => F ((l.balanced : ℝ) + r.balanced + diagonal i j))) := by
  apply average_congr
  intro l hl
  apply average_congr
  intro r hr
  simp only [Tree.balanced, size_of_mem_allTrees hl, size_of_mem_allTrees hr, diagonal, Nat.cast_add]
  congr 2
  split <;> norm_num

theorem first_recurrence (M : Model) (n : ℕ) (hn : 2 ≤ n) :
    balancedFirst M n = ∑ i ∈ Finset.Ico 1 n, prob M n i *
      (balancedFirst M i + balancedFirst M (n-i) + diagonal i (n-i)) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  conv_lhs => unfold balancedFirst; rw [average_fork]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_Ico.mp hi
  have he := on_fork M i (k+2-i) id
  simp only [id_eq] at he
  rw [he]
  simp only [id_eq, average_add, average_const M i (show 0 < i from by omega),
    average_const M (k+2-i) (show 0 < k+2-i from by omega), balancedFirst]

private theorem second_on_fork (M : Model) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    (average M i (fun l => average M j (fun r =>
        ((l.fork r).balanced : ℝ) * (((l.fork r).balanced : ℝ) - 1)))) =
      balancedSecond M i + balancedSecond M j + 2 * balancedFirst M i * balancedFirst M j +
      2 * diagonal i j * (balancedFirst M i + balancedFirst M j) := by
  rw [on_fork M i j (fun x => x * (x-1))]
  have hd : (diagonal i j)^2 = diagonal i j := by
    by_cases h : i=j <;> norm_num [diagonal, h]
  calc
    _ = average M i (fun l => average M j (fun r =>
        (l.balanced : ℝ) * ((l.balanced : ℝ)-1) +
        (r.balanced : ℝ) * ((r.balanced : ℝ)-1) +
        (2*(l.balanced : ℝ)) * r.balanced +
        (2*diagonal i j) * l.balanced + (2*diagonal i j) * r.balanced)) := by
      apply average_congr
      intro l _
      apply average_congr
      intro r _
      linear_combination hd
    _ = _ := by
      have hp : (average M i fun l => (2 * (l.balanced : ℝ)) * balancedFirst M j) =
          (2 * balancedFirst M j) * balancedFirst M i := by
        change _ = (2 * balancedFirst M j) * average M i (fun l => (l.balanced : ℝ))
        rw [← average_mul]
        exact average_congr M i (fun _ _ => by ring)
      simp only [average_add, average_const M j hj, average_const M i hi, average_mul]
      change balancedSecond M i + balancedSecond M j +
        (average M i fun l => (2 * (l.balanced : ℝ)) * balancedFirst M j) +
        ((2 * diagonal i j) * balancedFirst M i) +
        ((2 * diagonal i j) * balancedFirst M j) = _
      rw [hp]
      ring

theorem second_recurrence (M : Model) (n : ℕ) (hn : 2 ≤ n) :
    balancedSecond M n = ∑ i ∈ Finset.Ico 1 n, prob M n i *
      (balancedSecond M i + balancedSecond M (n-i) + 2 * balancedFirst M i * balancedFirst M (n-i) +
        2 * diagonal i (n-i) * (balancedFirst M i + balancedFirst M (n-i))) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  conv_lhs => unfold balancedSecond; rw [average_fork]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_Ico.mp hi
  rw [second_on_fork M i (k+2-i) (by omega) (by omega)]

@[simp] theorem first_leaf (M : Model) : balancedFirst M 1 = 0 := by
  simp [balancedFirst, average, total, allTrees, Tree.balanced]

@[simp] theorem second_leaf (M : Model) : balancedSecond M 1 = 0 := by
  simp [balancedSecond, average, total, allTrees, Tree.balanced]

end Rogers
