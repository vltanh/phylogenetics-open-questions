module

public import Rogers.Main
import all Rogers.Defs
import all Rogers.Branching

@[expose] public noncomputable section
namespace Rogers
open scoped BigOperators

theorem j_add_balanced (t : Tree) : t.j + t.balanced = t.size - 1 := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    have hlp := l.size_pos
    have hrp := r.size_pos
    by_cases he : l.size = r.size <;> simp [Tree.j, Tree.balanced, Tree.size, he] <;> omega

theorem mean_from_balanced (M : Model) (n : ℕ) (hn : 0 < n) :
    mean M n = ((n - 1 : ℕ) : ℝ) - balancedFirst M n := by
  rw [mean, balancedFirst, ← average_const M n hn ((n - 1 : ℕ) : ℝ), ← average_sub]
  apply average_congr M n
  intro t ht
  have h := j_add_balanced t
  rw [size_of_mem_allTrees ht] at h
  have hr : (t.j : ℝ) + (t.balanced : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h
  linarith

theorem variance_from_balanced (M : Model) (n : ℕ) (hn : 0 < n) :
    variance M n = balancedSecond M n + balancedFirst M n - (balancedFirst M n)^2 := by
  let b : Tree → ℝ := fun t => t.balanced
  let m := balancedFirst M n
  have hm : average M n b = m := rfl
  have hsq : (average M n fun t => (b t - m)^2) =
      (average M n fun t => b t * (b t - 1)) + m - m^2 := by
    have he : (average M n fun t => (b t - m)^2) =
        average M n (fun t => b t * (b t - 1)) + average M n b -
        average M n (fun t => (2 * m) * b t) + average M n (fun _ => m^2) := by
      rw [← average_add, ← average_sub, ← average_add]
      apply average_congr M n
      intro t _
      ring
    rw [he, average_mul, average_const M n hn, hm]
    ring
  rw [variance, mean_from_balanced M n hn]
  calc
    _ = average M n (fun t => (b t - m)^2) := by
      apply average_congr M n
      intro t ht
      have h := j_add_balanced t
      rw [size_of_mem_allTrees ht] at h
      have hr : (t.j : ℝ) + b t = ((n - 1 : ℕ) : ℝ) := by dsimp [b]; exact_mod_cast h
      change ((t.j : ℝ) - (↑(n - 1 : ℕ) - m))^2 = (b t - m)^2
      rw [show (t.j : ℝ) - (↑(n - 1 : ℕ) - m) = -(b t - m) by linarith, neg_sq]
    _ = _ := hsq

end Rogers
