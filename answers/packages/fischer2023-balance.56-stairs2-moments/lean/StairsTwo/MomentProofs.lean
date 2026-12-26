module

/- Adapted from the companion symmetric split toll formalization, PR #616
   (Apache-2.0), preserving the original finite probability model. -/

public import StairsTwo.Branching
import all StairsTwo.Defs
import all StairsTwo.Branching

public noncomputable section
namespace StairsTwo
open scoped BigOperators

private theorem row_index (M : Model) (t : Toll) (n i : ℕ) (F : ℝ → ℝ) :
    (average M i (fun l => average M (n-i) (fun r => F ((l.fork r).additiveScore t)))) =
    average M i (fun l => average M (n-i) (fun r => F (l.additiveScore t + r.additiveScore t + t i (n-i)))) := by
  apply average_congr
  intro l hl
  apply average_congr
  intro r hr
  simp only [Tree.additiveScore, Tree.raw, size_of_mem_allTrees hl, size_of_mem_allTrees hr]

theorem mean_recurrence (M : Model) (t : Toll) (n : ℕ) (hn : 2 ≤ n) :
    additiveMean M t n = ∑ i ∈ Finset.Ico 1 n, prob M n i * splitValue M t n i := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  conv_lhs => unfold additiveMean; rw [average_fork]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have hb := Finset.mem_Ico.mp hi
  have hi' : 0 < i := by omega
  have hj' : 0 < k+2-i := by omega
  have h := row_index M t (k+2) i id
  simp only [id_eq] at h
  rw [h]
  simp only [average_add, average_const _ _ hi', average_const _ _ hj']
  unfold splitValue additiveMean
  ring

theorem published_mean (M : Model) (t : Toll) (_hs : Symmetric t) (n : ℕ) (hn : 2 ≤ n) :
    additiveMean M t n = ∑ i ∈ Finset.Ico 1 n, prob M n i * splitValue M t n i :=
  mean_recurrence M t n hn

private theorem average_square_add (M : Model) (n : ℕ) (hn : 0 < n) (f : Tree → ℝ) (c : ℝ) :
    average M n (fun t => (f t + c)^2) =
      average M n (fun t => (f t)^2) + (2*c)*average M n f + c^2 := by
  calc
    _ = average M n (fun t => (f t)^2 + (2*c)*f t + c^2) :=
      average_congr M n (fun _ _ => by ring)
    _ = _ := by rw [average_add, average_add, average_mul, average_const M n hn]

theorem variance_raw (M : Model) (t : Toll) (n : ℕ) (hn : 0 < n) :
    additiveVariance M t n = average M n (fun u => (u.additiveScore t)^2) - (additiveMean M t n)^2 := by
  unfold additiveVariance
  simp only [sub_eq_add_neg]
  rw [average_square_add M n hn]
  change _ + _ * additiveMean M t n + _ = _
  ring

private theorem row_square (M : Model) (t : Toll) (n i : ℕ)
    (hi : 0 < i) (hj : 0 < n-i) (c : ℝ) :
    (average M i (fun l => average M (n-i)
      (fun r => ((l.fork r).additiveScore t - c)^2))) =
    additiveVariance M t i + additiveVariance M t (n-i) + (splitValue M t n i - c)^2 := by
  rw [row_index M t n i (fun x => (x-c)^2)]
  let d := t i (n-i)-c
  let mr := additiveMean M t (n-i)
  let lr := additiveMean M t i
  let sr := average M (n-i) (fun r => (r.additiveScore t)^2)
  let D := d + mr
  calc
    _ = average M i (fun l =>
        (sr-mr^2) + (l.additiveScore t + D)^2) := by
      apply average_congr
      intro l _
      have hh : (average M (n-i) (fun r => (l.additiveScore t + r.additiveScore t + t i (n-i) - c)^2)) =
          average M (n-i) (fun r => (r.additiveScore t + (l.additiveScore t+d))^2) :=
        average_congr M (n-i) (fun _ _ => by dsimp [d]; ring)
      rw [hh, average_square_add M (n-i) hj]
      change sr + 2 * (l.additiveScore t+d) * mr + (l.additiveScore t+d)^2 = _
      dsimp only [D]
      ring
    _ = _ := by
      rw [average_add, average_const M i hi, average_square_add M i hi,
          variance_raw M t i hi, variance_raw M t (n-i) hj]
      change sr-mr^2 + (_ + 2 * D * lr + D^2) = _
      unfold splitValue
      dsimp only [D,d,mr,lr,sr]
      ring

theorem variance_recurrence (M : Model) (t : Toll) (n : ℕ) (hn : 2 ≤ n) :
    additiveVariance M t n = additiveRootVariance M t n + ∑ i ∈ Finset.Ico 1 n,
      prob M n i * (additiveVariance M t i + additiveVariance M t (n-i)) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  conv_lhs => unfold additiveVariance; rw [average_fork]
  rw [additiveRootVariance, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hb := Finset.mem_Ico.mp hi
  rw [row_square M t (k+2) i (by omega) (by omega), ← mul_add]
  congr 1
  ring

theorem published_variance (M : Model) (t : Toll) (_hs : Symmetric t) (n : ℕ) (hn : 2 ≤ n) :
    additiveVariance M t n = additiveRootVariance M t n + ∑ i ∈ Finset.Ico 1 n,
      prob M n i * (additiveVariance M t i + additiveVariance M t (n-i)) :=
  variance_recurrence M t n hn

end StairsTwo
