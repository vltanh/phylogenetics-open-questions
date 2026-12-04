module

public import CollessMoments.Branching
import all CollessMoments.Defs
import all CollessMoments.Branching

public noncomputable section
namespace CollessMoments
open scoped BigOperators

theorem weighted_size (f : ℕ → ℝ) (x : Tree) : x.weightedSize f = childSize f x.size := by
  induction x with
  | leaf => simp [Tree.weightedSize, childSize, Tree.size]
  | fork l r hl hr =>
    have hL := l.size_pos
    have hR := r.size_pos
    have h : l.size+r.size-1 = (l.size-1)+(r.size-1)+1 := by omega
    simp only [Tree.weightedSize, Tree.size, hl, hr, childSize, h, Nat.cast_add, Nat.cast_one]
    ring

private theorem row_index (M : Model) (t : Toll) (n i : ℕ) (F : ℝ → ℝ) :
    (average M i (fun l => average M (n-i) (fun r => F ((l.fork r).index t)))) =
    average M i (fun l => average M (n-i) (fun r => F (l.index t + r.index t + t i (n-i)))) := by
  apply average_congr
  intro l hl
  apply average_congr
  intro r hr
  rw [Tree.index, size_of_mem_allTrees hl, size_of_mem_allTrees hr]

theorem mean_recurrence (M : Model) (t : Toll) (n : ℕ) (hn : 2 ≤ n) :
    mean M t n = ∑ i ∈ Finset.Ico 1 n, prob M n i * splitValue M t n i := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  conv_lhs => unfold mean; rw [average_fork]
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
  unfold splitValue mean
  ring

theorem published_mean (M : Model) (t : Toll) (_hs : Symmetric t) (n : ℕ) (hn : 2 ≤ n) :
    mean M t n = ∑ i ∈ Finset.Ico 1 n, prob M n i * splitValue M t n i :=
  mean_recurrence M t n hn

private theorem average_square_add (M : Model) (n : ℕ) (hn : 0 < n) (f : Tree → ℝ) (c : ℝ) :
    average M n (fun t => (f t + c)^2) =
      average M n (fun t => (f t)^2) + (2*c)*average M n f + c^2 := by
  calc
    _ = average M n (fun t => (f t)^2 + (2*c)*f t + c^2) :=
      average_congr M n (fun _ _ => by ring)
    _ = _ := by rw [average_add, average_add, average_mul, average_const M n hn]

theorem variance_raw (M : Model) (t : Toll) (n : ℕ) (hn : 0 < n) :
    variance M t n = average M n (fun u => (u.index t)^2) - (mean M t n)^2 := by
  unfold variance
  simp only [sub_eq_add_neg]
  rw [average_square_add M n hn]
  change _ + _ * mean M t n + _ = _
  ring

private theorem row_square (M : Model) (t : Toll) (n i : ℕ)
    (hi : 0 < i) (hj : 0 < n-i) (c : ℝ) :
    (average M i (fun l => average M (n-i)
      (fun r => ((l.fork r).index t - c)^2))) =
    variance M t i + variance M t (n-i) + (splitValue M t n i - c)^2 := by
  rw [row_index M t n i (fun x => (x-c)^2)]
  let d := t i (n-i)-c
  let mr := mean M t (n-i)
  let lr := mean M t i
  let sr := average M (n-i) (fun r => (r.index t)^2)
  let D := d + mr
  calc
    _ = average M i (fun l =>
        (sr-mr^2) + (l.index t + D)^2) := by
      apply average_congr
      intro l _
      have hh : (average M (n-i) (fun r => (l.index t + r.index t + t i (n-i) - c)^2)) =
          average M (n-i) (fun r => (r.index t + (l.index t+d))^2) :=
        average_congr M (n-i) (fun _ _ => by dsimp [d]; ring)
      rw [hh, average_square_add M (n-i) hj]
      change sr + 2 * (l.index t+d) * mr + (l.index t+d)^2 = _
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
    variance M t n = rootVariance M t n + ∑ i ∈ Finset.Ico 1 n,
      prob M n i * (variance M t i + variance M t (n-i)) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  conv_lhs => unfold variance; rw [average_fork]
  rw [rootVariance, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hb := Finset.mem_Ico.mp hi
  rw [row_square M t (k+2) i (by omega) (by omega), ← mul_add]
  congr 1
  ring

theorem published_variance (M : Model) (t : Toll) (_hs : Symmetric t) (n : ℕ) (hn : 2 ≤ n) :
    variance M t n = rootVariance M t n + ∑ i ∈ Finset.Ico 1 n,
      prob M n i * (variance M t i + variance M t (n-i)) :=
  variance_recurrence M t n hn

end CollessMoments
