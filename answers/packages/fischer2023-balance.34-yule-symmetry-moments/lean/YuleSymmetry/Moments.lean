module

public import YuleSymmetry.Histories
import all YuleSymmetry.Defs

public noncomputable section
namespace YuleSymmetry
open scoped BigOperators

/-- Group literal histories by their final shape. -/
theorem sum_histories (n : ℕ) (f : Shape → ℝ) :
    ((histories n).map f).sum =
      ∑ t ∈ shapes n, (historyCount n t : ℝ) * f t := by
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul, historyCount]
  apply Finset.sum_subset (fun t h => histories_mem_shapes (List.mem_toFinset.mp h))
  intro t _ ht
  have hnot : t ∉ histories n := fun h => ht (List.mem_toFinset.mpr h)
  simp [List.count_eq_zero_of_not_mem hnot]

theorem mass_eq_sum_histories (n k : ℕ) :
    (mass 1 n k : ℝ) = ((histories n).map (fun t => (t.sym : ℝ)^k)).sum := by
  rw [sum_histories]
  simp [mass]

theorem mass_one_zero (n : ℕ) (hn : 0 < n) : mass 1 n 0 = (n-1).factorial := by
  have h := mass_eq_sum_histories n 0
  simp only [pow_zero, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at h
  rw [total_histories n hn] at h
  exact_mod_cast h

private theorem history_stat_identity (n : ℕ) (t : Shape) (ht : t ∈ histories n) :
    (sni t : ℝ) = (n : ℝ) - 1 - (t.sym : ℝ) := by
  have hsize := histories_size ht
  have hsym := t.sym_lt_size
  have hs : t.sym ≤ t.size - 1 := by omega
  have hp : 1 ≤ t.size := t.size_pos
  unfold sni
  rw [Nat.cast_sub hs, Nat.cast_sub hp, hsize, Nat.cast_one]

private theorem law_sizes {α : Type*} (l : List α) (g : α → ℝ) (c m : ℝ) :
    (l.map (fun t => c - g t)).sum = (l.length : ℝ) * c - (l.map g).sum ∧
    (l.map (fun t => (c - g t - m)^2)).sum =
      (l.length : ℝ) * (c-m)^2 - 2*(c-m)*(l.map g).sum +
        (l.map (fun t => (g t)^2)).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
      rcases ih with ⟨hMean, hVar⟩
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      constructor
      · rw [hMean]; ring
      · rw [hVar]; ring

/-- Exact moments obtained from the actual grouped history masses. -/
theorem moments_from_mass (n : ℕ) (hn : 0 < n) :
    muN n = (n:ℝ) - 1 - (mass 1 n 1 : ℝ)/(mass 1 n 0 : ℝ) ∧
    varN n = ((mass 1 n 2 : ℝ)*(mass 1 n 0 : ℝ) - (mass 1 n 1 : ℝ)^2) /
      (mass 1 n 0 : ℝ)^2 := by
  let l := histories n
  let g : Shape → ℝ := fun t => t.sym
  let c : ℝ := (n:ℝ)-1
  have h0 : (mass 1 n 0 : ℝ) = l.length := by
    rw [mass_one_zero n hn, show l.length = (n-1).factorial from total_histories n hn]
    norm_cast
  have hp : (0:ℝ) < l.length := by
    rw [show l.length = (n-1).factorial from total_histories n hn]
    exact_mod_cast Nat.factorial_pos (n-1)
  have h1 : (mass 1 n 1 : ℝ) = (l.map g).sum := by
    simpa [l, g] using mass_eq_sum_histories n 1
  have h2 : (mass 1 n 2 : ℝ) = (l.map (fun t => (g t)^2)).sum :=
    mass_eq_sum_histories n 2
  have hc : (l.map (fun t => (sni t : ℝ))).sum = (l.map (fun t => c - g t)).sum := by
    congr 1
    exact List.map_congr_left (fun t ht => history_stat_identity n t ht)
  have hm : muN n = c - (l.map g).sum/l.length := by
    change (l.map (fun t => (sni t : ℝ))).sum / (l.length : ℝ) = _
    rw [hc, (law_sizes l g c (muN n)).1]
    field_simp [ne_of_gt hp]
  have hV : (l.map (fun t => ((sni t : ℝ)-muN n)^2)).sum =
      (l.map (fun t => (c-g t-muN n)^2)).sum := by
    congr 1
    exact List.map_congr_left (fun t ht => by rw [history_stat_identity n t ht])
  constructor
  · rwa [h0, h1]
  · change (l.map (fun t => ((sni t : ℝ)-muN n)^2)).sum / (l.length : ℝ) = _
    rw [hV, (law_sizes l g c (muN n)).2, hm, h0, h1, h2]
    field_simp [ne_of_gt hp]
    <;> ring

end YuleSymmetry
