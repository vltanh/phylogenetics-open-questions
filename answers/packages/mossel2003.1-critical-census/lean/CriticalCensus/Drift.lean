module

public import CriticalCensus.Moments

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

variable {q d b : ℕ}

private theorem expected_count {M : Channel q} (hb : 2 ≤ b) (hM : Stochastic M)
    (xs : Level q) (a : Fin q) :
    forest b M 1 xs (fun ys => (counts ys a : ℝ)) =
      b * ∑ i, (counts xs i : ℝ) * M i a := by
  induction xs with
  | nil => simp [counts]
  | cons i xs ih =>
    have h1 : forest b M 1 [i] (fun ys => (counts ys a : ℝ)) = b * M i a := by
      have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hscale : (fun ys => (counts ys a : ℝ)) = fun ys => (b : ℝ) * share b 1 a ys := by
        funext ys
        rw [share, pow_one, mul_div_cancel₀ _ hb']
      rw [hscale, forest_scale hM, (branch_moments hM hb a 0 1 i).1, pow_one]
    rw [show i :: xs = [i] ++ xs from rfl, forest_append hM]
    simp only [counts_append, Pi.add_apply, Nat.cast_add, forest_add, forest_const hM,
      h1, ih, add_mul, Finset.sum_add_distrib]
    simp [counts, List.count_singleton, ite_mul, mul_add]

/-- The last centered count is the negative sum of the remaining coordinates. -/
private theorem reduced_sum {M : Channel (d+1)} {π : Vec (d+1)} (hπ : Stationary M π)
    (j : ℕ) (xs : Level (d+1)) (hlen : xs.length = b^j) (a : Fin d) :
    let c := fun i => (counts xs i : ℝ) - (b : ℝ)^j * π i
    (∑ i, (counts xs i : ℝ) * M i a.castSucc) - (b : ℝ)^j * π a.castSucc =
      ∑ i : Fin d, c i.castSucc * (M i.castSucc a.castSucc - M (Fin.last d) a.castSucc) := by
  intro c
  have hs : ∑ i, counts xs i = xs.length := by
    simpa [counts] using (Multiset.sum_count_eq_card (s := Finset.univ)
      (m := (xs : Multiset (Fin (d+1)))) (fun i _ => Finset.mem_univ i))
  have hm : ∑ i, c i = 0 := by
    unfold c
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hs, hlen, Nat.cast_pow, ← Finset.mul_sum,
      hπ.2.1, mul_one, sub_self]
  rw [Fin.sum_univ_castSucc] at hm
  calc
    _ = ∑ i, c i * M i a.castSucc := by
      simp only [c, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ.2.2]
    _ = _ := by
      rw [Fin.sum_univ_castSucc, eq_neg_of_add_eq_zero_right hm]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, neg_mul, ← sub_eq_add_neg]

private theorem centered_step {M : Channel (d+1)} {π : Vec (d+1)} (hb : 2 ≤ b)
    (hM : Stochastic M) (hπ : Stationary M π) (j : ℕ) (xs : Level (d+1))
    (hlen : xs.length = b^j) (a : Fin d) :
    forest b M 1 xs (fun ys => centered b π (j+1) ys a) =
      (dual b M).transpose.mulVec (centered b π j xs) a := by
  have hr : Real.sqrt b ≠ 0 := (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  have h := reduced_sum hπ j xs hlen a
  dsimp only at h
  calc
    _ = ((b : ℝ) * (∑ i, (counts xs i : ℝ) * M i a.castSucc) -
          (b : ℝ)^(j+1) * π a.castSucc) / (Real.sqrt b)^(j+1) := by
      simp only [centered, div_eq_inv_mul, forest_scale hM, forest_sub, forest_const hM,
        expected_count hb hM]
    _ = Real.sqrt b * ((∑ i, (counts xs i : ℝ) * M i a.castSucc) -
          (b : ℝ)^j * π a.castSucc) / (Real.sqrt b)^j := by
      rw [pow_succ' (b : ℝ), mul_assoc (b : ℝ) ((b : ℝ)^j), ← mul_sub,
        pow_succ' (Real.sqrt b), ← mul_div_mul_left (Real.sqrt b * _) _ hr,
        ← mul_assoc (Real.sqrt b) (Real.sqrt b), Real.mul_self_sqrt (Nat.cast_nonneg _)]
    _ = _ := by
      rw [h, Finset.mul_sum, Finset.sum_div]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, dual, centered]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

private theorem centered_block {M : Channel (d+1)} {π : Vec (d+1)} (hb : 2 ≤ b)
    (hM : Stochastic M) (hπ : Stationary M π) (j h : ℕ) (xs : Level (d+1))
    (hlen : xs.length = b^j) (a : Fin d) :
    forest b M h xs (fun ys => centered b π (j+h) ys a) =
      ((dual b M)^h).transpose.mulVec (centered b π j xs) a := by
  induction h generalizing a with
  | zero => simp [forest]
  | succ h ih =>
    rw [← Nat.add_assoc, forest_split, pow_succ, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    calc
      _ = forest b M h xs (fun t => (dual b M).transpose.mulVec (centered b π (j+h) t) a) := by
        have hs (t : Level (d+1)) (ht : t.length = b^h * xs.length) :=
          centered_step hb hM hπ (j+h) t (by rw [ht, hlen, pow_add, Nat.mul_comm]) a
        exact le_antisymm (forest_mono hM b h xs fun t ht => (hs t ht).le)
          (forest_mono hM b h xs fun t ht => (hs t ht).ge)
      _ = _ := by
        simp only [Matrix.mulVec, dotProduct, forest_sum hM, forest_scale hM, ih]

/-- **Equation 2** (`eq:mean`). Conditional mean over a block of descendants. -/
theorem block_mean {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hπ : Stationary M π) (j h : ℕ)
    (xs : Level (d+1)) (hlen : xs.length = b^j) (u : Vec d) :
    forest b M h xs (fun ys => dotProduct u (centered b π (j+h) ys)) =
      dotProduct u (((dual b M)^h).transpose.mulVec (centered b π j xs)) := by
  simp only [dotProduct, forest_sum hM, forest_scale hM, centered_block hb hM hπ j h xs hlen]

end CriticalCensus
